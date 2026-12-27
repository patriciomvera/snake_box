import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s31466 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457357) (lf 90117) (lf 90117)) (node (lf 303139) (lf 9297996766251510611992) (lf 303139) (lf 303139)) (node (lf 5302181895) (lf 104462731952136) (lf 5302181895) (lf 5302181895)) (node (lf 1990851) (lf 1062963873617641552) (lf 1990851) (lf 1990851))) (node (node (lf 84122371432583) (lf 1008913528579162128) (lf 84122371432583) (lf 84122371432583)) (node (lf 3020251173) (lf 6641602572536254922782) (lf 3020251173) (lf 3020251173)) (node (lf 112713566560397) (lf 114358739402766) (lf 112713566560397) (lf 112713566560397)) (lf 8389501029)) (node (node (lf 113809185431691) (lf 837764099630121004) (lf 113809185431691) (lf 113809185431691)) (node (lf 7852171315) (lf 7379517383576880857140) (lf 7852171315) (lf 7852171315)) (node (lf 123709085556937) (lf 104465013653546) (lf 123709085556937) (lf 123709085556937)) (lf 2023543)) (node (node (lf 954862087049461892) (lf 8264852992934283558928) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 855786745484361882) (lf 1098994316682887176) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564270233) (lf 1098979475154960420) (lf 14564270233) (lf 14564270233)) (lf 3326221))) (node (node (node (lf 1335435) (lf 3318163) (lf 1335435) (lf 1335435)) (node (lf 15369347237) (lf 954849988058529820) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874249) (lf 78074720927756) (lf 57729796874249) (lf 57729796874249)) (lf 15638241445)) (node (node (lf 1006739467) (lf 102258473984028) (lf 1006739467) (lf 1006739467)) (node (lf 97318390243469) (lf 7527091324072197799966) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 90169885884436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1135037413527748780)) (node (node (lf 44531361882121) (lf 878304194132918326) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322458773) (lf 7822347327737772490804) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 12349489202) (lf 1744981) (lf 1744981)) (lf 8389615723)) (node (node (lf 12282224791) (lf 7527109330774125920272) (lf 12282224791) (lf 12282224791)) (node (lf 1024045) (lf 950349691261059092) (lf 1024045) (lf 1024045)) (node (lf 2056403) (lf 1044931881982558250) (lf 2056403) (lf 2056403)) (lf 3522841))) (node (node (node (lf 9463472261) (lf 3309933) (lf 9463472261) (lf 9463472261)) (node (lf 12416508069) (lf 927840484519739420) (lf 12416508069) (lf 12416508069)) (node (lf 128106595131529) (lf 792723703766220812) (lf 128106595131529) (lf 128106595131529)) (lf 15638257831)) (node (node (lf 42332338626565) (lf 123151745048604) (lf 42332338626565) (lf 42332338626565)) (node (lf 7449600039) (lf 9298113863140357341214) (lf 7449600039) (lf 7449600039)) (node (lf 1071971074416656582) (lf 9002749779680795328532) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 202317388120144)) (node (node (lf 7674638247921714299016) (lf 1135014320964337722) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 101717107859607) (lf 9298077847537477845046) (lf 101717107859607) (lf 101717107859607)) (node (lf 729111) (lf 129755123646526) (lf 729111) (lf 729111)) (lf 16980599021)) (node (node (lf 972861642219094152) (lf 927825091356753944) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819325111) (lf 15839420524) (lf 12819325111) (lf 12819325111)) (node (lf 15101305045) (lf 1071954579661111346) (lf 15101305045) (lf 15101305045)) (lf 3457327))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 15637880969) (lf 1135009369000722460) (lf 15637880969) (lf 15637880969)) (node (lf 13893197963) (lf 1044936278015803404) (lf 13893197963) (lf 13893197963)) (lf 7449976939)) (node (node (lf 918813498284261508) (lf 837759151492251678) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 100617462112403) (lf 8264979109117012951084) (lf 100617462112403) (lf 100617462112403)) (node (lf 53331750395977) (lf 97867541135396) (lf 53331750395977) (lf 53331750395977)) (lf 68727329300565)) (node (node (lf 46731190542357) (lf 9297843639466133225488) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717040857240) (lf 9298086856935755857978) (lf 101717040857240) (lf 101717040857240)) (node (lf 1108004269683425430) (lf 792724804888477732) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3195139)) (node (node (lf 837756402512576650) (lf 6715425574329711493144) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 97926681115943859833552900) (lf 129756533489772) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101305041) (lf 1071971072335528016) (lf 15101305041) (lf 15101305041)) (lf 3547567)))) (node (node (node (node (lf 548883) (lf 3490127) (lf 548883) (lf 548883)) (node (lf 1351843) (lf 7822338305145354944536) (lf 1351843) (lf 1351843)) (node (lf 13490512007) (lf 101166882029576) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 8781587032269226901566) (lf 7315726437) (lf 7315726437))) (node (node (lf 110511187370119) (lf 837759151089598488) (lf 110511187370119) (lf 110511187370119)) (node (lf 7315234859) (lf 7822194193255813709854) (lf 7315234859) (lf 7315234859)) (node (lf 114912724033677) (lf 7674584203072756809742) (lf 114912724033677) (lf 114912724033677)) (lf 110016824868412175078228012)) (node (node (lf 113810124955787) (lf 1135001675037114412) (lf 113810124955787) (lf 113810124955787)) (node (lf 7852171301) (lf 9297978767246163886132) (lf 7852171301) (lf 7852171301)) (node (lf 1008921229322191048) (lf 129753781469226) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2023667)) (node (node (lf 2080579607) (lf 9297933711458680799248) (lf 2080579607) (lf 2080579607)) (node (lf 1126002723126591642) (lf 950349690724188172) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1007711) (lf 8781587017975575740452) (lf 1007711) (lf 1007711)) (lf 3457297))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 819749693805658140) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135754527527676485877768) (lf 91268860657676) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16443547845)) (node (node (lf 11476770955) (lf 109964249595932) (lf 11476770955) (lf 11476770955)) (node (lf 792728653582860428) (lf 7379535385880762466334) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100949364644900102929465414) (lf 97866467393556) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 909391)) (node (node (lf 79724190736521) (lf 954863187500105782) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098977826827436180) (lf 9298167918430513791028) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 102762974726248130400632852) (lf 129754318340146) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16980599019)) (node (node (lf 13745439023113) (lf 9297996761853464100880) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 1062965520469164052) (lf 1564735) (lf 1564735)) (node (lf 2056347) (lf 936849888971980842) (lf 2056347) (lf 2056347)) (lf 3440927))) (node (node (node (lf 10000375941) (lf 3408241) (lf 10000375941) (lf 10000375941)) (node (lf 15637815463) (lf 837769590141796380) (lf 15637815463) (lf 15637815463)) (node (lf 7969930299079227113608) (lf 8707601870102859120652) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16577781927)) (node (node (lf 80999653353768227677749252) (lf 138546786885660) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1360147564766511142) (lf 7379508371979579588652) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 1071970524325265550) (lf 1044931880506163220) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16443662515)) (node (node (lf 3422724115) (lf 954875284275494988) (lf 3422724115) (lf 3422724115)) (node (lf 135802505322675) (lf 8265096208204882935862) (lf 135802505322675) (lf 135802505322675)) (node (lf 974871) (lf 127556503011396) (lf 974871) (lf 974871)) (lf 16980484317)) (node (node (lf 972878684850651272) (lf 6346391613663047041048) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 2621502) (lf 1044951123033391140) (lf 2621502) (lf 2621502)) (node (lf 16980353237) (lf 127555698294888) (lf 16980353237) (lf 16980353237)) (lf 3424567))) (node (node (node (lf 10134610055) (lf 3187075) (lf 10134610055) (lf 10134610055)) (node (lf 1044936280432230536) (lf 1008916274136809500) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 44535388872717) (lf 8560226075896518934540) (lf 44535388872717) (lf 44535388872717)) (lf 16846266603)) (node (node (lf 1171471) (lf 927848736225869854) (lf 1171471) (lf 1171471)) (node (lf 102816619585683) (lf 7822320301741961707564) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750395921) (lf 127554355527716) (lf 53331750395921) (lf 53331750395921)) (lf 139104664576181)) (node (node (lf 83417800140907063963435012) (lf 819734300642738192) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959840811) (lf 7600977402648716738632) (lf 3959840811) (lf 3959840811)) (node (lf 5973385241) (lf 8707628904894762926116) (lf 5973385241) (lf 5973385241)) (lf 3318163)) (node (node (lf 10551960965571011592206) (lf 7822230218754297856024) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111478853765) (lf 1098994320709419076) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 1099005864239333480) (lf 1892581) (lf 1892581)) (lf 3260741)))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 9298113859841822457880) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 1062946278210371592) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693637) (lf 8781713136357328388164) (lf 7315693637) (lf 7315693637))) (node (node (lf 10268778629) (lf 1135014318682636312) (lf 10268778629) (lf 10268778629)) (node (lf 59926403915789) (lf 6862999530218191224862) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 882802293517877262) (lf 130306960629957) (lf 130306960629957)) (lf 139104127590605)) (node (node (lf 927820697673220230) (lf 878301994975412276) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 101716973740181) (lf 7822257255745224917044) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008921229187940496) (lf 1507504) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16577781943)) (node (node (lf 3691241495) (lf 7527082309176361648144) (lf 3691241495) (lf 3691241495)) (node (lf 483357) (lf 1062965519932293132) (lf 483357) (lf 483357)) (node (lf 614427) (lf 8781713118765142343716) (lf 614427) (lf 614427)) (lf 3195157))) (node (node (node (lf 2483101701) (lf 3162467) (lf 2483101701) (lf 2483101701)) (node (lf 6912663591) (lf 927836086473162780) (lf 6912663591) (lf 6912663591)) (node (lf 110514274869385) (lf 104463000387596) (lf 110514274869385) (lf 110514274869385)) (lf 1892455)) (node (node (lf 13624270987) (lf 112163272884252) (lf 13624270987) (lf 13624270987)) (node (lf 1062944631225090188) (lf 9297996769550045495326) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912858300559) (lf 127553281785876) (lf 114912858300559) (lf 114912858300559)) (lf 7449976937)) (node (node (lf 114908697059465) (lf 1135014320695902262) (lf 114908697059465) (lf 114908697059465)) (node (lf 11437512780695877238806) (lf 7822257256844736544822) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 134704470204565) (lf 13154844740) (lf 134704470204565) (lf 134704470204565)) (lf 2056379)) (node (node (lf 10330573011789929414664) (lf 9298167898639304491024) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 516151) (lf 1728688) (lf 516151) (lf 516151)) (node (lf 6510321741) (lf 8560145027595900534826) (lf 6510321741) (lf 6510321741)) (lf 3178789))) (node (node (node (lf 13221666949) (lf 3506545) (lf 13221666949) (lf 13221666949)) (node (lf 11879620745) (lf 954863182198259740) (lf 11879620745) (lf 11879620745)) (node (lf 8560262142083443753096) (lf 8707628891700623392780) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 860263)) (node (node (lf 95117487743115) (lf 810734797835231262) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879686289) (lf 9297969755648862617644) (lf 11879686289) (lf 11879686289)) (node (lf 5436465229) (lf 1044936278552674324) (lf 5436465229) (lf 5436465229)) (lf 2007157)) (node (node (lf 10403111059) (lf 684626310076760080) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 7822320309438543102010) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023641) (lf 129756331606096) (lf 2023641) (lf 2023641)) (lf 2056383)) (node (node (lf 2080595987) (lf 7822131139562495524888) (lf 2080595987) (lf 2080595987)) (node (lf 1630403) (lf 1062965521677123622) (lf 1630403) (lf 1630403)) (node (lf 778319) (lf 1098982774495150142) (lf 778319) (lf 778319)) (lf 3277117))) (node (node (node (lf 13356032135) (lf 3441021) (lf 13356032135) (lf 13356032135)) (node (lf 102815948431499) (lf 1008918473160097820) (lf 102815948431499) (lf 102815948431499)) (node (lf 100344237589254090412032012) (lf 7674512145478718750734) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16040943819)) (node (node (lf 43432789811215) (lf 954870333990141982) (lf 43432789811215) (lf 43432789811215)) (node (lf 6863008549520194945170) (lf 8265060173910305767468) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5436416017) (lf 11812519974) (lf 5436416017) (lf 5436416017)) (lf 139104664330421)) (node (node (lf 117110136283283) (lf 927820693310242832) (lf 117110136283283) (lf 117110136283283)) (node (lf 8254873643) (lf 9298113886230101524552) (lf 8254873643) (lf 8254873643)) (node (lf 729161) (lf 1062946280089419812) (lf 729161) (lf 729161)) (lf 3547567)) (node (node (lf 86441664369572064459407374) (lf 7527091320773662916632) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125907840311429) (lf 76974940848136) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876131) (lf 855785096216035378) (lf 1876131) (lf 1876131)) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 10773348927598900822020) (lf 837756396002066460) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259986953) (lf 8707745983091911983112) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 8781713142954398154832) (lf 6778560549) (lf 6778560549))) (node (node (lf 13490069641) (lf 98966985670684) (lf 13490069641) (lf 13490069641)) (node (lf 130304007577771) (lf 7822230222052832739358) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898132676) (lf 936849887092932622) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1135037413930598604)) (node (node (lf 1187857) (lf 1008913530995081268) (lf 1187857) (lf 1187857)) (node (lf 134702322573461) (lf 8265042163909842763828) (lf 134702322573461) (lf 134702322573461)) (node (lf 1745107) (lf 15570698344) (lf 1745107) (lf 1745107)) (lf 206716105818216)) (node (node (lf 12282175639) (lf 7822239221555506102288) (lf 12282175639) (lf 12282175639)) (node (lf 434221) (lf 116010289053710) (lf 434221) (lf 434221)) (node (lf 1810635) (lf 1098975077242667046) (lf 1810635) (lf 1810635)) (lf 3408153))) (node (node (node (lf 4630618117) (lf 3342691) (lf 4630618117) (lf 4630618117)) (node (lf 15503515783) (lf 819754091852234780) (lf 15503515783) (lf 15503515783)) (node (lf 128107132035269) (lf 129751768203276) (lf 128107132035269) (lf 128107132035269)) (lf 6912794663)) (node (node (lf 1155085) (lf 116553869975580) (lf 1155085) (lf 1155085)) (node (lf 7449436199) (lf 7822338308443889827870) (lf 7449436199) (lf 7449436199)) (node (lf 131405532717255) (lf 792723704303091732) (lf 131405532717255) (lf 131405532717255)) (lf 1657385143260479568)) (node (node (lf 114910844559501) (lf 954865386523361338) (lf 114910844559501) (lf 114910844559501)) (node (lf 101717107957911) (lf 8265042165009354391606) (lf 101717107957911) (lf 101717107957911)) (node (lf 9002984002601856041108) (lf 15973417070) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8389566573)) (node (node (lf 101715094462613) (lf 819738698689249304) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638576148511) (lf 14161526846) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389369941) (lf 101167016575026) (lf 8389369941) (lf 8389369941)) (lf 3326245))) (node (node (node (lf 1006706695) (lf 3252619) (lf 1006706695) (lf 1006706695)) (node (lf 15637717129) (lf 918836583665713180) (lf 15637717129) (lf 15637717129)) (node (lf 13893214411) (lf 1062946278478807052) (lf 13893214411) (lf 13893214411)) (lf 15638257865)) (node (node (lf 112709673787525) (lf 819741997224189982) (lf 112709673787525) (lf 112709673787525)) (node (lf 30240126951443) (lf 9297978762848117375020) (lf 30240126951443) (lf 30240126951443)) (node (lf 44535523123217) (lf 9003056024455457079316) (lf 44535523123217) (lf 44535523123217)) (lf 8389566549)) (node (node (lf 1220629) (lf 6715299469142098378768) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 8265060181606887161914) (lf 12416639157) (lf 12416639157)) (node (lf 1728663) (lf 134155988795496) (lf 1728663) (lf 1728663)) (lf 137455464202430)) (node (node (lf 10671579275) (lf 7379472332187444281368) (lf 10671579275) (lf 10671579275)) (node (lf 55531042054213) (lf 116011228856382) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944728738600517712) (lf 1071964475265761348) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440961))) (node (node (node (lf 13745036271621) (lf 107212047613968) (lf 13745036271621) (lf 13745036271621)) (node (lf 1053936882281627786) (lf 1135020364117164060) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912724082885) (lf 11812323342) (lf 114912724082885) (lf 114912724082885)) (lf 9224444023324234301610)) (node (node (lf 43432789794823) (lf 1008913529518686238) (lf 43432789794823) (lf 43432789794823)) (node (lf 8929061901273685835922) (lf 8265096202707324796972) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858316945) (lf 130853024677926) (lf 114912858316945) (lf 114912858316945)) (lf 1135041812513849524)) (node (node (lf 117110136283269) (lf 6641539514444890226704) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015911211163) (lf 14161084424) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368585) (lf 9002812838871671652388) (lf 14564368585) (lf 14564368585)) (lf 3293449)) (node (node (lf 104464276209814) (lf 7527109335172172431384) (lf 104464276209814) (lf 104464276209814)) (node (lf 8412670170696942895236) (lf 78074452492296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 1098979476094484530) (lf 1892515) (lf 1892515)) (lf 3490121))))) (node (node (node (node (node (lf 90119) (lf 3359055) (lf 90119) (lf 90119)) (node (lf 319523) (lf 7822320290746845429784) (lf 319523) (lf 319523)) (node (lf 98531217785703672605851654) (lf 114358336749576) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 1071971072872398928) (lf 1990819) (lf 1990819))) (node (node (lf 9731907719) (lf 89620398440472) (lf 9731907719) (lf 9731907719)) (node (lf 24741897609229) (lf 6715389548831227346974) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 127552879132686) (lf 130305886871693) (lf 130305886871693)) (lf 7315693645)) (node (node (lf 87420906365063) (lf 878304193461829676) (lf 87420906365063) (lf 87420906365063)) (node (lf 29140480991253) (lf 7527091336166825705524) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912724066449) (lf 107763548586026) (lf 114912724066449) (lf 114912724066449)) (lf 974963)) (node (node (lf 954862087250813060) (lf 9297870661063897497616) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1126004372998078634) (lf 950340894631034892) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1008925627771322520) (lf 7674728330355460833316) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3162383))) (node (node (node (lf 1597579) (lf 3375457) (lf 1597579) (lf 1597579)) (node (lf 12148056197) (lf 1008893184392282140) (lf 12148056197) (lf 12148056197)) (node (lf 99135754527527676485877828) (lf 792711609138135052) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16443613413)) (node (node (lf 2885787659) (lf 102265520603164) (lf 2885787659) (lf 2885787659)) (node (lf 130304007577765) (lf 7822239229252087496734) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898083468) (lf 91269397528596) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1957999)) (node (node (lf 1225023080250851340) (lf 900827140072210486) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 828761849185206420) (lf 9298086853637220974644) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 64327135043605) (lf 104465550524466) (lf 64327135043605) (lf 64327135043605)) (lf 8389615675)) (node (node (lf 12282159239) (lf 7600896307069098344464) (lf 12282159239) (lf 12282159239)) (node (lf 1024029) (lf 116010289102868) (lf 1024029) (lf 1024029)) (node (lf 1728667) (lf 1071953479746830378) (lf 1728667) (lf 1728667)) (lf 3391773))) (node (node (node (lf 10000343173) (lf 3342701) (lf 10000343173) (lf 10000343173)) (node (lf 11208532105) (lf 954862082686615580) (lf 11208532105) (lf 11208532105)) (node (lf 128107668971721) (lf 828752500785184780) (lf 128107668971721) (lf 128107668971721)) (lf 16577847527)) (node (node (lf 42333143965709) (lf 123156241842204) (lf 42333143965709) (lf 42333143965709)) (node (lf 7449403407) (lf 9298167906335885885470) (lf 7449403407) (lf 7449403407)) (node (lf 936862535504150670) (lf 101166882127892) (lf 936862535504150670) (lf 936862535504150670)) (lf 1990771)) (node (node (lf 936845489248256140) (lf 918844288233209928) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 135802102669479) (lf 7822347328837284118582) (lf 135802102669479) (lf 135802102669479)) (node (lf 680007) (lf 130854635290686) (lf 680007) (lf 680007)) (lf 139105067245805)) (node (node (lf 972878684850667668) (lf 954846689523630104) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819325087) (lf 15973638254) (lf 12819325087) (lf 12819325087)) (node (lf 15101305037) (lf 104465954111550) (lf 15101305037) (lf 15101305037)) (lf 3162419))) (node (node (node (lf 10134560903) (lf 3473785) (lf 10134560903) (lf 10134560903)) (node (lf 828759099600830600) (lf 918844280247222300) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15772246155) (lf 7231979437793722482700) (lf 15772246155) (lf 15772246155)) (lf 7315742763)) (node (node (lf 918828891648401546) (lf 837756396606275614) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 133602945179827) (lf 9297996777246626889772) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436448841) (lf 12349374500) (lf 5436448841) (lf 5436448841)) (lf 68727329169461)) (node (node (lf 46730922074117) (lf 711647907975233552) (lf 46730922074117) (lf 46730922074117)) (node (lf 1531963) (lf 8265096210403906191418) (lf 1531963) (lf 1531963)) (node (lf 6510288981) (lf 792727003911766052) (lf 6510288981) (lf 6510288981)) (lf 3260675)) (node (node (lf 1946329101) (lf 6862999526919656341528) (lf 1946329101) (lf 1946329101)) (node (lf 117111747322053) (lf 134154580000884) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101272273) (lf 1098992670099800144) (lf 15101272273) (lf 15101272273)) (lf 3178821)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539279) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 9298077831044803428376) (lf 1368227) (lf 1368227)) (node (lf 15503843527) (lf 882802293115224072) (lf 15503843527) (lf 15503843527)) (node (lf 7852597349) (lf 8707800059272789360708) (lf 7852597349) (lf 7852597349))) (node (node (lf 13490004103) (lf 878304192119652376) (lf 13490004103) (lf 13490004103)) (node (lf 59926403964941) (lf 8264916051025648255006) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306960662733) (lf 7674611224670521081870) (lf 130306960662733) (lf 130306960662733)) (lf 139104127639757)) (node (node (lf 113810124955783) (lf 1135001672419401772) (lf 113810124955783) (lf 113810124955783)) (node (lf 7852171285) (lf 7379535397975390371892) (lf 7852171285) (lf 7852171285)) (node (lf 941365585509941392) (lf 130853293113386) (lf 941365585509941392) (lf 941365585509941392)) (lf 16577880247)) (node (node (lf 1677910023) (lf 6715425569931664982032) (lf 1677910023) (lf 1677910023)) (node (lf 9224227823600260169882) (lf 116010289037324) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 680011) (lf 8707908128071660404772) (lf 680011) (lf 680011)) (lf 3490065))) (node (node (node (lf 1089541) (lf 3490145) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 837764092583575580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135754527527676485861384) (lf 93467883945996) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16443547813)) (node (node (lf 13624254603) (lf 112155286593564) (lf 13624254603) (lf 13624254603)) (node (lf 1062946280693907620) (lf 7527109338470707314718) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100948774286038799349235726) (lf 12349243412) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16040943823)) (node (node (lf 97316511015053) (lf 954870335600754742) (lf 97316511015053) (lf 97316511015053)) (node (lf 1098979476296204436) (lf 7379535399074901999670) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 134704738771093) (lf 130853829984306) (lf 134704738771093) (lf 134704738771093)) (lf 16980598971)) (node (node (lf 1261021641035644936) (lf 9298059812248247402512) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4228341815) (lf 14161313828) (lf 4228341815) (lf 4228341815)) (node (lf 1126020867216195738) (lf 1062950678538584106) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3473695))) (node (node (node (lf 11074117765) (lf 3441009) (lf 11074117765) (lf 11074117765)) (node (lf 15637880999) (lf 900819985864507420) (lf 15637880999) (lf 15637880999)) (node (lf 8560226109437932765320) (lf 792727002301153292) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15503777959)) (node (node (lf 81000834017446539126980612) (lf 138549404860444) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1360147563424301070) (lf 7600869300864496861228) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 1712209) (lf 1098975076034707476) (lf 1712209) (lf 1712209)) (lf 16577880243)) (node (node (lf 10134659219) (lf 954876383787122766) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 9298113876334496874550) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038938879508502) (lf 129755526299716) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1139548161054703836)) (node (node (lf 1269787) (lf 6641539518842936737816) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 1062965521542905892) (lf 565315) (lf 565315)) (node (lf 16980353229) (lf 129754721550444) (lf 16980353229) (lf 16980353229)) (lf 3506487))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 1044936280432214152) (lf 1135017065582231580) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 59928820162573) (lf 8707800028486463782924) (lf 59928820162573) (lf 59928820162573)) (lf 15906726091)) (node (node (lf 1140973579) (lf 954849988058570782) (lf 1140973579) (lf 1140973579)) (node (lf 133603213631667) (lf 8265042159511796252716) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436448785) (lf 129753378816036) (lf 5436448785) (lf 5436448785)) (lf 134706483601589)) (node (node (lf 83418980840616371454885892) (lf 837748699420655632) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3959840795) (lf 8265060189303468556360) (lf 3959840795) (lf 3959840795)) (node (lf 6510288969) (lf 882802294994272292) (lf 6510288969) (lf 6510288969)) (lf 3326211)) (node (node (lf 10551960982613777399830) (lf 8264952076524132401176) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125907571875973) (lf 1062977069569114216) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925349) (lf 1071986465498316908) (lf 1925349) (lf 1925349)) (lf 3293509)))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 10773132750418740527108) (lf 774706000279355420) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1646665) (lf 1071953477465128968) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 8707908152260916215888) (lf 7315693605) (lf 7315693605))) (node (node (lf 13490004101) (lf 89620801110044) (lf 13490004101) (lf 13490004101)) (node (lf 7315234829) (lf 7379508364282998194206) (lf 7315234829) (lf 7315234829)) (node (lf 121509793800333) (lf 936845489046421518) (lf 121509793800333) (lf 121509793800333)) (lf 139104127590573)) (node (node (lf 927828394321764490) (lf 900827139937992756) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 134702591025331) (lf 8264979113515059462196) (lf 134702591025331) (lf 134702591025331)) (node (lf 696403) (lf 12752126014) (lf 696403) (lf 696403)) (lf 7986913385)) (node (node (lf 10268893331) (lf 8264952072126085890064) (lf 10268893331) (lf 10268893331)) (node (lf 1024059) (lf 1071972719187050508) (lf 1024059) (lf 1024059)) (node (lf 1007643) (lf 101166882275366) (lf 1007643) (lf 1007643)) (lf 3277077))) (node (node (node (lf 4630585349) (lf 3195235) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 954857684640038940) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107132035271) (lf 107761535320076) (lf 128107132035271) (lf 128107132035271)) (lf 7047274567)) (node (node (lf 11476885643) (lf 113260637044764) (lf 11476885643) (lf 11476885643)) (node (lf 1062946280693858444) (lf 7527172388865490616350) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 131405666967751) (lf 129752305074196) (lf 131405666967751) (lf 131405666967751)) (lf 7449976913)) (node (node (lf 114910844559503) (lf 900827140340645946) (lf 114910844559503) (lf 114910844559503)) (node (lf 11437512784544503480342) (lf 8264979114614571089974) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9003002018649834406084) (lf 13960151120) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16846315707)) (node (node (lf 1261056275853262856) (lf 711652306021744664) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 4228309023) (lf 1507411) (lf 4228309023) (lf 4228309023)) (node (lf 8389402717) (lf 8560226092389193351210) (lf 8389402717) (lf 8389402717)) (lf 3227941))) (node (node (node (lf 13221798021) (lf 3539313) (lf 13221798021) (lf 13221798021)) (node (lf 15637815461) (lf 1008906378532012060) (lf 15637815461) (lf 15637815461)) (node (lf 1663051) (lf 855780695619387404) (lf 1663051) (lf 1663051)) (lf 860261)) (node (node (lf 112709673787531) (lf 810737553727979550) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879678096) (lf 6863008545114027376684) (lf 11879678096) (lf 11879678096)) (node (lf 44535523155985) (lf 1071957876316946452) (lf 44535523155985) (lf 44535523155985)) (lf 8389566579)) (node (node (lf 12013723795) (lf 5829855753602429288464) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 8265042167208377647162) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777815) (lf 130855843250256) (lf 1777815) (lf 1777815)) (lf 2023663)) (node (node (lf 2080595979) (lf 8264852997332330070040) (lf 2080595979) (lf 2080595979)) (node (lf 1663171) (lf 1098994318696153126) (lf 1663171) (lf 1663171)) (node (lf 778271) (lf 936856486444400708) (lf 778271) (lf 778271)) (lf 3350935))) (node (node (node (lf 7305658333200028598407) (lf 3506557) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129205167038635) (lf 1135019264605519900) (lf 129205167038635) (lf 129205167038635)) (node (lf 100344827939109294114947084) (lf 90169483231246) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16040943787)) (node (node (lf 5301739535) (lf 1008893184392323102) (lf 5301739535) (lf 5301739535)) (node (lf 8929061901273753084066) (lf 9298077842039919706156) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 6510223377) (lf 12349390886) (lf 6510223377) (lf 6510223377)) (lf 134705544077493)) (node (node (lf 99516071190661) (lf 954842291477118992) (lf 99516071190661) (lf 99516071190661)) (node (lf 67623924949035) (lf 8265096220299510841420) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973286937) (lf 1071953479344177188) (lf 5973286937) (lf 5973286937)) (lf 3178761)) (node (node (lf 105014032031887) (lf 7822239225953552613400) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412670172896167502018) (lf 792710509358055432) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 1044936280565940274) (lf 1925351) (lf 1925351)) (lf 3408201)))) (node (node (node (node (lf 1335431) (lf 3539287) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 900806791724777500) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729796874309) (lf 8707908112678497615880) (lf 57729796874309) (lf 57729796874309)) (lf 15906709733)) (node (node (lf 13490135177) (lf 107214463729692) (lf 13490135177) (lf 13490135177)) (node (lf 95119232770189) (lf 8264952079822667284510) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 1044936278150021134) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1135037413930598572)) (node (node (lf 9346855575561) (lf 837769590141796387) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973625493) (lf 9298059832039456702516) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728707) (lf 15839133804) (lf 1728707) (lf 1728707)) (lf 206716105818200)) (node (node (lf 10671546515) (lf 8264961079325340647440) (lf 10671546515) (lf 10671546515)) (node (lf 434205) (lf 1062965520066510862) (lf 434205) (lf 434205)) (node (lf 2056413) (lf 936849888703545382) (lf 2056413) (lf 2056413)) (lf 3424537))) (node (node (node (lf 2483200005) (lf 3359083) (lf 2483200005) (lf 2483200005)) (node (lf 127005875298439) (lf 837768490630152220) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912455598217) (lf 130851279847436) (lf 114912455598217) (lf 114912455598217)) (lf 16040927463)) (node (node (lf 24740957888523) (lf 116559171977244) (lf 24740957888523) (lf 24740957888523)) (node (lf 7449600043) (lf 9298077834343338311710) (lf 7449600043) (lf 7449600043)) (node (lf 113813078204559) (lf 6567779561946705330196) (lf 113813078204559) (lf 113813078204559)) (lf 202317522370664)) (node (node (lf 114910844559497) (lf 954870335869190202) (lf 114910844559497) (lf 114910844559497)) (node (lf 135802102669491) (lf 9298059833138968330294) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002017000365523092) (lf 16376070260) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8389501021)) (node (node (lf 119307280490633) (lf 837753097467166744) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228341791) (lf 14161576004) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 936846590839750706) (lf 6241820701) (lf 6241820701)) (lf 3162407))) (node (node (node (lf 2617319431) (lf 3375481) (lf 2617319431) (lf 2617319431)) (node (lf 12416589961) (lf 927843783054671900) (lf 12416589961) (lf 12416589961)) (node (lf 15772262603) (lf 1071953477733564428) (lf 15772262603) (lf 15772262603)) (lf 15638241481)) (node (node (lf 112711552868493) (lf 819744752982736926) (lf 112711552868493) (lf 112711552868493)) (node (lf 63225610018867) (lf 7379535393577343860780) (lf 63225610018867) (lf 63225610018867)) (node (lf 6510223439) (lf 91270471270436) (lf 6510223439) (lf 6510223439)) (lf 8389566517)) (node (node (lf 15944596496403) (lf 6862873421732043227152) (lf 15944596496403) (lf 15944596496403)) (node (lf 101717107974297) (lf 9298077849736501100602) (lf 101717107974297) (lf 101717107974297)) (node (lf 2023623) (lf 130857722298476) (lf 2023623) (lf 2023623)) (lf 2072801)) (node (node (lf 12550660251) (lf 7822194189957278826520) (lf 12550660251) (lf 12550660251)) (node (lf 46734412128261) (lf 116011631509572) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401457348696) (lf 1098986073030033476) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473729))) (node (node (node (lf 40133852274697) (lf 837748699420712976) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633913990596238000266) (lf 1008922871206674460) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306155323595) (lf 12349194254) (lf 130306155323595) (lf 130306155323595)) (lf 1941613)) (node (node (lf 5301854223) (lf 1134996726899245086) (lf 5301854223) (lf 5301854223)) (node (lf 1482805) (lf 9298113870836938735660) (lf 1482805) (lf 1482805)) (node (lf 123709085573321) (lf 11812552746) (lf 123709085573321) (lf 123709085573321)) (lf 1103514964915290292)) (node (node (lf 810731505810817156) (lf 6715326490739862650896) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 138001528610987) (lf 116010289004552) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368537) (lf 936849888569327652) (lf 14564368537) (lf 14564368537)) (lf 3326217)) (node (node (lf 104464276209806) (lf 7600896311467144855576) (lf 104464276209806) (lf 104464276209806)) (node (lf 8412670172895966150788) (lf 792711608869699592) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 936853188446388286) (lf 1990891) (lf 1990891)) (lf 3539273))))) (node (node (node (node (node (lf 155659) (lf 3440975) (lf 155659) (lf 155659)) (node (lf 352291) (lf 8265042148516679974936) (lf 352291) (lf 352291)) (node (lf 13893181639) (lf 7231862342004387381256) (lf 13893181639) (lf 13893181639)) (node (lf 8929278100447367282850) (lf 1098992670636671056) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110510650499207) (lf 107212584484888) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926403964965) (lf 6862963501421172195358) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510062301381) (lf 129751902421006) (lf 121510062301381) (lf 121510062301381)) (lf 8389501005)) (node (node (lf 113809185431687) (lf 927848737165393964) (lf 113809185431687) (lf 113809185431687)) (node (lf 64324987412501) (lf 7822239241346715402292) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709085556881) (lf 114360618450986) (lf 123709085556881) (lf 123709085556881)) (lf 974951)) (node (node (lf 1237015) (lf 6862963493724590800912) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078618) (lf 9395920908) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 761931) (lf 8560226089090658467876) (lf 761931) (lf 761931)) (lf 3375377))) (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (node (lf 15369412773) (lf 1134993975837704220) (lf 15369412773) (lf 15369412773)) (node (lf 99135164195684672269221896) (lf 81373255860236) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15906676933)) (node (node (lf 9597722763) (lf 107214866432028) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577741) (lf 8264961087021922041886) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 93468420816916) (lf 1695823) (lf 1695823)) (lf 909419)) (node (node (lf 1225023080250851336) (lf 918841538581725238) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1098979476296319140) (lf 8265096207105371308084) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 102762974726248130400632900) (lf 114361155321906) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2072827)) (node (node (lf 6715326495144419672198) (lf 7822257235954015617040) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8389042205) (lf 116010825973780) (lf 8389042205) (lf 8389042205)) (node (lf 2056395) (lf 1098975077511102506) (lf 2056395) (lf 2056395)) (lf 3359007))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 12416589991) (lf 1008905279020367900) (lf 12416589991) (lf 12416589991)) (node (lf 119311039013001) (lf 7674584201973245181964) (lf 119311039013001) (lf 119311039013001)) (lf 16040911047)) (node (node (lf 42334217707533) (lf 123151745310748) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449600015) (lf 6715425585324827770924) (lf 7449600015) (lf 7449600015)) (node (lf 1071971074416656526) (lf 855780696156258324) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 7852679219)) (node (node (lf 936845489248256136) (lf 954873085252239432) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 105015642841255) (lf 8265069186607118663734) (lf 105015642841255) (lf 105015642841255)) (node (lf 974919) (lf 134153170223166) (lf 974919) (lf 974919)) (lf 16980549869)) (node (node (lf 7969822186296669536392) (lf 1008889885857382424) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819292319) (lf 16376291444) (lf 12819292319) (lf 12819292319)) (node (lf 16980386013) (lf 107764488994884) (lf 16980386013) (lf 16980386013)) (lf 3277107))) (node (node (node (lf 11208302727) (lf 3506553) (lf 11208302727) (lf 11208302727)) (node (lf 1044931881714614408) (lf 927851479636181020) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8634004080183119200394) (lf 8560145011103226118156) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 109412288176133265261412394)) (node (node (lf 918828891447050372) (lf 878304192522305566) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 102816485367955) (lf 7527172396562072010796) (lf 102816485367955) (lf 102816485367955)) (node (lf 44535388905489) (lf 104464611000356) (lf 44535388905489) (lf 44535388905489)) (lf 112434676543674628493180980)) (node (node (lf 46732801155093) (lf 774698303697944592) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341811) (lf 9298113878533520130106) (lf 4228341811) (lf 4228341811)) (node (lf 5973385289) (lf 828755800930730020) (lf 5973385289) (lf 5973385289)) (lf 3285391)) (node (node (lf 10478164980977407000588) (lf 7379508360984463310872) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 112713432342661) (lf 134154580066420) (lf 112713432342661) (lf 112713432342661)) (node (lf 123709823844560) (lf 1062977067220303976) (lf 123709823844560) (lf 123709823844560)) (lf 3195205)))) (node (node (node (node (lf 1106053) (lf 3375445) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 9298086838244058185752) (lf 1400995) (lf 1400995)) (node (lf 13893165191) (lf 936845488643768328) (lf 13893165191) (lf 13893165191)) (node (lf 7047258181) (lf 9002947964452679057476) (lf 7047258181) (lf 7047258181))) (node (node (lf 84122371432581) (lf 918841536568459288) (lf 84122371432581) (lf 84122371432581)) (node (lf 3020201997) (lf 9297933719155262193694) (lf 3020201997) (lf 3020201997)) (node (lf 121510062301325) (lf 101166882078734) (lf 121510062301325) (lf 121510062301325)) (lf 139104127639725)) (node (node (lf 711647915559436422) (lf 1135014320024813612) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64324987297813) (lf 7527109350565335220276) (lf 64324987297813) (lf 64324987297813)) (node (lf 1008921229322190992) (lf 134151828045866) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2023655)) (node (node (lf 3691192343) (lf 6862999522521609830416) (lf 3691192343) (lf 3691192343)) (node (lf 483381) (lf 950367282910494732) (lf 483381) (lf 483381)) (node (lf 679963) (lf 8781695104366632828964) (lf 679963) (lf 679963)) (lf 3522833))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 900814488306286620) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 11812306956) (lf 114912455614661) (lf 114912455614661)) (lf 15369543845)) (node (node (lf 10403045515) (lf 112161125400604) (lf 10403045515) (lf 10403045515)) (node (lf 8707655931444491223180) (lf 7822257243650597011486) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644900102929465358) (lf 104463537258516) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16040911055)) (node (node (lf 114908697059469) (lf 1008906383028650038) (lf 114908697059469) (lf 114908697059469)) (node (lf 1499191) (lf 7527109351664846848054) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 134152364916786) (lf 134705007206597) (lf 134705007206597)) (lf 2056435)) (node (node (lf 10330573011789929414664) (lf 8265096187314162008080) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 516155) (lf 14161330214) (lf 516155) (lf 516155)) (node (lf 1810525) (lf 1071957877793341482) (lf 1810525) (lf 1810525)) (lf 3490079))) (node (node (node (lf 13221601413) (lf 3457393) (lf 13221601413) (lf 13221601413)) (node (lf 15637733513) (lf 918834384642424860) (lf 15637733513) (lf 15637733513)) (node (lf 8560262138234951729288) (lf 828755799320117260) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9076870068535266164902)) (node (node (lf 81000834017453136196747268) (lf 138546787147804) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1360147564766511118) (lf 7822230229749414133804) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 44535523156041) (lf 9002812830075578630164) (lf 44535523156041) (lf 44535523156041)) (lf 16846315699)) (node (node (lf 10403094675) (lf 1008919579315667022) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 9298167919530025418806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777875) (lf 134153572876356) (lf 1777875) (lf 1777875)) (lf 2056439)) (node (node (lf 2080612379) (lf 6715326495137909162008) (lf 2080612379) (lf 2080612379)) (node (lf 581699) (lf 1071972720797663268) (lf 581699) (lf 581699)) (node (lf 1135030266232471756) (lf 130854233178222) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3178813))) (node (node (node (lf 13355835527) (lf 3391869) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 927853678659469340) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 8707908114877520871436) (lf 59928551661581) (lf 59928551661581)) (lf 15906726059)) (node (node (lf 1140973575) (lf 954852741804097566) (lf 1140973575) (lf 1140973575)) (node (lf 133602945163411) (lf 9298059827641410191404) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510223433) (lf 130852890460196) (lf 6510223433) (lf 6510223433)) (lf 139104664461525)) (node (node (lf 99516071190675) (lf 900799095143366672) (lf 99516071190675) (lf 99516071190675)) (node (lf 8254873651) (lf 9298086864632337252424) (lf 8254873651) (lf 8254873651)) (node (lf 794713) (lf 936845490522816548) (lf 794713) (lf 794713)) (lf 3350935)) (node (node (lf 10551960982613777399822) (lf 9297969744653746339864) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125908377247941) (lf 1099005866588143720) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 1099008063262589036) (lf 1990885) (lf 1990885)) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 1597573) (lf 1597573)) (node (lf 10773348927599370608674) (lf 810734797835190300) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 40136939708425) (lf 8560090965708674318344) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 8781695128555888640080) (lf 7852564549) (lf 7852564549))) (node (node (lf 10268844169) (lf 107212987154460) (lf 10268844169) (lf 10268844169)) (node (lf 97318390292645) (lf 7527082316872943042590) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 1044931880103510030) (lf 130305886822541) (lf 130305886822541)) (lf 130307497500845)) (node (node (lf 927828394321764486) (lf 918841538447507508) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 99517816152213) (lf 9297996781644673400884) (lf 99517816152213) (lf 99517816152213)) (node (lf 942163) (lf 13154779204) (lf 942163) (lf 942163)) (lf 7852597337)) (node (node (lf 10671562903) (lf 9297969740255699828752) (lf 10671562903) (lf 10671562903)) (node (lf 3959857181) (lf 1098994316951322636) (lf 3959857181) (lf 3959857181)) (node (lf 104576584825608356753915930) (lf 855780697364217894) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3293461))) (node (node (node (lf 1409392645) (lf 3260771) (lf 1409392645) (lf 1409392645)) (node (lf 12282290311) (lf 1008900880973791260) (lf 12282290311) (lf 12282290311)) (node (lf 114912455614601) (lf 114358605185036) (lf 114912455614601) (lf 114912455614601)) (lf 7047274535)) (node (node (lf 13624500363) (lf 113254932701212) (lf 13624500363) (lf 13624500363)) (node (lf 4228210727) (lf 8265042151815214858270) (lf 4228210727) (lf 4228210727)) (node (lf 114912858267791) (lf 130851816718356) (lf 114912858267791) (lf 114912858267791)) (lf 7449944145)) (node (node (lf 97316510998665) (lf 918841538850160698) (lf 97316510998665) (lf 97316510998665)) (node (lf 105015777091763) (lf 9297996782744185028662) (lf 105015777091763) (lf 105015777091763)) (node (lf 8117540287063797563540) (lf 15570763880) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16846250171)) (node (node (lf 1261056275853246472) (lf 774702701744455704) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 516127) (lf 1728696) (lf 516127) (lf 516127)) (node (lf 6510321693) (lf 8707800044979138199594) (lf 6510321693) (lf 6510321693)) (lf 3260709))) (node (node (node (lf 7231862348606289805445) (lf 3277173) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416491657) (lf 1135007169977434140) (lf 12416491657) (lf 12416491657)) (node (lf 5302231115) (lf 936845488912203788) (lf 5302231115) (lf 5302231115)) (lf 7047258185)) (node (node (lf 112711552835723) (lf 810734798842003486) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466419) (lf 7822239236948668891180) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 1098979474081218580) (lf 53331750412361) (lf 53331750412361)) (lf 7852679253)) (node (node (lf 12013756563) (lf 6346364587667236257808) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 9298059835337991585850) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728711) (lf 134154378182736) (lf 1728711) (lf 1728711)) (lf 2023615)) (node (node (lf 3959676955) (lf 9297870665461944008728) (lf 3959676955) (lf 3959676955)) (node (lf 1613893) (lf 116010423550002) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 1044942877501489220) (lf 1843297) (lf 1843297)) (lf 3375425))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 837764100167843978) (lf 954876376337989660) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100344827939107644646129676) (lf 91268994875406) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16846250155)) (node (node (lf 43432789794827) (lf 1008895937332641822) (lf 43432789794827) (lf 43432789794827)) (node (lf 8929043885775664726162) (lf 7822347323339725979692) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912858317001) (lf 104464745218086) (lf 114912858317001) (lf 114912858317001)) (lf 1135041812513980628)) (node (node (lf 117108257235077) (lf 1008885487810871312) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015911276715) (lf 9298113888429124780108) (lf 105015911276715) (lf 105015911276715)) (node (lf 729113) (lf 1098975077108449316) (lf 729113) (lf 729113)) (lf 3211529)) (node (node (lf 105014031999119) (lf 8264961083723387158552) (lf 105014031999119) (lf 105014031999119)) (node (lf 7822338331541218279556) (lf 7010393326728413020168) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 1062950679075455026) (lf 1990887) (lf 1990887)) (lf 3424585)))) (node (node (node (node (lf 1597575) (lf 3359067) (lf 1597575) (lf 1597575)) (node (lf 12148121765) (lf 918821190502694940) (lf 12148121765) (lf 12148121765)) (node (lf 44535120437257) (lf 8781695088973470040072) (lf 44535120437257) (lf 44535120437257)) (lf 16443580645)) (node (node (lf 7379382255801213173892) (lf 100066497314844) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739125925) (lf 9297969747952281223198) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707800064226900869260) (lf 1062950676659535886) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1067481769849749676)) (node (node (lf 44531361898509) (lf 837769597188259894) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702591025317) (lf 7822338320538517733428) (lf 134702591025317) (lf 134702591025317)) (node (lf 1990867) (lf 15973351534) (lf 1990867) (lf 1990867)) (lf 206716105719896)) (node (node (lf 12282159251) (lf 9297978747454954586128) (lf 12282159251) (lf 12282159251)) (node (lf 1024053) (lf 9932791828) (lf 1024053) (lf 1024053)) (node (lf 1810587) (lf 8781587019075087368230) (lf 1810587) (lf 1810587)) (lf 3473689))) (node (node (node (lf 4630683653) (lf 3244397) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981061849222) (lf 900818886352863260) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906181) (lf 134149814779916) (lf 128107668906181) (lf 128107668906181)) (lf 16577798375)) (node (node (lf 42333143932939) (lf 116553870237724) (lf 42333143932939) (lf 42333143932939)) (node (lf 7449436175) (lf 9298086841542593069086) (lf 7449436175) (lf 7449436175)) (node (lf 131405532717199) (lf 828752501322055700) (lf 131405532717199) (lf 131405532717199)) (lf 202317522370640)) (node (node (lf 792713258540826760) (lf 1008913531397734458) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 105015777091751) (lf 7822338321638029361206) (lf 105015777091751) (lf 105015777091751)) (node (lf 729159) (lf 114361960628286) (lf 729159) (lf 729159)) (lf 14020088513050675347548)) (node (node (lf 119309428007061) (lf 900803493189877784) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228309023) (lf 14161674320) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 1044932981896839218) (lf 8389369933) (lf 8389369933)) (lf 3162411))) (node (node (node (lf 4764852231) (lf 3408249) (lf 4764852231) (lf 4764852231)) (node (lf 15637881009) (lf 954865381221548060) (lf 15637881009) (lf 15637881009)) (node (lf 13758980235) (lf 855785093665898508) (lf 13758980235) (lf 13758980235)) (lf 128108541542600)) (node (node (lf 112711552835717) (lf 878301993499017246) (lf 112711552835717) (lf 112711552835717)) (node (lf 92487031319405306755432466) (lf 7527109346167288709164) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750412305) (lf 93469494558756) (lf 53331750412305) (lf 53331750412305)) (lf 7852564565)) (node (node (lf 46730922074131) (lf 7526956208386795044880) (lf 46730922074131) (lf 46730922074131)) (node (lf 12416639129) (lf 7822347331036307374138) (lf 12416639129) (lf 12416639129)) (node (lf 1630359) (lf 134156391448686) (lf 1630359) (lf 1630359)) (lf 2064608)) (node (node (lf 12550627475) (lf 8264916047727113371672) (lf 12550627475) (lf 12550627475)) (node (lf 97926681079912863791333380) (lf 116012436815952) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348688) (lf 1044949474571255888) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3506497))) (node (node (node (lf 9740205138888510980100) (lf 837748700024881168) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1053944578863022218) (lf 1135023662652096540) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912724082829) (lf 104463134605326) (lf 114912724082829) (lf 114912724082829)) (lf 8389501035)) (node (node (lf 81605370651179753903570950) (lf 1135014319085289502) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3557187621) (lf 9298167914032467279916) (lf 3557187621) (lf 3557187621)) (node (lf 114912858284177) (lf 97867943788586) (lf 114912858284177) (lf 114912858284177)) (lf 9298262528114529304756)) (node (node (lf 954846693886673028) (lf 6862900443329807499280) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 102816351084699) (lf 1062965519663857672) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272265) (lf 1062950678135930916) (lf 15101272265) (lf 15101272265)) (lf 3195149)) (node (node (lf 104464276177038) (lf 7822257240352062128152) (lf 104464276177038) (lf 104464276177038)) (node (lf 1630279) (lf 11812274184) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 1044939579503476798) (lf 1925315) (lf 1925315)) (lf 3391821))))) (node (node (node (node (node (lf 286731) (lf 3457359) (lf 286731) (lf 286731)) (node (lf 417827) (lf 9298059816646293913624) (lf 417827) (lf 417827)) (node (lf 15503794375) (lf 7010528434717234380808) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 8560226103384309628990) (lf 1876069) (lf 1876069))) (node (node (lf 10268778631) (lf 878301993096364056) (lf 10268778631) (lf 10268778631)) (node (lf 3020251149) (lf 7379472335485979164702) (lf 3020251149) (lf 3020251149)) (node (lf 130306155323589) (lf 130851414065166) (lf 130306155323589) (lf 130306155323589)) (lf 7315497005)) (node (node (lf 113810124972175) (lf 1135001672419213347) (lf 113810124972175) (lf 113810124972175)) (node (lf 3557072917) (lf 8264961099116549947444) (lf 3557072917) (lf 3557072917)) (node (lf 123709085524113) (lf 127554758180906) (lf 123709085524113) (lf 123709085524113)) (lf 974903)) (node (node (lf 1677910035) (lf 7379472327789397770256) (lf 1677910035) (lf 1677910035)) (node (lf 1126004372998013082) (lf 14161117196) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 761883) (lf 8707800041680603316260) (lf 761883) (lf 761883)) (lf 3440913))) (node (node (node (lf 1597587) (lf 3440993) (lf 1597587) (lf 1597587)) (node (lf 99517413499013) (lf 810742494416699420) (lf 99517413499013) (lf 99517413499013)) (node (lf 99135754491495030974873608) (lf 90169349013516) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 15906676901)) (node (node (lf 10403029131) (lf 109962102112284) (lf 10403029131) (lf 10403029131)) (node (lf 130303739076749) (lf 9297978755151535980574) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028197556239) (lf 11812372500) (lf 61028197556239) (lf 61028197556239)) (lf 909415)) (node (node (lf 1225023080250834952) (lf 927848737836482614) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1098979476296319124) (lf 9298113875234985246772) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 102762089264516544363790356) (lf 127555295051826) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16980599027)) (node (node (lf 1253401) (lf 8264979093723850162192) (lf 1253401) (lf 1253401)) (node (lf 11658900732827557789724) (lf 1044951121959649300) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 1663131) (lf 855785095679164458) (lf 1663131) (lf 1663131)) (lf 3408159))) (node (node (node (lf 13221568645) (lf 3375473) (lf 13221568645) (lf 13221568645)) (node (lf 11879637129) (lf 1135006070465789980) (lf 11879637129) (lf 11879637129)) (node (lf 8560262142083443769540) (lf 8560027917512914272268) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040911015)) (node (node (lf 42334217805837) (lf 123158389325852) (lf 42334217805837) (lf 42334217805837)) (node (lf 1360121175145234446) (lf 6862999537914772619308) (lf 1360121175145234446) (lf 1360121175145234446)) (node (lf 1071971074416623758) (lf 936845489449074708) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16577896691)) (node (node (lf 936845489248239752) (lf 1008916280780783688) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105015642841239) (lf 9298086854736732602422) (lf 105015642841239) (lf 105015642841239)) (node (lf 581655) (lf 114362363281476) (lf 581655) (lf 581655)) (lf 16980549853)) (node (node (lf 972878684850667656) (lf 1134990677302804504) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 105015844192414) (lf 116010289233956) (lf 105015844192414) (lf 105015844192414)) (node (lf 14832804045) (lf 114361558761552) (lf 14832804045) (lf 14832804045)) (lf 3359031))) (node (node (node (lf 13355786375) (lf 3539321) (lf 13355786375) (lf 13355786375)) (node (lf 1044936279761125512) (lf 954873077803057180) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1679437) (lf 7674728317161321299980) (lf 1679437) (lf 1679437)) (lf 16040960235)) (node (node (lf 918828891648401540) (lf 900827138461597726) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 133603213615283) (lf 7600959372857044434988) (lf 133603213615283) (lf 133603213615283)) (node (lf 6510223437) (lf 114360215797796) (lf 6510223437) (lf 6510223437)) (lf 139104664576213)) (node (node (lf 46732801187861) (lf 810727101253779472) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341803) (lf 9298167921729048674362) (lf 4228341803) (lf 4228341803)) (node (lf 729173) (lf 7674611236765148987428) (lf 729173) (lf 729173)) (lf 3293443)) (node (node (lf 1302559) (lf 7527082313574408159256) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 1062965523690389572) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 1071984266475061352) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227973)))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 8265096191712208519192) (lf 1466531) (lf 1466531)) (node (lf 15503777927) (lf 1044931879700856840) (lf 15503777927) (lf 15503777927)) (node (lf 7047258149) (lf 8707908145663846449220) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731907717) (lf 927848735823216664) (lf 9731907717) (lf 9731907717)) (node (lf 7315234853) (lf 6715425577628246376478) (lf 7315234853) (lf 7315234853)) (node (lf 130306155323533) (lf 855780695753605134) (lf 130306155323533) (lf 130306155323533)) (lf 130307900154029)) (node (node (lf 7600770206283894702214) (lf 819754099167117364) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101716973740197) (lf 7600896326860307644468) (lf 101716973740197) (lf 101716973740197)) (node (lf 1008921229322158224) (lf 11946819634) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2023607)) (node (node (lf 2080563207) (lf 7379508356586416799760) (lf 2080563207) (lf 2080563207)) (node (lf 483373) (lf 1044951121422778380) (lf 483373) (lf 483373)) (node (lf 1007691) (lf 9003056033251550101540) (lf 1007691) (lf 1007691)) (lf 3178773))) (node (node (node (lf 1409359877) (lf 3539297) (lf 1409359877) (lf 1409359877)) (node (lf 3691307015) (lf 918828887084204060) (lf 3691307015) (lf 3691307015)) (node (lf 128106595147973) (lf 12349177868) (lf 128106595147973) (lf 128106595147973)) (lf 9003074085041038983332)) (node (node (lf 11476787339) (lf 112155286855708) (lf 11476787339) (lf 11476787339)) (node (lf 1062946280693907596) (lf 8264979101420431556638) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100949364644900102929432590) (lf 114359142055956) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 131407344877774)) (node (node (lf 97316511015049) (lf 1008913531129298998) (lf 97316511015049) (lf 97316511015049)) (node (lf 11437512784544503578646) (lf 7600896327959819272246) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510330671253) (lf 12752191550) (lf 121510330671253) (lf 121510330671253)) (lf 2056427)) (node (node (lf 1261056275853262868) (lf 9298113855443775946768) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 4228341791) (lf 14161362986) (lf 4228341791) (lf 4228341791)) (node (lf 6510321749) (lf 7231979454286396899370) (lf 6510321749) (lf 6510321749)) (lf 3522847))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (node (lf 12416589989) (lf 927841584031383580) (lf 12416589989) (lf 12416589989)) (node (lf 8560262142083443769480) (lf 7674611223571009454092) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1908841)) (node (node (lf 81000834017453136398098436) (lf 138551552344092) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1360147564766478350) (lf 8264952087519248678956) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 53331750412365) (lf 936849887495585812) (lf 53331750412365) (lf 53331750412365)) (lf 9224480056519836713138)) (node (node (lf 12013707411) (lf 1135020368882270286) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 7600959380553625829434) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777863) (lf 127557308317776) (lf 1777863) (lf 1777863)) (lf 2056431)) (node (node (lf 1946378251) (lf 6862900447727854010392) (lf 1946378251) (lf 1946378251)) (node (lf 1614019) (lf 1098994318561935396) (lf 1614019) (lf 1614019)) (node (lf 794719) (lf 936853187909517374) (lf 794719) (lf 794719)) (lf 3244349))) (node (node (node (lf 11208417415) (lf 3416479) (lf 11208417415) (lf 11208417415)) (node (lf 90068884532266470469812234) (lf 954875276826345500) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100344827939109294114947140) (lf 8781713105571002810380) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16846282987)) (node (node (lf 2080514063) (lf 954849988058832926) (lf 2080514063) (lf 2080514063)) (node (lf 133603213598867) (lf 7822338316140471222316) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750363153) (lf 134151425392676) (lf 53331750363153) (lf 53331750363153)) (lf 139104664461493)) (node (node (lf 117108257235091) (lf 918813493921284112) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959775259) (lf 8265096218100487585864) (lf 3959775259) (lf 3959775259)) (node (lf 6510288921) (lf 1044931881579905060) (lf 6510288921) (lf 6510288921)) (lf 3514795)) (node (node (lf 10551960982613777367054) (lf 6863008534118911098904) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 117111747289221) (lf 1099008065611399276) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 1099009162774216814) (lf 1876163) (lf 1876163)) (lf 3211591)))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 1138823) (lf 1138823)) (node (lf 10773348923200854310916) (lf 819741997224149020) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453641) (lf 1044936277747367944) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564517) (lf 9003056057440805912656) (lf 7852564517) (lf 7852564517))) (node (node (lf 110511187435657) (lf 94568939094044) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390292621) (lf 7600869293167915466782) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960629901) (lf 1062946278613024782) (lf 130306960629901) (lf 130306960629901)) (lf 139104127393965)) (node (node (lf 927828394254614662) (lf 927848737702264884) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134702322573477) (lf 7822320306140008218676) (lf 134702322573477) (lf 134702322573477)) (node (lf 679955) (lf 13960085584) (lf 679955) (lf 679955)) (lf 1693418338862825560)) (node (node (lf 10268893319) (lf 6863008529720864587792) (lf 10268893319) (lf 10268893319)) (node (lf 8389091357) (lf 14161133582) (lf 8389091357) (lf 8389091357)) (node (lf 1810643) (lf 1071953479478394918) (lf 1810643) (lf 1810643)) (lf 3375385))) (node (node (node (lf 2483134469) (lf 3309923) (lf 2483134469) (lf 2483134469)) (node (lf 15503646887) (lf 1135001672419213340) (lf 15503646887) (lf 15503646887)) (node (lf 119311039013061) (lf 127552744914956) (lf 119311039013061) (lf 119311039013061)) (lf 7449927719)) (node (node (lf 7453250302387237781643) (lf 113262784528412) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2886000655) (lf 9298059819944828796958) (lf 2886000655) (lf 2886000655)) (node (lf 131405666967695) (lf 134150351650836) (lf 131405666967695) (lf 131405666967695)) (lf 7315726417)) (node (node (lf 114908697043081) (lf 927848738104918074) (lf 114908697043081) (lf 114908697043081)) (node (lf 101717107957927) (lf 7822320307239519846454) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406036) (lf 15839199340) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2072701)) (node (node (lf 84122774184073) (lf 810731499300290584) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228341815) (lf 1507423) (lf 4228341815) (lf 4228341815)) (node (lf 6241820749) (lf 8781587021274110623786) (lf 6241820749) (lf 6241820749)) (lf 3309861))) (node (node (node (lf 1105927) (lf 3309941) (lf 1105927) (lf 1105927)) (node (lf 15637880997) (lf 900822184887795740) (lf 15637880997) (lf 15637880997)) (node (lf 5167996939) (lf 1044931879969292300) (lf 5167996939) (lf 5167996939)) (lf 860233)) (node (node (lf 95117487743109) (lf 878300893987373086) (lf 95117487743109) (lf 95117487743109)) (node (lf 32439284441139) (lf 8264961094718503436332) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465225) (lf 8560226080294565445652) (lf 5436465225) (lf 5436465225)) (lf 8389566565)) (node (node (lf 7748434236364146507923) (lf 6641512492847125954576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 7822338323837052616762) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023635) (lf 129757942218856) (lf 2023635) (lf 2023635)) (lf 1958079)) (node (node (lf 10671579283) (lf 6862963498122637312024) (lf 10671579283) (lf 10671579283)) (node (lf 46734412161093) (lf 14161477808) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 1062957276011003972) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408193))) (node (node (node (lf 13745036271623) (lf 89619861569552) (lf 13745036271623) (lf 13745036271623)) (node (lf 1053944578930204834) (lf 1008919572671741980) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 100344827939109294114897932) (lf 93468018163726) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 15772246187)) (node (node (lf 2080497671) (lf 1008893184392585246) (lf 2080497671) (lf 2080497671)) (node (lf 8929061900174174208146) (lf 9298086849239174463532) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085573325) (lf 114360350015526) (lf 123709085573325) (lf 123709085573325)) (lf 1135041812513980596)) (node (node (lf 117110136316053) (lf 1134986279256293392) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015911276699) (lf 9298113889528636407886) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272277) (lf 828760198977306660) (lf 15101272277) (lf 15101272277)) (lf 3227913)) (node (node (lf 87421510402190) (lf 9297978751853001097240) (lf 87421510402190) (lf 87421510402190)) (node (lf 8412634141899923931268) (lf 7674476113383164837896) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 1071957878330212402) (lf 1892547) (lf 1892547)) (lf 3457353)))) (node (node (node (node (lf 1204363) (lf 3391835) (lf 1204363) (lf 1204363)) (node (lf 11611185285) (lf 927828389891653660) (lf 11611185285) (lf 11611185285)) (node (lf 57729259970569) (lf 8781713103371979554824) (lf 57729259970569) (lf 57729259970569)) (lf 15638241477)) (node (node (lf 1138699) (lf 107214597963804) (lf 1138699) (lf 1138699)) (node (lf 130303739125901) (lf 6863008537417445982238) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132620) (lf 8707800029585975410702) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1135037413930401964)) (node (node (lf 44531361898505) (lf 837769590745808950) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025301) (lf 9298077846437966217268) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728659) (lf 16376004724) (lf 1728659) (lf 1728659)) (lf 206715971502168)) (node (node (lf 10671546503) (lf 7379535378184181071888) (lf 10671546503) (lf 10671546503)) (node (lf 368669) (lf 14161182740) (lf 368669) (lf 368669)) (node (lf 1728715) (lf 855780697632653354) (lf 1728715) (lf 1728715)) (lf 3490073))) (node (node (node (lf 4630814725) (lf 3260781) (lf 4630814725) (lf 4630814725)) (node (lf 11879637157) (lf 918833285130780700) (lf 11879637157) (lf 11879637157)) (node (lf 119310502109321) (lf 6272631652368769122316) (lf 119310502109321) (lf 119310502109321)) (lf 15638257863)) (node (node (lf 42334217674763) (lf 116561319460892) (lf 42334217674763) (lf 42334217674763)) (node (lf 4228177935) (lf 8265096195010743402526) (lf 4228177935) (lf 4228177935)) (node (lf 131405532684431) (lf 8560027921910960783380) (lf 131405532684431) (lf 131405532684431)) (lf 202317522337872)) (node (node (lf 936828446616682632) (lf 1135009371618508858) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 135802505339063) (lf 8265060179407863906358) (lf 135802505339063) (lf 135802505339063)) (node (lf 974937) (lf 127556100358206) (lf 974937) (lf 974937)) (lf 16980599029)) (node (node (lf 828746454143238280) (lf 918817891967795224) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015911309471) (lf 15570985064) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241755165) (lf 1062947380406353970) (lf 6241755165) (lf 6241755165)) (lf 3359023))) (node (node (node (lf 4765048839) (lf 3424633) (lf 4765048839) (lf 4765048839)) (node (lf 15637815433) (lf 1008908577555300380) (lf 15637815433) (lf 15637815433)) (node (lf 15772278987) (lf 936849886958714892) (lf 15772278987) (lf 15772278987)) (lf 1925227)) (node (node (lf 774698310208405636) (lf 837756396002107422) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 102816619602099) (lf 7822257251347178405932) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436465169) (lf 11812503588) (lf 5436465169) (lf 5436465169)) (lf 7852433461)) (node (node (lf 29139004497941) (lf 8264825971336519286800) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622745) (lf 8265069188806141919290) (lf 12416622745) (lf 12416622745)) (node (lf 2023575) (lf 6272640672762163413028) (lf 2023575) (lf 2023575)) (lf 3162371)) (node (node (lf 12550627467) (lf 9297933715856727310360) (lf 12550627467) (lf 12550627467)) (node (lf 97926681115941660810297348) (lf 127557510234216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457315920) (lf 1062963873080770640) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522881))) (node (node (node (lf 9740205143286557491204) (lf 878304191582781456) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1417261) (lf 1135030259721961500) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 107761669537806) (lf 130305886871749) (lf 130305886871749)) (lf 7315742797)) (node (node (lf 87420906365067) (lf 878300894926897196) (lf 87420906365067) (lf 87420906365067)) (node (lf 3557187605) (lf 6863008549512073887796) (lf 3557187605) (lf 3557187605)) (node (lf 123709085573265) (lf 12349423658) (lf 123709085573265) (lf 123709085573265)) (lf 1135041811574325428)) (node (node (lf 954862087250813074) (lf 7822131135164449013776) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 138001260109995) (lf 1071972718918615048) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272217) (lf 1071957877390688292) (lf 15101272217) (lf 15101272217)) (lf 3244301)) (node (node (lf 855771350710796430) (lf 8264979098121896673304) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 5302198343) (lf 12349145096) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 1044949475108126800) (lf 1925283) (lf 1925283)) (lf 3440973))))))
set_option maxRecDepth 524288 in
private def p31466 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x76c7458fa69f2f15d47cb4fab9f021c6a7d4c17902e200a27d3c1a11f4b076c0ff4fa38cae10a27d0c5c90e953e7e06181e49f3b11642d54f9b8b4e12827ccc71b061606ba77ec56d1c561b7c77e4f97835e3b9c38d434f90de21721a6c34d0abe0d3a7cac1991f2715ec0e14f918b3616741c24f8f8a261b642944f8d8cae1afa7c5c1eb1df33be41e44f89896e044a7c3c59d1e3d3c661e08f189f0b1c3c3ac4f83812e39627c0ce5510b93dfe046808100513df636f871a9ef706842ce8f79878a07e2758ceb1065d1f1e43a87c69eef217438d4f0d8a2616bc71586df1e193ac675887c69eeb0ffc40ac875102a152a7b9c7090e1a181229bc57b0a6d3dc632b8d348fbf1f843ef4807909e201a7b7c07b03653db61d88f6b8b9e3d94415c82b105a1f741e44f6982c206ba7b3c0c318710b5e38382d69ecb15b42da85da9d173a2c1c34f63870a3d8616a832e9ebf0f0c7184f5d82ee14da7adc5711eb3195c38e45d78ad613b42eb4f57820e39227aace21005106b603d81ac9e2716d47894f278faa1f7443a882d0f4a20ac79381ea9dbb146476e4f539e26062441781eb0f5f1f843d74f518b8614142f24f4f8f520cbc3e4c8610f913d362da856f1e263d2e0d78f49904e1e6e430879a9e8f0c246724f458faa1f7443a882d0f4a20ac0f585870bb53c8679087a49e8712dc357472d8e5e1cb43024f418a3a1cb43674f3f8e620f0c3ac4f3d820e130a79dc5190a6d3ce61f185329e6f347479accfb057233c2799c5190a653cc6416882a9e5f053c1784383870606ba796c1891e153cae0cf84090ac13ca62e980ef03dd3c9e2a085da9e4b0b7c1c04f2385be0e12790c87510453c7e0d081f89e3b076407f81f69e0715a42898f029e3720ac41687dc901f144c2b4818902ca06bc3cb879910ea21bc3d2880f03d6161c2944f1985be0d4278bc1db1c620e140cd81a105e93c561df81a11c613c4e2b785da9e2310142274f0f90de21b2786ce570a513c2e2e983af03aa07aa784c42b1e0f203c43787f29e0b144c2b185291cae38aa781c529035e3c06407886f0f313bfe0cc81c28f5b20b43d647a390de1e8a77ec71b1df720ac41688649df31e9443a87d49def066438783509deb06547184ef383be118c2d54ef183b207e210bc03f042d3bbe2e383e30a693bb62ba81b29dd702a474447bb80fa1eec43487728c97192c32485609dd317ec2ff815505ed3b9e432879f905a1e7a772c12b01bd3ace3208eb281cf02cc2d540e381c6003c0734ee38cda09da76dc61f1db53b7e1078ede9dc301a42b047d1908a1f4276fc14f06323a4276ec5c10a6d3b6e217865c9db302bc13c4ed78b56388424080e49dab128c3d847eb90421faa769cea10f613b460728ecf8906125c2d54ecd880e113a765c14f1d9301240bd4ec78cc61a22762c40900513b0e1e5852307bd3b0610785f30bf608f400c82f89d7f083c00b801f047a17d417c4ebd8402185c18482149d7715e42b04eb980a214c40c0467180a219c275bc6670d353ad60ef81dd00513ace035823c8efb21ac3be4eb190ea216a3afc75f00153abe0ee83848ec31d840054ead8c4e1a6a755c6750b5520f642c883c87f70f3c24a83fa9d530f2c30a852307c13a9e2bc85369d4b124423f85aa8f8721a43e147718ee21e8242bc5a5093d1da6372816b0ed2215a751c3cf07f5215603885609087211442a476d8eda210a750c8690f7520e62f3876d10713a7e1e8806d097e19142084e9d8d323a6e334866b0b5508ee30280290476181401487111d33068c1aa4e97803e09c417b4e958d921bda3e2c66d04f11d963b287c48f7b0f3c029862d07ed1e561e780530c5a0fe23b4c7690f29128e43487bc893b128c2cc849c9d271dfc42c87e69d231b2417b4e8f907a1ece42c87b29d1b184c01d821a9d1702bc744c67304f11a862e085770bc91a7e34f85eb0d413a1e3c28e8590ea1e92741c63b1c75045630f865c8227044c00b81149d031b2418b86fa9cff0c4c19a83609cfb138c32b8e12997f0c241858cbe9cf702d42d54e798d92187437a4e77815e19b413e4e758e3a39ce1e4885f10c21f62738c8631cdf213c3fb4e6d8afa141c2f24e6b8a3215dc2b04e6989ee357e22c84c2887b080c10082051abd10be21e842f0ac1399e33986ae9ccb2f6c2b04e638cea09e2730cdc90d6e372a72fc3890e6b1cd439986049cbb38f40ff845183b200a2225c4510a9e112a338c3cf0a6218a41fd466f8ce219bc2d54e5b8b02071272cc581038d395e4128e5590de203a729c1d9016d39462da81e50bb21e8c43788249c9f11542384e4d88c21322404c2090416099a3a6c5610e9a16aa3b7c76f1011392e1af817703893926202845909ea130a723c40509f6130a722c72b0e95390e339827c9c8317d42fd86cd0d5e1d6271fc1b307071e9443a8796839319dc2d541bf8392154c0df4381870616a41c04e3d8336075c0ff4e3b8c3a197271cc68b0d221812570cae114be0e3c51a4ae187220e7c5704e3789d6030c0914e358ba607347144e338d1a1a4c3024e3183b607e216bc2d7065d38be1e584ed09ce0f72716c5750e3538a61d98e289c57173c2b185af0bb538a60c881ea9c4f173c279856f0bbd38962d885cf09d2388e2b785d69c43029c05585aa9c3f053c17a4e1d8402085a70dc04901c1) (ReplayFast.packedGroup 6 0x41f60578e8890bf1ea4402885ea0f741c4773902c90e721cc29246818d021cf2212c547084941e633d86bca0131b4480450778cde12f42325075880a130a839c45d093541c60c681b2a0df0ffc255506d808e0fd2835c45b0b5521860d18860a0cf419c40650699cae1492833ce8503d1419629390639caa20942ed480190022042830c0e90959417e2938e55104a1762783c5b707ae3c1c293505d8d52416e25486b90edf1dbc4285055a0aa1d6282cc19b0051415e34286bca0ab1a8c25750538cae353a828c6f10a75413e31483f69f033e04292504d88b21302825c6a301d20ffc25746ff8d5212ba37cc6ff0bda1be27bbc5690db216e42948f031caa15247bb44158e0e15a428986d90b7240b442d885d102a395420a8524a093164425550478bb2395c29450458336055a821c6470479410633786ae86db0db42ca4e4b8b7e05847b483d71c9540fe72a85268ecf1d9c40d503d8c3e0fda81dc5791e753f8e3cd88170aea3f8c7b44e99846a3a6281cc0a901c93d367a68716a06f195c2154f27902e3c9c7a283d50da214ea3c7c75f0f1d40d636c902ca04b014c316822a9ecb3bec2ef4f4d8a8a108a7a2c6570e3d3c9e80088170cae3fc2782c5750bbd3b8e35484a89d2f11542544e8d85be0d32728c05107ed392e780852688f711ec2d54e418c3e0fca3b0c02f02ba01f43b0877490eb010c023853490df068c435c0670ac121a635486bc90c30674014485f8ba2409242cc5cf1e99213e2e78f44908b173c793483b8b9e394241bc6cb1c8120d62d78f04901f174c40742178c32085a419c5cf1ec920c61068ee2905b008474b482184023a3240fc57b1c9507b62e981ec8bbf173c2ef42dd840e0b72137c20504dd0f761e583dc87bf0f2c1ef43e187960f8210ac2010429086e100821a8957174425545298a2614a2292c5130a4917762e785dc83e3174c0f841e98ba607a20f7c5d303dd12be2e884ae8953174425444ad8ba212b210cc2010431084e10082128fdf20b43f7478b905a1e2a3fcc82d0ff11dde42c8776903321ac40c476190d61d823f2c86b0fc91e4643587909003213c4004789909e1e223f8c8610fe1205e430885e8ffb21bc40b47d390de1ff2332c8750cc9165643a85948f7f21d43df476b8fa61daa3f6c7d30fd91de641087788f2721143c9481d90d220723afc8690ebd1e0e43487828ccb20ec33245e7906a179a40ec8310bcd206e41b85e6903320cc2f34595903a165240bc81f0b29152e40d854a8fe3205c2a547ef9032152a201c7ef08051dae3f8840280171dac00547638ec6002a819c6350467080c11945d78b9e175a818c19103d7174c0f545d98b9e1762817c3130d92054c19c82f49e7315e42e38f38a05b1c1c7164e298ba638a21f3c5c907cd3ff62c08ffc9e5f083c7974ea9807a3aa2759c20b1d653b661068ed89dd708347754e77841a39da740c62b1d013a461078e90a057191c7334e63841a398a721c20d1c8508ae104822a87e70f3c1f943f9879e0fe2367c51d0d9d055e28f8156847b082c11e4275841a09d229dc5190a7514d628c85348a73146429c446587a611921fac3cf07e90fde1e783f688230f44208427d841a09f213bc20d04ed09ee106827a84f3083413c42f7841e0bda17cc20f05f10bd610782f485e3083c17842f3841e0bca70fc20f1c3d405e2be90169f4f0efc7d34f418e123d02814c1930381409e2038560a04b07a42c884aaa047101427e844e9c4715bc2e781b31e92388a810c459093d407e281844887cf146437683e69fcf05947f3501d880a15827ecc07510e70f54224483d8a462f8a3f3c83d0fcd1fd67ec87f48fc31f844394f079e0e108a789c5cf1e251fde42785450fee10a280dc0ff020600a280cc57f0eb9405e2e185010bc9176e2e785daa02b1c1c38d501383663b9c38e50118b8613dc24c500f86b605dc7ca500d8ba606240f5500b89da1afa804c1591e75401e2a087a4a00b1ca43938604a00716742d4874aa00321843fa4fff9e9206aa7fec195012e07027fdc3b107913fe677d871c9fef030c61a4ff58a3e15827f9c6ad09813fc62118fef8a8a1c727f6c3c51f093cf620284fd1e793fae383871c9ebb15ec7ae4fe981b200a2293c5130a4d3f9e36f8f029fcb16ec0b08f029f17174c7c547a58ba60f243ea87d910ea21843d2885f03d63f8e2a4871c9fc30ffc2144fdf90061e127cfc5bf1f3d3f763608fdb90be3f66430884a9faf08241924fd587ae108a7e9c59d0e953f463d487c906651d9e00588210ecd14ce1e085329f9f16d40e68f538ba63d4a7aec6f11eb93f361c081df1d1308347444fcb831206ba29bc5190b9214da7e4c1df08ba16aa7e3c51302b214a27e2c55d03813ece737879c90273ecc43147e1905a204a3c6c7e10f193f0e3cd87869f8301b40884fbf8f2e200e43a88029f7b1cac79147c58082037a0dac20d0f8906ae0da854103551e863d085d1095a1f844054fbb8f8e1f527dcc79b0fb1059e289856702ce1b7c2dd85289e73146479c4fb78186134c0914eef8a323bba7dac04d01bd3ece35f884d909e2132299c2df1f590f9e1f385329d4f14642e486f11d4d3a2e3878e8b1e7d3ec61e18ef49ed315a47b44f5d8a3217247ae47c1909e1f027d7c5cb0e953eb61ad8ef690db14647ae434f869e21b2745c7310782)) (q (ReplayFast.packedGroup 6 0x15b48e985dea42f213441451d3a3a620a290ac5c90b963a8a909c4130cb94846315831d0df5483e00880e0a41b0a1c1408c449ad3313c1468d6698a30cac0a782f898933124143828d1ad1312662882811891482e007801f02f94826006801902f9481e2b684e722cd481648e89211ee531766d3828718b9480e00d801d1ee5480690084ed09ce250a900c94709ae2532823c563208d47fe3c6882ea3fb030c09351fb98560a0461351f98ce609da8fbc087005147d608386aea3e701240c050cf8c8e433a4aec4f309ce25728f8c56d0bb547be25685850bb147b62d885d8a3d716c427385d8a3d3042c0848028a3cf01348f2c0a501c1478e3688f38a3c302a407051df8ade13bc03d85df1e9241c28eec20b041209928edc04f00a614d28ecc5f70bfa1aba7fccff90bb1475e2fa865ca3ab17ac3575159847a1c3432387588fe3136c520478f805e40340f7858d039a074c0e880590fe205ac1e6878ea013132c2ef4f65902e1e6c8044eef8ada13b47b28f58866315e479c8eef0da205648ac42038406081c19851d3909a1af28e8c1df04f1473e2c584a8a3971eac40387a90ba6472a8e6c5750cae01ec0d98fb30855472e07883ff0fe2162c25551c98aea06ba8e3c575225140262ba902d201206ba8e0c5770b8246fc3648e1f238145663839158a38b1b248e1c6230ded46f679991bd1e75470637b86290a6946fe79d8f33029e46f6028817aa377143c8da850ca373118401451b78b4e07fa8dac5791ddd46ce335846498a7078c62951b18be619728d7c049009a14d28b4c57522d1406e8ce901b08a346740fe81fb033e11428d6c08f010600a28b9c04b22e546ae0528110a35315bc2ed51a79a1e0da467d51a58b4a12628d1c1db03f546862a9855d0899467e20681050985462604c844899c318a4226476b8bf61bea319c6330ed532a665482ff231132a6654830719c13e662ed8827102e1e6c7cc519d83ae066c0fc50638b5e418a8cdd11107b941160eb9044a333075c2d55197896e14328cac4cf2327115425650efa1de1ea282cc19f20b1280e2b3857114054646880871ca31f15f4283844e9f571b647d5518d8aea01ec838518b87ae3eae7d58524877306441dc44778b6e0f5c23b518985fa32821dcc3b905ad461e383915a8e5f1cbc3ac51858f661dfa8c1c2a91cee0aca625d18305020a34625518398820a1c6b15181829606928bfc5f50df545f6315822aa2f315b48bc438383120e0c806517b80a23a8a8bcc5670aea283a8bbc5b70a5110ce22184330ac145d631f863d0ac145862d785289a5b34b41809160a2e7189c153822aa2e316bc855516f831a0b5a7a5cf4b1c49458e0c681ae9a5b458c696516d8dbe16dc855516b87ae149a8b4c6571fd5459e38d8efb0bb145962ba88170f361c742a481aea2c70bf46775161861233828afc29f036945761398604a2b7159c36c85b9215545660c68f96a2af20e43dc51558dbe1b6c50851538db22c2289bc09b06ba066472c4e57a26e111a1dec1910779060e72b816682ff060c008817e907713a4061883aa2a3058442c514fa17a12ba8a6c6d90e35452e320823ca293003c04e415f82be21628a3c04b01bd45160578028a287022c0145141907201dc005513f82c23dda756c66d1d5944f636486faa27702a413c5139865e1f1c3cb4f2983123ca289bc0471d4544d61e985aaa06b40d477d8e2aa26716bc2ec51318db241ea897c0ef024944b622c84a0a257157c0ff512980f6195c84243bd877a3ca2893c677016a09e2892c1d522470eec0f6512183b63ef288fc04b0455447604580930051196e32c865b0c091dae3b5800aa237199c302481b90361fac1ee511985be445e3988384a16b03c485a84aca22b03c40f45113843644463f687b8a21f1ab43558604a21b18941fb510b83b204240fb510981d20ea40fe5107839a07aa847c4110ac12006224908f089d11de292880108ed441640b871ca2070d7c0e351018fde219287fce85100642e685c81e8a1fb03bc0f650fb8c3a38ec87cc5f50ded43de22e84a0a1eb1ebc43350f39e62176a878c0a501bd43be40b871aa1db1cc43ac50eb8ab6113a874cd3b0612338a873c7250e95439620284c0a1c706640e350e1810e065c0e050df902e40047a650a38d0a428c23750dd8aa2157c0e050db8abe070a86cc5a7093d435e31483f8a1ab0ffc74b505f8b5e158c27083d720bd434e0828028a0c7418c29450d187f2189424f50cf80d608f2866d09f0e95432e1e08758a19302540df50c785d61b3a862c54f0aba0712861c45909911bfe1ff86fea18318b47514e79864639e419550bf8abe071a85ec807105142ee0ca81c6a173151c25550b7899e3a5a818c3b903aa40c285ac59103d142ce333869ca1630f543688f32a15f06347b450ad8b4a1d2a3d0c18901e21e840d74f0987ae16dc7848526a1573eac29450a9809a0fda3f0c7e10e79429e3cd885ea14b3954294447388e6428e2c7873c8dc716e40b286e30a5142860d0870f078a0d4284fc5a50941427611b87110c99426e07481fea13300640bd5097900e1eaa84ad0050b553f1e3688fc6a12706bc848c5490e353ed624c80a51f69423e32d8ea2a11b38e4845c45b0931422638582e30d9d421e1bf85aaa10b41c47738feaa107007c0bd50818c3a38ec83fc5f50de9) (ReplayFast.packedGroup 6 0x98a99dc209041a0aa26dcc2ff1b714ce62a8855306a538ee3208e3aa07b10e481e5337829e0c4417a5335829e0e127c7c5671f1d4cce312866b0d314cc640b871ea65f19b434c532d8be61a62995c66d04f91e462a9855106a64b2c3c853298812022c2264f9783123e5a993c5eb0bf61bda992c0f10955470e98f91c28c730a9c34f4349a63e18e21a3c349068e1582991c2a50d3d4c8631186250a754c7e2f685fb0d314c762758d50a637159c2b88b6ea63310242275317899e47b298ac62704550d3e1a7871aa6270404869531184e20e1a987c79f1f954c3674283bc8c73188c37a45e7865e0ccc16e86390bcd45de20684c88f2308d401443db8b4e130a1e6c51322ee149440a814907b6017c31c81690f220f32985c56d0b621b7c2705309967601ec4ce53078db21b6c58253058bd208f27a5c18d1e954c0e2b685db104e205c3cd9092a60318948bd5069880a1f82270c4e107ae41a42ec52ffa4521cbc34c52fd8e6239ec1c3406580ca08f23b5c5eb0ed54bee1048322a5f316c48d452f78cf61b443a552f590ea0702163c6d92581031636f92c0818303bc27583b525da0f242a085490322063c3ea87d90fb63a143df88170f1207b438e8f5b024604940e98651018a030403f87731d42128c11982cf058e1a9413752ab8d524bc43b786bc9fcf4aac2a48fe6a5e713ac35492f10ede415a978c6a923254bbe2be84fb1e214bb607783b525d73be40f7500783aa0ebc80392e49fbb3f7438e4fbb87923eec19752e9876639cc81641b1843a063438388170f9206c4816832f25cf056436882d506514b960ea83af1f154b8e383818910b621744328e850f8e3c3c3cf900d065e47242c982d502b21cf436883289fcf16dc7f352e18cb6450e2be84fb080a111c227804722852066341867f1031404e2ba9012a5bf34bc1b38cfe869f0d3c39e4dab9b560da46fa52dd86b2087413152db87a2146c2b052d98b62175a96bc5190b921c9471052d581a2035c01450298af605bc8144f818ace3e02969c2e525a3064c0ab52cf8a9a15640e150db8aa2436a966c19700e54b2e107820b06a53f162a78fc4a593102403952c78c3e3a8a962c581013607027bec5671ef91ff628985b70ff94b0e45d88bf005145b644f889d00511d960bb92ba8bcf1d942f348738ace1b7c8b6871b02b221740e08e550aba21ca925c19924951c6638c853f0e3d3c2627186571e114b062db85670cae0f5c7c0cf810e3d4afe0cc8095257b0d740e345298ace14a295dc35f21914ae619583230d920be295bc8db11ba00a295ac19701120702959c09b25630d7c0df507589fa41d2957c6850cae138c22a83ff20b54ab62be84fb0bc94aae2ba816522d94aa60fe81fb0aa616742f252a78a9e1792952c4ff0bca153c2a984c30b4e07da951c5b722d506c60c687070aea205c3cd87c920e206c4199864f00ea08b41328269043a0d82902c70f240939867308dc6a0f715d483d4f598ad63d62842c575210941de2cc90769e1315947844f078aca3c1a7a2c56b1e8949f6336927ca08f16bc823419b833607da950c60f042944661e09118a0e315d47f544038aea41c21e6c3cd080549de31492769ca71184729521981524862501c57514053de60d08f78a2430efc89046e38ad21b8a10bc201042d49e62bb927887cf15e41f3529f85ce3d028dcc4c7098a10348dc529d8bae13b4414884d0d813aee28c8ebaa53713541ff84a8a53316ac83bc0b120ed3c663878f18a52f026c40f526fa4de0caa94ac1db0e56172c2d5529383b607da8c4c3cf07a215e48c452919e1e1cf2808c3cf07a64042947c5770b823cca946c3cf07a6170c2828498a5170f3c1e8857d0a0e4622944c3cf0c0217bc2bd85351e6605dc37b45298db214a2943c1b70ac1483604d920ca40f16c4903520d879e0f442c0844c9ad348346b4421184220a3c624437986f216aa942d21b05554a0e28d83d125031c3c0cc8560a4ff06841aa527d85321a726bfcdf705fa35fa93dc21d06491fd626b8fe10fea1b023f0c10108c2130a294c5b90fc214a282bc4eb20ad49e62e08534a4ef14c41fc52758bba3c840f6527387f21262938c32b0c4649be19186c90de90fee026862507f549b603a8126a4d700340078116a4d3083c1068388a2bf02a48af52678cf21812932c84f0791498e00980e4a4c3091c1aa525f815209d292ec6c505b9495601b9254a4b701f492cc7790f6d495e2f9869ca4ab032410d50138312404a929c05900f90db6209850886d70dac1b640c9a30a0322928c5eb04f908ce02d8232a49f0464089524d80c2045a41cc11901c1002616e80091071492e1ad81c6a4931a3c3025247814a043a922c0af1c85490e0e685b503c949062ee85df0b0a14f4255523f8ada177a899c563226548f6057806b022d0aee6e88da5057637ba91dc3250a620c8a91cc0311c3948de038806b098548d633682991db13d0e33386471e8548ce01b8e1ca4631ef41fb804704d548be21d87bca45b15fc7a8522b8d920bd28f2c041025247925b4c4e709b613b45b452298cce1a62729c1091ca542562e5909488ef159423b52278ad613542ec5225829a02b401452238ad6177a910c06b22b1487e2b8865721bd48762bd808d02ea070290dc27704fa02a41594441808e187c22083f6a4330a6c02580e4a3a7))) (q (q (ReplayFast.packedGroup 6 0x4f7c9f18eb112c2281c8e58a0ca7c72cec4ce89f727c306248e653df8d42132c2bb83c10e1e43b435193df27b7195c9ed53df940e44044d553dd873a03141cd8a72a7b742c442586bea39703c42b88707076606448e581eea14f062485353d982ca3dda9eac6af21d942462a09090a7a31c3c0cc90ed20bb12cc2b040c5a0ba0314877905d018a43fe1d1839314754176062878587360e741c68a60818b1d749ea93d10f0a031435085c10d0a41744b390ff27974e5c51c50ffa7a24f5406286a10b821e14342905d12ce132c1e0870f21da1a8c35e8847100643fc27d93cb148143fe35180c521fe28f29ebc0ef18f9417626584ff1cda290451e845507fe195c82e53d587461e129e9c3b503d94f461ce8784a1f73a7c2b04785a77a031487d8b290d42132c52385c10aee1e1458d93d327a22c229e9ce3521621ea29e8cb1b07821c3c87686a321ff1a8426585c10aee42c4425936a8f0b132c0e68e6d09f6265459180c308aa03c409190ff0f0943ee3ae839b21f542c632b8571102e42c42a28f5aa79703c48c950fb818a170487d8a5503220ecc38393cb14d64f3e7398f5aa79739b49768976a1f70f0438790ed0d4603142e085770d42119c9e58a6b0cae4f3c76e8f330f7a014487d8d59061233a29e7c6570da21c6443193cd909a4daa9e5c4cb1cda13ec4bb8a7901e2464c9e4c80b278f1f7c9e2c3b507914efe1c98b10a2a7134453c50ef948e3e7e1c88b149c970e341cd8a609a9b07341da81ea818b4ef406243a5876a34f2062c0c5074a0e8c1ce8a42874b03148a941e586ba34ea062c1e50df235340bf80c50db232dc72583a502c24b044f24e4b818a1b642db8f9f1fce0b1c4de40c58ace03149df8b1b13da06247254d4da1de0e8c37c90ef0db20794233839d147a0f5c6a683f30c3e195c6ac53c3858e292a877c1e5018a07341cd8b29163615fc27193b521de138c2b381991e0e05649e0c35d0385031653580c5148d07960f29153278607941ce9152879b0f5422541e5879a079436c85b7073a0e8c7cfc9b703121a149c141e58b6e4efc5238b2913da05840e6818923921e5c3cc8e850f4607a47cf81e501d2265405c8507013204fa9dfcfe70736271a1e6d3bf079a4f049e1c3a314854f061ce93bf879a454e593839b14f90f361e686d90b6e454c89b83a314721a140c89382a2a70e741e6c3cd0dbe291c0e6913721df454c439c3b303223e2a1e6c567226e0f345238b091c6a1c1c87743cd8b6e16040d3839b14fe295438383cd013625dc2838872a77b17543ae53bb87660f229dccb71169639d62b886570e0e39d2975c3b3032203c497553b787ae4e829dac5b707ae195c7a653b386be4d3a8c5c0ef1df10f361d987070ace16dc8c583cca743159c2db8524a157087413543cd83221c1c2e985670b6e42ac38d885b10ba3a143e38e5503de0ccc19780f105fe0f32937c197267d409e9d085aa9cf31c448134ce18b02026c1af821d218a49bc1958e7919c14ec638783c121d94ebe31283f29e9b15c47a653ad83320d740e253ab81f612aa9d4c19901360d7472d50c986ba43229d3c6ef0dd2181273ac3b31ce94e9632b90069fab138c7ea4ef983aa0ebc77c81ec9e9b14944088e551cde21747a653a39ce61c6a9d0c73125fa0e1c9cfc67708c94e762698e4ea7370d3c38d93998b26216c7428e28a72f0644976539585be49ea720c4e30cae119c1eb8e40a7271a8c8765391882a44c219cc3390ac14e3e2bb8edc9f730f247dc91c8a71b15f420284fb089144060c492ec9d8b0f4476244758e7a163c23a44738fa63c3c2394fd98db2144c2ba8fd90e360ff48804f078b6e195c8b58f071caa151442e8f5aa7171e14091538986b23a629a2c577235e4d129c3c2d31a35395e27d84050afa395c9774fd98aea1c6c42e88651caa1e7c2928fd903651df63be8774a163205c800871f2162108a9c2c3591a654e0e1da83c91f161f5c2c99290a14f01ec07883ff214e3bb29c0c64f04cd4dfe07487a903dd4df674381229c83351c7208d4ea0cf14a47c7859320cd404e80987f78fee1e729bdc45301d2391a8e6d1cd1dce4de61ea86d1251d3b9e2ba807b0cae06cc773871882d313fc350405d80ba07440e987630f2605a29bbc61b0cb94cf61ac821d05a24cf23fec4550ff91d863b0878ea6eb0c441c4441988321d82882d10500514dce1d993718f3644e63ec83c89d630ecc7584f978dda3cea758c70703123ac4185830122724722758c707031240b47588f96a6df1bb4349874aa6db1c1c2ba87d50fb206be3e388170f360cbc8168305035d4dae32b84e30d7d4da626880fb25e144164308235010604142068072a0b7026422746b98d72416c425854522093f6e38c8fdb0d714d9e22a88030b2a150c74b50f98bd243e29b2c3071b011bde2f786010ded4d8e2cf84c8a6c308f4205864709914cb62f4932ca6bf17c42fc865ca6bb17bc2fb865c9d67098c759826aa6b7159c8555357814a4d5a9acc2990d3d3ac617f8eb0a6af0184086535586aa0d3438582f6a6a7082491d50c180a643027e1cfc302494d460279314a69f08741954c5198a20c929a6c0a502194d2e0a782f6a693138c7ee53478be217fc34e50fba07a43ec94753458aee3b748279278a68710ec43a83f6a68302d413e533f88123aea99ec083046a) (ReplayFast.packedGroup 6 0x280c38783c1138626f44a890ed0db2195c27886a322731afc998884aa103405c5018f512732270c4dc86d91fb31c1c1d993a29c77429c9c284f716b921d638093928d7335548408d4e8363405c35085050d720e4c1d181b10312132c52b91cd12d506c60c486a109ee14142bb85c3202e06c497685750312174c4b4896d12e21c1c7b2865707fe1ea48c8858d1c5106c635080c509ee0d640d846b98d4213dc28284cb202e0e8c84289c1137a254407883ff0cae472c3d089b9069f1a8c9d841b18e1e0f0416f90ed069a40ac1c0405583be3ad47d483ef10ea0152060c0c1074626fc1a78a6f0db206c49748a4c83630d3c53786d9072629640c480c507820b7c35c8e3b1cda06c271dca59018a0b7c1e08f908d73298c32b83591a6a0d3471d8d3a869f06242bb85c1069e29341d98f6522710d3e35084cb0b8215dc1c98a5903121c3c1e090ed0d464f6c531850703634bb44b740c181820e8c0d883930d0a06242de834f261e29721a7c57503121a841a792ed12d50d3e26584ff0a0e296c52b84550cae1aa435c41b1818215d42de83a3254e4e6c34281b11fb21c1c88089730db20d3c8164fd98d0a06242de9382836303141d180c1254e4e6c971857d0d0a06242de85d30a0e0e849c1870703623f6451941b1876a0624062809905a205140d8937ea7072944987c6d927054b8e34285750b7a4efc1d983a1261e4f0c10e92e2a7871c1c80a8f5b0db2299a9dfd3c314a14e6e06283c105be1a149cd8380a77301ac086539b818a0d6469b93591a214e662a9932786b23c62987ca33058e28b2953c1890d42132c9538685264e4c3c9768968a6f346bc070530f8d42132c2e08577031213fc283930ea64f17042bb81890b7a3d943d487ff10e238a42c8859308de4de439e530f949e292c1ff90b101f6217a953c189018a4f9c88c50d587d221d48d78055a3b60152060c3a3018242161c989ba81830e8c34285bd018a42144dc870707660644060895121aa270c2b386d927350d3e9cc834e81830d8c06050d58d42132c2e085770ba639b427f89bd138215c432b90b107fe1ea48c8858d03d542161e082df07020ed46a093591a253f8626690d49abb0b7c88c8381041a3ad26acc56d16e1351636c87190b7215c442e88631caa39bc7c78fe102b201d40e04b2789ae1afa4c7ca7312ee1c5691689c6882f15542d541e581b61272062c1e50e2a263c58483b303220314594856d24c903160f28715131e2c240c88707018a2c7c2e990170b862c6c2b88d450d421794593857f0a2627b41b08657210a34cc20b91909a8b132c28284f7132a472c591498f931e1d72580c0db028d263e0f28715131e2c540628b1f202e4e9458d498f83ca1c540628b1f202e2c6c2e1870f0e620f0487686a30cae263c2f2854d0afe27b40c48b0127d22c8a580cb1b0cae135c6a78d3304ba345a4c7c4cb0a0a13dc4ca93e316451c563ae81e50e2a2c044c786d9277d263e06281e50e2a0ed458086f9131e35143ab8d5d0d522c5c1c98b0e962f170c27b92a720992c0635084cb018a079438a898f202e141427b83931616263458789e78cae03bc35483ff0f41263e1c98b0c8e2b1d741da873103ca1c5458089e7202e1b644c79307162e1c1c9e7498f8b86405c36885190d424a3c28284790b56072c4c785710cae1e924f3c1e5018a279a580c0c503ca1c544f38b010df23562975c4f70bc9356680b8d3b06c248b44c786571ab12c0606281e5076a1c544f390170d4214144c785710cae39cc38f498f96024e5c4c749e7874628fa4c8c5070d411c561da81e5018a0f044c886d90e2a279c69751558afe17924f3d0170db2279c58b86571dbb344c12e8d3e93cf1b44350928f090e1ce46a047158da22c7435085771dba4a3c0ac8051207a34fc38a8d2f07921f641ae879b1f96279a4c8c3c10e1e43b41da81e5018a351437c90f9264e1a8435784f709fe12dc9eb89908f970fb494747ad8e0e064419787cb1e621eb48aa5167a02a216c4328e851e62455671485870bb507960f2875c96e316cc2ed4b6d8b660e962b6916683cb03141ce83a516da405c2e191550afe48b42f284cb09ee2dc497586f9261e4e945b28b610dbe472c0f28b34a61f0e344d452eb873a0e940628b6d202e45542e1857f0bca2dc426592eaa2ab405c5b885710cae45549dc838d0e3228045b2886502ca4c3a9dcc6df071a2d928aad01716e21a842658505071a26a49f08a0096e30e345aa4b6d871a2d6a1d2c39d074a15fc9ee9017245a170c2f284cb09ee455437c8b7116da195c9e287d9102e4ee45bbc6df0e312dc61e0870f21da1a8c5b8865703ca1b7c4d78b7727c70ffc9efc0f10f412dc65b886df03c945568aa8b6d25d742c43ec93c496db26ac5b692eb1675455628c83c10e1e066487685610c8a1044038880f86ba0d523d0c6bf0ede12ba1d2c39d27ba4f7c37c83a506c234ec36f91551d622d2a1d2c39d0e624f7480b93df0df20f0438790ed0d461e8440786570b8617942a683a509ae4f8c36f915516ee06249f4c4590b564f9e0e593e5876a3e2a9f1cd3b1ab3356412e8d1e901f281c5b886df076a203a3d0ca030996141427b87a10cae1afc428884b0f3e205c38c830b1f9645523d0ca03140e26ac5b68b7103121b7c0b28f030b0a1e829efc5c3202e1a84265850509ee)) (q (ReplayFast.packedGroup 6 0x1d5c69e503b846a4b22806c56d106638ac2ed89c30b621bc479c89bea00f083c10683809fb30ed49324b018a062c027e7c5c920753e863788fa0940b296c2678a588b1f163c502818914d227960e693e48b1f163c7e689e5073626f27e6c1890d7246a42c393e48b1f3f342c789bd1f1f20cc35cd3c7105d163e02a81891f9e1ae47159151104620bc74287df0b1e4eec52546b980aa3f3c35c818914ce1bc42e48e451f1e1a5c3458fd90362292a7ecc2df22320f048e883809f1f17243788e450cf6298c97c85b109ce208c41288271d0a1f4c3cd8fcb02b214ec1ea87bd08de3e3c2c88e2914953f3e0c48fcf1c5645444118e851e16295a7e7c1891f9e0e3c7858391145a3a1453388230de2172439292f90e961a5c5314fcf8d72295a7e6c56d0aea28126a6c1891a993e3e16f83289ce3108c7388f5a9f0301d40ac81be940711745014f539f0615748c74f09a05200a2783c6250c463cca405c3ff01f64212024c04902f91ebe40587af03d135761e08d5c9dff0f0488c82df1f9a43b2770c21d05a20aca723c5750e0e4642720d1b5063e3ce26afc4f91abd38fe36885389c771c1c7774d5989da136c5a74d4590ca3cc46ac4cf38d520b32670c1891c7e07a2501c50307c6126a4f3c06d1dc116ce2d98f52879b0f34293498f89c63c1a466c567229923262b89348917b16f4851418f831206444fb40c594fa29ac1eb8a7280bf07749694055831e017c062805506be0ebc1b181e7078e34ba3c7d0d10935063e196805f0eba031417d80550afe0d6c925900725ca34440c78095048e09441698cf319c609fc9508ed32065015602f875d00aa401c9728ef90c9e06248c580fb12c2283432b8a0701324bba20cc09102e606fa02fc75d00be1e3c0e68055083215fc43983b507923e2c3ea87d90a923a1440b81ed01d203bc07d899d168e13fc2f28f5b0b32391c59d48b98c9e1c6220cc1cd00aa21cc20c89f68f1f017c3c780c5201e073402a853316ca159c1da87a50cae44dc5aa478f8f1e0ed445c80c4901b1414350478f80be073402a8a01083306249f2405f8eba203402a805f034e295438383b303224bb44c783c90faa1f647428803102e07bc9b48f5b01d229e453592ad0b32391a02fc055018a0bec2e983b5138e23344648a55031215d438392ed26e63f2c77683c91f161f543ec858d03a63a143e38815102e1e3c199805f083241c2406c0c5076a203445cc3c106b234ba43ed01714e521ee1af927a90bf13e43f0480d80aa29823b2d37d03d91c8636890908e3f15b45b8882f0fbe4eea35cc3b51f9d163e88c81cb076a4032294c45909f2127a1f5c60f0435080e0ac916480ab01543ae41b18766499207cc56d01830ecc02ec19124c901561d180550182069c06282fb01f20174294857f249606640d881590726080c52c90170b8648b452b85e512d6195c27884f71a8a296a101c39300ea3c2489b8a5681f30e4c07c80c10afe170c2f284f70996405c062805507460fac2c78a4914b625ac8e58a5681f301541d1820307260e8c02a8a5d018a03042bf85c102ee03e2101c6a10405163e1c9876514b914a61c98a4887d7403c101c39314b9015606282fb0182069c02a83a300ba15fc10190170b8648b42f284cb09ee14cc5278a4b13ce25a2101c0c505f603040d3805507460fac02ec6d90b72159c28985d30e0e0ecc0c890151f56456c42d83cb007a3a143e388151c5207bc101805c87d7030406285210db214cc1d087310afe293444e8a290d0a0fac0ac85290bca16742c7809b02da05cc400855d1d8a071c13893748b1f14847208a4a8a5316e47c7880d10061a14294858f0db2132c9da8a4b0a0e13ec4b48a4f01e212ac2a3906687d70314299889d149a227c2bf86b90996138c26884eb0bca292c52789690b32167495a840521ca1f8404b92d3076a1d5c3a98029089235041f592fe8d7314849da8ce1149506c61ad8efe80ab0314060857f00aa0e8c2998a510362405c2e1922d14ce17944b984cb09ee472c53a43d9a5da25ca0d8c0c5018214cc52883b3074229bc3428a33117a22e41af821d1a6e338c69783490eae34ec69c86d30dae3af40aec6a70d4a455a02ac0c5018215fc28c86a10b8205dc0ae928924f21cc424484790b560d7c0e1819700aa083c9a9415d818203140bb86a10b8215fc07cd2791e7618a49a192b081eb09c41c440c18182405c0d88a031f0242047ec80c5072638ec36c85b90312405c07a86b9214d03d67bb815d02c61b642dc8513072606242e984cb09ee44a432b8ee71e9a1c7c43d887d13460f6442e8865102e0ffc78787ef10be1c1438180f901ea1d9c390867d0e7944a60c49017214f4bb44cf4e3ba02e2d444d2912909e238ec59850858d521e82840cf810746405c0d88a031fb20e4c0c48505202e29742dc86d90d72295a7ecc3a3210a3e061d190170362280c06290811f023f6485386d90312174c89c8969272225b289cc1891dce4ba452550a794ce25cc8948a509fb3170c80b870f07824c9c87685530d46179426584f71fb21b6485386572271429e0c492ed12d93f665338973214e29d27c0c0c50312405c2828f510aa64c9c95385b90db21ae47ec8a4a8d73195c7c0871f10ca1e7c776841d0d714a9e52883b31ce64f0a8e6c6190435420684091cd13724e5c4a851cda02e) (q (ReplayFast.packedGroup 6 0x1ca85ad0d309ba42d2882c0f1220941e622c84f5217e127c3519078a20b42d4869c547095d2c060ea8b00a17f116427a90e4a17301ec09250a3a61a208a846c1ed059a1f043d54fd98b0e17627aac45501e242e2726c7ab1d0a201c41191ee960303bc89148c98dbe44cc77d8f4488330d7c20c48c58ab2065c7aa4183830638aa460c7071eb1217e2a890be908b1a5c06d8ee09023388407247e187521d623e4c09905a22c023d2c5cb0a06026479c83e30dce112c32c908d0cb50ee679d853b0af21ef20b2c5af02ca1b7c98142db88b2467a16cd35f101108c63128ea2845f1b4480a41f1829e074e02781808203184c10a405d80ba195c08081cd0ae20ed43d2410180ba01544228fd9012a15c43ad88c7118623144608657020229143f08a5303221c1c1d98f5b10b61f1c1dc8333065e297c16a82db05b2428c168822f04620bfc0f88a71131e074c53d41f181b6051c26584f9101629da0e9d0290af614647ad8863109a216c74286570e4a15c42e988c926d6198434182c303e2072c2c681d3070a46443b3875507fa00ac2b081970f911f86522835d076a0e348518a5f05a20f046e141018cae1d6c46188c70ae2174c7ae835f257610640b68a7b02b2144c0808a5303221c1c8c8898f07fa0ffc5388a7709f211643f090d30985040632b88c3118e15c495f854f22ce202c53b910510be04045388e4d0b6e45ac35193cd1021217e42f9104a2cf230c46384cb09ae29dc3f09104a1971c3c8654fd9a2ae017276ec05124ed3ac611a8072908b017402a88451fb21d6c758915713893ac68ab8a450cae3ac452983c1076a3b74697515b9c664b54157515789da1ae4911513989da15c42e48f269c771f747989222908b017402a8e3b05a23f6477f83b507921f6440b884522721c1c7ad48458ae2195c4224eff8e1e3bfa7ecc57122ae06247ec92e50eb6297a8abd3a5137538ee02a805d1c7643d473a91398eb6294a71dd0f51c7615c47ecc1891fb138ee71d89b8a1eb0d6468850d589da177a806c54f0985402e3838e3521ea3d6a7bec657201521ee29a904f1e7521163d2900d0791131e2e580db0d2e14a207bc3ff09ae1e82060d0891c721d2a02ec0550eb6017202fc16d00bd017602e80f70182131c89b887b108a2c6671a8aeb9d0a1f549e2487b839a0d7c7c1818527c921161cd8b068f93172428c872b1d6a00a42d592d7016204f2263c05d00aa03dc060913714a60ecc38381911186231c04b84c7148a4f143ea87d91d0a1f1c40b81ef06663df407480fb045a29ec53b85c920521eb427e84051c9204fc3f092cd25aa0392263d13714a60ecc46188c725660d7c20c816d1f0634bc2ae81970eae00a469c86a914ee13f408084c680bb3e3c07b80c1226e01742b683b507921f744278f31032244e202ec0f70182015489b8f5d00b91eb62c0817521a901762b683b500ba1eb49e287d90fba213c40b8f312122176c368915680bb0ed402e8a388183015442280f7018229a43e4915b16711f260c88707076638d41cd839f0f522c6457588170f923d74197931b05aa1c6c368887aa2b714cc1cd8b18a29b066438783c11e8e43b439585190b9215ec94185611d6a191420884b90b5503068a68f8f0ada0304525514d908a03dc1e0835d076a34ba7a3c20f04160d5a1b5c36b065d2c4e1af8266908b03dc7a38845162644dc1c881d510e6294a589ca5f1626297c786c1cd10e62cca589c581012e492c501c39b162521167a380f700aa280c7868845071a45328abc5b11e7229328a6c56d229a16bc2da85b1148628e451f91e322cd45362ed88231d0a40c41c88a38908b3d7442251399c562942422c1d5072221cc1d781d5108a2942786d13701ed280e02a80f714063c343d6839b14913c3602a80f714063c347ae90f38d7220cc7158a5c9e1b2bfc51d8a059c6a3c844194a038ada160404b819903820564879839b14063c3452e4a0391461604941870f0332025c28c85c92052487475d933f203a0ff401492d7140a280c52c4a0594b6119c2d885db1046200c5028455275543ce04b858124963e3c51d500d8fba161c8794f47a01a3d1c1c89129871a28f27a3d00d1e8e2c2a806c0f700aa4034894839114d144a61d781d51eba0e4453388458b5e21149e2500d96a63e3c52b4f478736295a3b0d2170d7d03de02a875b01ed163e368938e81ef163c7a3900d01ee27143b089eb873627aa3b0c055138a07343b050a786b2433a3b0c3b5278a21cc3ea89f51d0a429a07bd00d1e8e163c07b8575076a06247c583c9039a1f543ec8a451d0a1e6c75881ef1f9606cc52980fb02ca01d41e08a7714f634bc68984fd080a15e412e844e81ef403417d8f470aea062408c85d3076a3e2c1e481cb03a607343ea87d9223223044628e850f36294c0f78fcb03661c1c07b8760a01b3d1c80689ff07222712806cf47076a062480650d18dce431a851ca45073228d2806d2e51f16073452f4f479f9a428c80683b50ada3d1c9e287dd109e3cc40c8883313713d1e2b683c11a5e4f143ec884f1ed6344c40b9091136e093c7a3500d9f9a40342c750a785be0f047de870f0702072c2d390ed03d607b40c280e906ae41d481550a39f9a163c80690a307220e344db50a393c60e6c4dd508185a205123d6c56d0766459c18087aca01b015435c900ca0cf) (ReplayFast.packedGroup 6 0x41642b053ff8e1e0d5226cc3ff09b212ba71dce3b079142265f0873917c51c9e3939088a7fb05842934d799ebe0f0c398855f1af207ea843c37d210d4fee373872b1c3e0e129fcc041013a005c07053f78b8613dc24d539d8b7e030c9ce53f58b9216aa9f9c09103894fc68ff85dca5f71cdc3ae4e87a1fa3a1c97d53ef8eb6015287ec3b521f916ce0ea85b2a7db169c2ce850307ca036424d50cd8b961a5c86651e78912479a1a6c20f04160d3266ac60d19a93ede0ed873107860e1a6cecdb7056e3672670c1cd01e23382255c4551f6e12aa9b2c61b0d314c861af809b1cb13ffe7ff85daa623006c0108110a5d7117408852a1841e08341c552678a3a0bda919c5b726b547c60ca81f6a10b03cc842512b81620442889cc2d02362ff2835c3b507620eb454f4e939d2603327e0c70f0ac13b4e21a80670821382e2b0866f2541360e0cc8195078d23160c988c49aef13c432b8ddc997b15cc8b149ad83b207da4d2c03f22260f724ccccbd06164d924bfc3091aed0c061808d8092e700a475a93108fdf172c34b8e448d4b00c41198ed31c39199630982912465179e2f38d870c22360a2f3c6190c26382a2e9c195252516362e192ea876706040e243338766266419989af135a15b466085da876716344d283b31e2a0ed44bf458d875a0ece4158333135e47c44d64333935e26b42da897283a306242ba85d307661c1c9dd8873073a4e8c3ea87dd0b1a16442c981d10dae1b4c74287c70fde179c0f783330d4a19f415b86649d5341ac3024d79a5321d62666c57f03421c3c1e28f791ef64dfc77885a30bca158425a8fc0935f33343ad89ae999b0e8c4b94cc1905e32ee3ef8ffa8113065c0448e58989344ac3ac4c3f81aa0374014481b8796206a3f4d3210a763cec24a85792151118e23186790b5202da3c9c51b0a3a167c2d092668ec710e41f9469d84fe1a723afc28f10410d961b283691a010c36331826e82d705ac183830905fa33320b5c16b05fe0c2c6bc416b99760c0466040c7823a30b205fc39107462b8a05ecc4905260a2461f40bb8d8e1b2c194400b861a148c1008615079602f410d80bb00161d8c3f687931d52031c0b540bb817602fc3f4816a817b148c1e587b10f6a1edc3af87930fd605ac05e8ea8a74b00cc9d2807ca7d7479c8f28448a7d306847c285a903fd4f9e0c881ee9edf15cc7b753e38b023b14014808908914f8634292aa9eab200c74281cd1ea91ebe27f87aea7bb065c08181f68f5b025c2c085c707c646d428187ad089205bc76280d320e50a161428ec68fd31fa41f053db8632387a9ebc45f09914f3e00c801f02214f36006801903024ad29e1c2f11e5e054c0e053bf829a07829dac80325e14eae2d785b10b6a29ba9d2d259042d490e155874b1c8a1ca413e47a38b6a490c3d188250bb93fe62b68ff8a4eb073493a53a189a647fe8ff81229df71cc47ce84590aae127c25b90ec8e2f15b432b85d71df61c5a9cdc51f0a32060297ac57b02ea4bd2179c6c905e54e663ab8d1ca72703640a35027815e09f262ccfa9271d310662c8c408a830f0c0ed8731204d10a62a0854708514e460ed87311e7e41f41c35221a2b248840cf81fe90db15ec4364df98cea09ea6c0cdf905fa36022c7c1590b1d4e0e26084c5081a043262cc28f051a3162620cd7105263102325c64b211d41e633a82769fbf3924074907889a716c427485dc8953211c42888031e6217742ef85850a7a12a2256c45509a603cc2568fb79fbe3eda9b9c14d02f54a9604d92eea17313bc85c4e4d85d20cdc014821f04c91ebe08392a50b321674261855d03ed1eae26e8e4d10464dcc3d741e981e207340f487ab0f123eda9bfc19503f94df6016860908da335620f83dc997b33541848cbca6eb19b476c534982c20e0a882c5b50bb53f660f781ed0a823f62726c8031d0a4412403c7ab1c9a201c29e84ae8f5f17742ef85850f5d161e82488230b0d4d0600d802102194bc626892f0a0ef169c83b51618ac64582925c1dd2495431e38590c6a63715b498d533388fe4cca951c56525454ad62c092b48337075c0cd4ec18cee4d0275fc34506ea3afc760827c9f3315bc7cc4009840e0022849c575212510560c68414a263159c89851718ace45c286fc57121bd3c5e8038f16a64b116c33c5079824602e483c458781e213749a485df0b0e161429e81ed212e4c923d7c5410f5d4dce2c385dc8f5f03c43d784aca16b03c426e93490bba0ea441187591d0a200c35190b4a6a713bc911534989ba17748248822a6870f4c1e784a0a663147c28e82f4a61f42f4255530d8816130a983c45922ed41264018e8501e207bc0f6854720914c0e2b78b70a5ff0c5413552f78c4e087434e516786be459a237d3a125ee11ba97dc0ef024541a627e9068a06f0f5c81b52e5843a0c8a932c35904d5432e38792cb0e4a0f048658385070e0bac1aa867324c94b8e06086e90c0a1bbc06051358a3644d2969c18925c94a9e27985dea543191435752778a3a1bea932c647205638e430284590e9618a4250524b85d24b428f7c20f25f5478e27c91d188b213128e5c6970e9546a636f9014a323127424f85312159462e9838b4b0dbe2c223f4c7930fd145ae28f851d05f1105e22c84170991459e04d8e5aa2470fbc29a4f278ada195c86a84ed104e080c79350d38ab6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6c03b4457889e112c1f28ec4877b01ec32b84f11eb6218c4328e6f0f3e10a20c1d0b1100902fe374872680ef01dc56c8909146e060c5468e8b017d060e0c189df146e0cc60c489e48387169c24c407783862a3402e80768387060c198845715fa0cb41b089df0aea1c1c0c684ab077a2edc5d981c30f5e216c7ba8af688af060c4ef833115a2063434f4331946e01dc48689090662406c1c883c315c50cc622b8a3700ee05e42c58afd066217044068991268a2e740f18b848b17060c4ef8a370a9733047894457946e060c4ef818d15f6144c198915115f90cc651b80770f5e12ac57b83ff0ba2152a03bc18313be0ef457e856f0b9e26240c6890b120e1c1c8ef8aed0ede2bec198857915e616c471284e91e96208c4128ff91c460e940ac87d300f201dc368853907aa28dc061939d02b611c42c584570c6620523b7c18313be0ef457e818d22a228da2c7c7d91ff5152e0c189df0aea1c1c0c6854b102a1dc442d8f69239240b42c78afa877b060c4ef8989072b471c25541c3830645a44ef418383861e6457e8e2b105e1f7c0c18ffb15b1060e0e1879915fa38ac4128e5503062a3451b816715a20d6c0ca8f1913b1060e0e1879915fa1dbc4c48e2b10463a14543839515b228dc0e1879915fa14cc0c18ad0872b070c3cc8afd0ede26248518e2a83871dbc4c4879915fa26bc546839515e613a4269882303862bdc7aa8a3683871dbc4c489af151a1e6457e839515e6134c4118e8515f615ec0e18aed080a146494083bc872b2bec0e18aed236a28dc0bb8ad10f460e5457147a3935e2a3457d81c315da28dc0e6879915fa16d48da816f02ea05642e383e30ede2624486890915ca17743d1882301723a1457484f515ee1eac88a86a303224ec456c4ae58ede26243cc84f315f926be57d8a3715ca26ba574d07327c52b960ca81c3252e2bb20e1c76f13121e6457e93530f322bf451b81c31eda2b624ecc39115c5070e1ae89d9151a06542bd8ae50122021c0e18a8d032a2434484816f005250b47784ae586ba06542bd81c693b3276451b4a8796022b8a4ecc8231d0a276471a8ad893b3403c4d7c39b15a1202e36f870722e11e663b7898910162bcc3cc8a36930f0734743480b946e2a1c54685c30afe12ac2f284cb09ee195c4058af68edf261c51b43bd877a2b62266c3ff099a1aa49b5876f1d2d261e05f8fb100ba2a320d7c18d0ade177c41181af104d1a7e0af8a368b5b030c74344ab930e16b49f784ab1cda17144ec93ef1cda171454389ae89571d6c4c385ad095626241d189648957405c9f784ab01c6405c34f8ae513b3276451b8ae7872628aa572c0c318721a145468a879f6202fa255ca2f07462bca0f4c0f103d2151c25549d99f62284a4d7ce6d0b8a2a341d18a12930f28b43ad83a315d916b62d689d9135e2a1c0c48ae925da261a4d7c5ad135e2b9c3548af4935f16b44d78ae50b8613dc58b85e50eae1d6c2a98e31017e28b257ac5ad135e2b9457484a515ea2b6c16983ad27312bd62e181db1ebe1cc41e18559033e16ac97581fa95d316b4574875b15d92ba62d689af15ca203457489d9227e28b24d7c5ad0eb62bb43428af51ece2a1c3d78ae7135e0e4c56d931d8786468a7b3c05d15eb16b43ad8aed0d0a119c34f93868f33038c3cc45ad8b5a1d6c4da83a313bd26be26880e9255516b680b85ad1cda1d6c4d7875b07461a7c5178a370d0a4e1a4d7c0e315e628dc4c4879981860b4c61645ada02e16b42e285c1263a26bc5798afb0a2615a40b085e115ea0464a15805d151a1ebc7bd8af715b21744268818d0e0e42bc6578d330f2e1e6418d88151caa026467384010a4e4e946014af595e6038c4c484eb1fed26be98e90170b8a1a7c2e08af501c650fc3428f67227e26baa1fc5c1287d2bd698e85c1202e2bd4a1fd13f15dd2bd62f0931d202e171434f85c10d0a35442688af50f5e510257ad13f15e94c7680b85c50d3e28dc51786850bc24c744b2943f28870174509543fa02e171434f8a2f146e1a142f0931d12ca1ebca1f8a30a883015489f8a88a87f13446a8543d831207a20d6c573035950ee1da81bca873476c8be464b90aa192aa18c1cd01de50c28ccc51f233107260e4838aa86f116c25053db8d924f6aa1ac0f3059d50ce129832499ab00cc66a543181861d929a4c487221906f60e68569269106e60de81b90ac150be011802703c244d21c1c1cd07053f0e03d8fc31edd50b61e28a8ca8571714568839b146d50a607984aa9e933d248b1542783e602b49c181129daf013476b54238af63ccaa0cccf7056e32029ccd3991a2533761448cdc9d8700f47614cdda8463374a0c8cfaa067016c8195425802e037aa11c67b1a11497609c82d28293052492e4ee5814a3b92a0bc7ed0ef601fa615d41718560a2461c542199ba0a246754d09851e0a04684541f808e4432a0ec287051a337237ec5fb0df9341e1438d06a837093c69b5419849e33faa0bc293050e3422a0ac27f0d3d504e13f80e2813b104c04e541182921b141828768a81f346c1458cfaa02706242ba865709e201ec8098f6ea81b0734575caeb21f9502e03d84f10cae0f243ec90010f3610a62148f6ea6db06349b65409839a43f27b2c18d1ec90f7e30c83df2223444410b540780d604428a0c0792281501641b82f6a8073de42d48feca803) (ReplayFast.packedGroup 6 0x434257ec08b20750f8601f83e095f71afc90b913295ef08f4037885495eb13a49d0478189d616b2331c04121e10e5e39990c6819b198c05187e30fd61fb425188410f0209bc344839701992b9630c919b042d2b8e2e391228dfb17ac37e494f841a003c01180af08a1252e6a8846d1a8d252630992389287347468d86b11a310c0e1818d209283104c2084933901a170c80b9272924b14149544881843a0d7c13144a781f64f4a13dc2df24f609e2101c5fd0bde252a0afc15f00aa080a0afc75b0406079c2fe805d003a008c087815f0bee09ec07884a684f7080c0af888104f621e22c3c4dd0b0d09ee26d85b501f60ed493a420384f6080a2ecd279063e4a3a13dc5d904f6157c2fe85f707864f5213dcf5f0bb1080e101827b127a22943ad8942902b1c1c0c688148def3ccc19085348a730f3c00a802702f61bdc29c488d82c2418a101c5d90ada09ec0af83cf07a22234492888b1266252403a894f0bb6209c57186d1128224ec2bc844d0a72193c1014941911a09ec445815f12662b8c2b6894f0bb6209c3cd86d9128222948578ae512412b8e2b6827b129e176c413881707a24054716909112421c040d08ebb12763f94452494f8b6a22924a4c8a50ada0f3c2da88331ffe209c0ac8161102e1e6c49d8eed0af238fc8484933911624cc32b88a509aa488c4138817079e3f8c38c916512761b440ac853b0b92250e1d18940924b1764446827b114a20cc4138817032a15b4492871b0e321c0496d8581124f195c4994925911a09ec4528833104e205c0ca856d124a1c74380870725b624842bd83c512761b644a0872523b21d62492c7130c9e48347778932922b172442c488da77a1cc4546856d07a6146c94a85c9129e22c44a48833104a209c72a88170f36059c48a9121124a1c1c8578f590e3a22344938942929f1cc41e181db0bfa17dc4a786af1891253e0af856d262e208c40184cf01d2464c35188fd9e7e157c7af45d9912a057c47e88f909b615b42da85d9105e1f7c13d88e5002a009c011801d23b23fec9d892b691fb253c3ad88fc929f0e8c44a494ba51a252c4a74ad999ba346a51bc56f1ff63c6c8f5453f899e16c429f85450bb242f474b4587876a161a4a7c3cf07a614142e1849a894f1abc253494b81b61a6a1b9c5790b920f3c00a802706e614d2473cc7518ee0ae464344a78d52321a13dc27b02be005428d802707a2008c00e84a70722136c473916d12961424442494b802a009c0af84a70722008c00e84db11ce45b42b685df10463a14796889507262b9446748e78ada0eac41585de894f09ec473928b094d251e0ca8f8291cf239c1c88afa928b1c1c1d593a2924f193c90648e784f6239c1c8856d117e21e42bc92a7104e205c57a856d079e005428d802707a2008c00e85c90a6a3ccc36886f1202a05ec940916c91cf057c00a8027004600742d7839110f2136c2ee882f0fbe0e4c467872511ce45b4491c3ab0791239e387815f0b5e42d457188948a131604940437395d23cca13dcaf704f617241e783730af63d7479986d10a1215b447390150e32195c4a6892291cf219479888330b2b0e3444d450995ee09ec1b98f5d15b20e3448c437395b22bdc13d8373094f0e44463437386e60e4444243738b923c9c1b9427b95b209ec0af86a9240214249ae84a70cae476470a44a7a40214244a38945128644cc411880302be464c1b185fd004617dc00e827d0d5e0eb49b48d9d1c12239c1e2823c84f709ec00a8027004600741c892c284f709ec1b9c391115109ee2898ad915ee4c6c9ae815f07222bec2d784d50bb2208c414884d146e249c0af85cb06c617441e783d30bfa180401380230cae2bf4250849901b604e4096827b0e4a252c89a894f1b42325417c81cb094e36f41b9859495fb19ec94e49278b960f3c00a83d30046143c4934a3795ee172c1b18a3695f72b644634af795b21d7257ac393119d2bce0c68e4695db0f3c00a802724f24a3c574c6f102f52b661c9875b0722233a4bfc7d31c9d253e26b8f8c929b146c1e8857b2501252e2fe85f70d5e500a49bc3c527d1249e24d84990d2e037a48bc3c5120b06840fe44e18ac61382474c3651a4508461b48dc0817b084405e48b792fe3602447c6d12125057e474875b02bd21663958a8c82bf2534482888f0bfa17dc42c88e90e4a22dc0af818d15b2249a474c94f074622da42cc94d11d20154482888f031222dc0afc905111e0f3c8a8815f10b2252c48b81590b924142482c905129a22dc1d1875b129d241645b8905072224da572c72515c717f42fb8ad98d5e3fb2482c8b7120a0e8c4a74905916e20cc4118e850e56241454688e9039a38a4493839b0a66245a568c57b0a692a360ed9134920b22dc41988251caa208c74285c91296059c48b8a8d02b224147d888e8920b0734714839f124e241416f835b25c92a3645b8833104a39542e4894b02ce245c4118e8522c21b447d888e9039a38a41cf8927120a0b7c1ad927a950f17049444a378e4a50ba4efcd09284127663a28698935f16842b04989a3fe1762486c1cb2135242e2e48f329213026484049079a0e30da3d5c1771f251e8e41b82f48f3f1c1c7fc479984c6452c13547718b963e723b7d22707fe453a393c1f70b4e3cf234fc3ff210906ce0c681b28c6713aca1841b380f615cc9b881b28b17)) (q (ReplayFast.packedGroup 6 0x1e34426854b16621cac1cf8ad50fde1b4438d8f45166e211419984f31fbe0f245a183a914df03cc3bb49db87620cba0d8c5d5138627cc4fe85b522f2176c4138817202a0e7c36887ef13b506be5048a6f1572290c52881b114421c1c7778a67035e13cc26d8333167b3d5c53a41af8e0e0ec40d741b1831a15bc0d84ab994de152c1cd8b0494df270c4f4c39b13d128265378a09157129be59e8b57072229ba5bac82b254d2dce32b84ed1ff12cf65378b7516e63db478a8b3c98db194c32887672282062c7764b1d812e3b62504ca6f18da28246c58b3d03320e441cd8b57264e2c725bac75b16ea0e8c5374d8b963229ba636c05d22020cca623cc6d051e0a4c6234c6d98da0a346c5512b8d524aba888c57f032a070287fc06d0aaa16ac7a5912a87c344441f050efa1fe43ba8d4c9ed074626da8cdd19f08b245c27ffc56f1ffd46462ce8388a30b32e41858d74a2e3003400b80e49b431cac1c44c579b420a1c62b516399be0a0467d44c187a20f4c260815ea2c3288c07d8a769d5f0b94757511f8e5641e26dcc02124c51ff62e887fc998736e46614d63803e00440724d619ac60ae46b0470b8a324fd2301c6030e1600a417686ce837706ec9cd9286a1ab00640068180a10b02cc0fb453b8b9214ea83fd4391e6541de0aa81e09da300440aa8ed0a0ab18ac88f4d579aae352c20d8d50a07f17a483f43bb877607b2651cca5056a328a7f2c4f323fe389a65ac6b1186d32ce6598cb50d6232c27ddc5c322a93e5e35191d29a171a8ca014cf999f20b0c4734cf99a1633e415b8c869f03007c9074f2199c60c1c6554cfd8b96472a474c8e906ca0d9c67e41ed81de07540f68f21247d3b662c090229c8f169c2ce80d909f2041c24d8047027d34267c08d0896ff0ec47dd4b6b8cae13c435f4b6994ee0e445af47e78c22033c3f3868895e3017455f427784f2449c13b81df0b552bbea078c2c90034a640ff477f8b923e5a3bec35f27e51dde380854520a911ae36f883488d3458c3cd858e85070f0c72340cf8c2200e41ee4035815e0442016c251090e00d2015c56122c211a42b08133025604bc015802d00a23f94227907704ba071a016c519026604bc01680358f2a094c227402d8b2e04ac099859f093e48d45d78467023200b4124803501462efc5d5828321aa032e3078e1c805b04bc5bc80350b2e04ac099859f093e48d45d780a308ce04643bb80cb1fca104c5d6805b026604645de80cf0059032e01a9235175e028c2338013206e2eb402d8bbd019e2efc210802d81961df4016402b88d21584099812b025e2004009802b177a11ac5e09235210a2ebc12490370eef2eb415c8bc28523139c4e2402b8ac211a428c90c10056033e5d5828305222ebc91a8bc0805704ac099812f1002014401581190eee1dfc06781e3173d1dde577812b026604bc400802b0a3204643d9877716f22bc41f985eb05a23b62578c5192182113c1248bad15e22eaa400c51910023f92577c119025e04cc0958aee95e3016c03e8e1d0826181c1f94aef975e146486083d50b2e17945b482b115e22bbc51793ab0ac6176c41281e3207d2da6051851904624ebc84280130056104c124903701961dfc3bb8bad05722dfc02d807c88d304cc2b0846917792ace2f4925688d315848b0812b0266167c2cb849b025e11242f2859f16f22eec20e846916d62da4260810715660ed43ab8bb8a2c304ac5c3514b8b96127a89fc12b235544d62e38f9ca2471714956511b8b8e408288bc5cb0935252e4a58c34a22b46f40bf510d93324d2c1805099801a426286ad1850195434611b8354a107003c8414d459a8a4052863c0f314f13e7e1ae8ef69c97392c39290c7148e1cc47cf50c78e6243fc725c39d1c9542f6392875ca16b0eb451550a394ba0ebc5104e4b8e621c94725509b805e5042849c51f24cd2fbe195874524e12f9e28e85190de91d8e30f876297532ea45f7852317cd2fb639c8bec9743083428e851b0cda189c3024035806e00d45d050858a3215542a68231275e011c22750818c2e086a83bc5190a3e05f21d9c5190a3e15642a683b2a0c714642aa854d089a113c24490c083a7146428f81d2a0a3011c11850378c7640da81dc82b1c5540de28e851b0c36446a808c6670d5d3f962cf85190b2e1e3c1fa4fab8a3e01227c9c54d0b553e0e13f82d2845308a41924f758982509c7a54f67814a4ee27acc01d004604327aac58101363c427a5c555097616aa45bc019003e0432180c301116d3c6e018821324b201fa78cc76d0d113b5631b86a49d873b541374ead882644321bdc70f078d0de61bd8378805b00b4090807c9c9f053c0be4e4783b6445a71fc6d9276d00ee052812d096e501a005c03b001538a61e193909a13138c6844bb78b722eda572c03f15c922362b1888c9c4b15d48b143df807e0f7a70ac56927f90a16309828489c316c427043e18c320f82182c29d1d59052618281489c1304b48f34b1782524d5a3afc3070ebd185630a8ec28e671ccc58b4afd83462bf26e0c73700a936f62cf90769b3b02d49cf4d81a022057a237c5b708dd348e2e592e28183172c060423b869a08ea68cc5c9232134262b390369a0f0f049e8498f8ace263a64ac5d126cd31d626892aa989303cc9794bb78ace3eaa5d9c1df25f92e762b391a8970b15ac86a4b178e16) (ReplayFast.packedGroup 6 0x3ec47e9412380f216b44e88333130e048c0618af501d223b47d389e491db20cc1cd80c307222bd40748829109a2ab44768b11127624e449b8acd0d4616049b58b50930f16b44c349d18b5a01e450289d093cb14cc54c49d187220e6c49c893b155a23c45884987957e3c547e94929878a07f2478d2bf0a9e43241ae809503323c7420c816d20361e44014834511df040c03945ad80f2073402e833311de048c27385ac91df0e441cd8b630a662c92475c725078a3fb405f8b6482b7204c38c40799d1a01e2075c2d513b501e603c80eb1eda283a075c07915f203ac19991c709d62c640ad8f6d0666119c5b78abf03b623f47af83c303f606a62a9855d232e4fac7fb415b9eda3f4a075c07915f228dc4f28af900f203ac3958707031a2bc40ed8ffb07621f541e187c71ec503ae51b8fd280f32be44f288f100f227cc50784e701d60ccc0618f15130e2742075c9e900ba274203cc8f115f245e44f289fd1e2620bc3c689290666213c71b83a901d2468c03c8331154501e6789833310463a1459b8f131052213427393b10d461af433f867b0d7e213c1d485bf105e1e348fe80791c6e209c3cd82df1f7a3e440e58e4510761b440ad81a9074a1c0c9f280eb11d623bc636492993fa3c4c1cf8829109a2be427389e511e21cac2df8a8903b62b7c56a839b07864884582821d05a224a4132864f1ff21afc38086a31e7d2b7e8908fa701d2041c1a78f131046200c8ca839b16412a261cf805d15122a8c1688d1106b22a624fec8f121462d22478c8f1072227f2478cb3115f223c456f81a10666030c1c88b631fca44247b54adf966223c457c89e50e4a3fb43518fd31e26139c414884d073e0e4456f82d126d62d4404c839b0d7e2c443278359215523c64788b6325a62afa478c39111e12be68bc89e51412048c7f490b916921c1c1d893a3073e1b443f78af8a1733fa40918a0f21473c541988abe9fd3048c7e9c39116c53a363ad89e49c4f1c940838b658d5a1aac0ff8e33274e3f4a508ce271ebd27964f283a31421279674683a3169627941c88b651fbf1c1c0c68ffb07622ae63ea87c7157127960c689e515812cc61c88b309eab1744383865709ae3d6c1ff885b15e6200c8e74eeda0ce354a76ccf1515813a365a18f15074628441988ac09c4f154c7a84b4387222d0a6c5c0e90d4603de32b80f6849b0d641aa8c03049a091c6ee4b75878a068438785011ef2500c0fe85a31d3e178c2b0445f88be19e259ed1e1055522fe0cb81c6917715b48f5477781862bd21ecc5a50b4e0e12162c2e1235907b616286bc835f195c34f4123941206bc3bb812314a207b4383856d0e363fec38e87dd07b23cc453a84db0bbd213e2b68b7483db270c746812314a20eac415856f1c4e2e142ef8b3d0665048e09181ed1176213c51048bb9b1607b61b1833309e622ec51090a303d922ee279812303321c3c45d88bf078a48fc41187bf06ba0d541168237075a0e4c1c68a7d14861c946918fed0d561a8ca1a8a748247270c0918e8da5a62882091c1231b170eb41e487dd1e6248fc5c28b3d89b62cf4533412393861c3c19984f31c4e208c41788291d0a1e344268f2d14420f140d094031ef23dec0fe86a30b46169c07486bd024642e433d80b914ce127c250842d086e15825aec2c50d7d0ab634b87251fda0f140ca870f1e8e172c06d8f1d26863de40fe8e432036169c8a584a127da04cc1564b578da21c5a495c59b0b4a126a156c79505591dde1c881af941206bc3bb892a87b3193c32b83d914cd24ae52e88bf0baa2d5c0cc856d12560ccc27992a7105e1f7c3c693c51442076c7d380e9024602e43ae85cb06ba432a495c92b109f0ed42b693c50fb21f7442788171e6215245c2923f0e3a299c26d864f012e3b6453a4b5794a203e47d88a2092573c5451048ed86b60e6c58847778eee06bc2ea8a0911da2ab44958f6d16620f141cf8adf0eba16d42ee839b16223eb4414884d0b961c9434b8f850e961a8c18c86bf2752195c5a84acd878a1c3c74c819503fe39742d1809102e64314940492b89e613b426d833316a23d5c5ae48ed839a0e8c5b2839f07362b7c588883311da208a37fc0fb0dfd1dde0d78777125628162998f15153124ae7b68fb115451dde0d78a090eee4ef4299883310463a140e690fd094e0e6c1998b21098e0e7c56647778eee28141d18b4a8eef1ddc0e68a0510660e7c4118ad511db3a1442290fd06651dde1cd80f916090f6627a8f54835f06bc3bb8a5d1e2a270c510818900ba0f623bbc1af141224ac476839b16221ddc5a1c3a316c91dde05f85cb1066209c40b8823100624ec49c8f6b07521c947c2839f15be1a5c3a586d10dde38b48878b5d108a136c3bb80f3066523c641988231d0a353455648eda77a06bc78a892b035e28245a18f1310463a1405f8d4d11da23c41cf8a8927620f043f78f250dde443c81583591d192d0e4958f1310463a1459bcd4d15330e6c54c492b835e27f44958a111e2a37044e8492b925627a689089e8925727440e685d522f2441402e882306663a1487e41af835e4ef2494c9291256023e047901a8a97034c7f441b189120aca0d7ca09035e06c42b7854b14ba29440c687071ff60ec43ea884f0f8e288455cc32f05aa0a0a38dccbb10cd152e0d8856f0b963c4c4118827105e20a440188170fbe))) (q (q (ReplayFast.packedGroup 6 0xe8c01a80f5024e20344c8816900ba2adc55e84cd1575049e06185c1240226744c1886d02ee38d436887a9102e40542b892b3135503d61d1803501ea01745538fe113a903d6061899d130616fc4b040359f62170428c8d790d4215dc2c685050f9600d2061c0c3024e403c07a8a98824f03d41d1812707222ac458c8b34824f030c07a87ab153103d606181190d4217042bb851901ea049c0cc91df1a0e1c3c94083c125ea3d1c2858bb31d89049e0618fb1074611c41cd89d116322c2207ac0c31f620e8c35084cb0aee146480b858d073603d429992812762274458d8b2307fa1a8c32b93de81eb0e6c0618fb1074611c458489d11cea2c6a061c0f50746046435084cb0b8215dc28c838b069e1364387839116b6030c0938b55255a2d840f488051561049e03d90b10f0e049a402c1a1078a3cac2d6c1fd1de2044226cc34f01ea0e8c2e085770722479a1c5c0f5074615dc80b834f071616b41c88ab120262d521c5c3a307222d548e38b34869f27a407ac0f507160d3c26c9327030a4bb226cc3a30d42132c2e084d90b7e2d040f49013168e4ab459d44d9963227da1a7c0f502320e2c8da83a30b8215dc28c8abb13aa030c7f08aa707822ecc9bc8359185d03d608c838b236a0e8c2bb90170b1a05e40af8d5f069e15d47f080f509b235740d1932689b304649848ce1168d03d639888fb154e0b7c07a9326869f0e8c1c585770b1a405c08c91b50d42132c2e08a07141a275458f80f12016201426c834f13ed2c7e8588a0687170e8c2e08519238235e41cd89d111da0e2c58f92ad287a2c8a8e0c5770746046480b858d006a0e2a889d11318f10e2e1cd89d111da404c58d40358e62076c78a8f5f078607ec8e0819f006a0e2a3d5c19506be1eaa8dac5c10a321f2c6bc47899d8a113a3c0ce2126f116fe2e085771eca1ea471a447182ee11c40e68b190b7e46d43c08b408b7f05dc93c83d50b8221b43688b3b0cae13c486f87a921f911c60bb927907aa170443686d1154e1c1c9078ab7236a2aec2df84eb01860ec47fd93a30fae1f6c29e87d30f1250a42388e3726f62af2907c7070da215c4906c3b1274548061cd8994a3ff0ed44bd51e79e9e2cd28f1d10f1e7d1f2e1e181db0e62170428c87cb1f3a44428f0c1db0e623e9c94c93b09fc317042bb8f4f9eca163a0c1c4d10b8215dc0c18fe09e3306447a78e34951b3c643dc47cb8b8214640ed87310b56116c22e83c325422a342bb817920b200a47d2806d1cd6480c379c6f30f9535e60ed8d7895c70b94822417982f22b8a8efc16f2495476630286ed07da508a8e7c4b50ac1442628c857b25024a0c387819916960f143228f47239e1d742e48f9f22121abc25f840d1c7a397474881751e75473e3878199078a3d1c28c857b25024a0c0bb835b038a026c74f8acca39714642bd92810e1e066480e840d229946a6378934ea32b38cc7d04fd18e620f0c0ed85190b921bc472285ab05063edc8938299053e370c62983111989072639a81c90c093a361168fd08b8f171c9928e8d2871450675a866e964f1aa45935111a79e38f2884cee90cdd441603684bf00693c1e1d890669d531cd47544e9d8a323c1c74e50cb80a6112a864cb5f1fc22d4a85cc4d116bd42be26893e0a1573a6c34d50a38aa607da544ca890bc909ee1ac827aa10b065478e87af02be4212847c35f012a42ea846c359272942167bf802902e644427b1cf63064908a637782289fef165c2cf84a080ef0e7c1d180769fe70e6c1cf8ace94070e445014fe982e63ef27e9c1970102071a7e3d05f15553ef6113832a9f0f087493d8f639f8e0c8a789c4f720993c069b890ae83cb14140f24ed98416082413140f58346218475a80f487e3172c71c83f1093123c60cc835b0e1e4b2c1e281fd020e057c4784e8d8d2a49226afc39f0746162a689c6e9253d1df60b9877c8dff135c37f4b378d462cda64cc1a1264d31b61da8d12858b3d1c1ac8351058a09aa5b7c5bb1ed23c0470a4b6789da38ea5b2c25d04922d4638783c524fd2d2e38783c516852cde59b8f3e968742f43ac4b378786157c7d24b298786076c1c54b258ab23882590c19f25912c4664c8d9b056e36a2582ce43248a421257cc47d091a16aa57ac0190326423a578c39107362a42500c5f514012bae0f1926d037d2ac61c883a315612b7e1c8839b13192b561d689969583443c08947c1859a1f043ed4aad9d1e0a1205bc7310ab215740cb80291d6a09c422e80d50b560e2415880b705ce1a3c34a848b02263fcc30242cf81e6137c16781250d7e08b403a938095470e441d18b6695330e6c8774a898b3a07da4f1c3910736278a4d4c391074626a24acc9591c6a254a507c39113dd28161da80ef211928062fd86ae93fb041c8f140fd81fa0b2a2b4c1071abd11a62b4816108d127ce1c889ce93d30e441d18a0093cb1aa494d49d187360e8c54e498787360e8c594493989ce1afa49bc4e70d7923b61cd91a8824715fc1e28f871ef2500c9bf8e6d0b463a7c940407980f223b40918937127124ee2e285e492731d6c49c8fb1168524e61d18ac0926f2c641d1875b169523b609188ed0eb60e8c76c8b4291db01740e68aeb066516b62e18b750bc9048e03c81230b5a23b4419882f0fbe3fec7d893c5154523b6419882f0fbe3fec59845ad82462d2458c8abf00f2) (ReplayFast.packedGroup 6 0x13cc48e892122ce4ecc59588050da21bbc3748717221e222e3808b42910f0e4472588751fda1a8c38783c5106620a44268195073613cc35f865706ba2c2c77b85812752424c9a5901d106d21d67b6839b15fd12f698e80e90786076c419882f0f1a16d42b684f31c6e0e6c4c48b03158a02e42e586970fde3bec25e82828f9703d401a88751e2a0d443e588f114051f2e39283c501ea06543878f471fda00d43e5835b017e2d44323839115c224f44d38e331d3208740848e6716d20aac15881af227e2d4c2c08acc82131c947f6835b16a2191c1e28fad05c206543878f4711d61aac08493a71fd200a243ac1eb006a21d407a81eb006a1f2c1c88707032a3fec3ec88171eb64c845a9487587222cca3fbc4f121611f2e01a8a02897b444491541eb9f6203d63e581eb00ba03d41cf89c883d70e7c25e883310463a143e580f503d625523e5c39f0f9603d41c889d68f9703d498e8f5f0abe38a225ec03501ea0e7c4ee41eb81ea50244e440f581ea07ac25e87cb00ba27ca3e5c83310463a141c889cf2812256a219c4330cb91e1610f82a8897b00d425e8b4b0d460f1438781a11e8e07ac4198829109a0d4407a87cb0722278c44580bf1c4e27ec26d86bf0c9e0b4410e87848f9700d425e8b4b078a06840f585b50ada0d4407a81fd160a03a41c889e312b61ddc279898913f202e434b821d056112f607a81eb106620bc3ef8ffb141d07ae07a8035072227fa07ac351006a12f402e81cd01ea0f049d886a30f963c9413687f71066208c74283b503d6441a3fbca0512bd1f2e25e805d0fee20cc4118e85039a0e6c87e895681eb12f40e680f500ba21d441988231d0a1f2a43ac035163227d225ec03501ea1cc44e98833105e1f7c25e93b10d460e6c4e5887512a60b4487a487585be00d44e98833104a39542da856d09e6474c33d83591f423e1c03c44bd9ff6273207acf1501ea23b44198827105e20a440b87df109a12f47fd82d1110e15b414182e503b61cc41e192211f6e09c49348845043a46b44f8826509ce193c38e88750d7d12f67db827105064c7447e8f5f0ab2067c08884b7097a4a544ae8d17052e34cc61a831103c632ba476c28305aa00d44fa87071ff60ec43ea87c7065e21b60c28f5e81eb1fdc419882f0fbe0e6c07a83c88fef00d44f547cba1fa25623d3c3d50a751e160d08f1d05890d4601a875c859f16ec2b381cd21fa3a1c3d381e3214900d63ad8034859b159c0c7881513dd063e2dd88fa81ef1c1c9d140f58762278201ac0f500ba00d207ac18f006a2ac407b818f07460e6c07a8e6d1ffa16749ee8391127e2c540b6908481eb1ebc07b922d031e0e8c07a40f78f0a063c07b83b5037a27a207bc2cd006a063c1d18ab10f5e06841e294031ef607f43518e6d01d20e445b080f716a90b360c783a3059a0e4459a42cd8f0a11a40c789e8806b063c01a89a8831f0b3402e80350746063c16687850b76159c1cd89950a660ed44ce87071c6a3c643d382d51caa0d7c1cf8f870b150b361cd83a3031e0b3478a853315390b360c783a3006a1e142b3839b1f62260c54e8aa71ff61c1c3ec88170e3a3d6c3278ab7012a0d7c7a9418f859a07341d187850736063ca1d89ed076a3e2c0f5c185264d063e0e683a30f0a0ed40c781eb0f523a143cd87d5059e3fec4fb42cf8ace05847e542cd87461e142dd839b059a3c544ea8a9d02c21f2c368908d1abd0b361d180350f0a0b341678351154e1ebc1e18a11168e3d7c8d18b41030a03a47b48fbf25e10d462348784859f27544fb87af078628447fd8a0d2346282c3ea80e927690b364b084691339093672a8f8683571aa41674035a81a1e141d181ab156200d4091819507222a6459a870707620f243ec88171eb64c845aa40358b7600d416681a10e1e0f141c88d5f153227a40b087cb0da21fdc1ac821d06a20cac170817d00a2010c9c68b55131e195c278807b16b62dd412647f796c21aa40d784ad16aa405c5ad42cd872227a42348b3483570e6c0d58a9d0232159c1668533154e1c1c1d883c90fb2205c38e864f1eb62adc1af92a502262af40798c7a859b06ac1cd8a9d0b7627540b087cb1abe1b44234908d154d06ae78a81db0e620f0c9508fb10232159c01a8d5f1f6e0a0c139827110da0b348c589f712620b9c172816111da2d1c9708b3b2612195c27883bd0fee06aa476c9310d5212b45a081af167615f447641af89be06ba476c65b0a02447422b42cd85aa357c138826d0ace1c1c47682e5059a22460c68b7e859b1c1c44883b11ff62dfc3ea87d9030a1efc40b8fa50e3a3d6c074864f140e0b348a186a9141923b623488ec90db16ec43689f711f705843e5486d8ace2056383920c900b2cac0d78b2e8f973c0c2a4935a8f0b00d403c4663a2ba0e1a01ac75b0069130626091b88247048c66645bf8f0a43ba26cc133232d11c63988b28819700c406540cf88da033a094c1290cc50e2e30e8be6869f16ec70a41e982663e220e8d1dd1c99060e1c981d082d31bc49fd41278a0a24ca061c575102900d606183a30d4213fc4c8880d006a03d61c88b6116b613345aa40c3806a030c4d44035806a03d40cc86a10aee146468393b12502191476992bc81eb00d478a86a101ea20344c884ff00ba4ec435183a315762adc0c18abc81eb00d478a80c30746260c1988960806b)) (q (ReplayFast.packedGroup 6 0x15d441d8777039e07b433f876681db401c39286f11f421fbc33d86930d1a03b446e8aa11ee604262738f97168503b648a8108811f0d4403b805f006a023c497892d166603d455283c31f6e0a0c13882e5021201e40b0818f0da21fbc59f898f167203b42cc81911e7a2d1443684d10d5200d402f8161131e2ce407a8aa5125a24bc7b48b6f0f2e1e741ea8803109a4bc435f80e90c9e3e948d691a0832300d459f83c313364c7471888fd09d606a2076c7ef1f6e09cc1418d131c8a1a4c14c8f7301da2f5c1888ba28213344c39285190de217247d091950fde1a4c38680ec81eb0cc402f408f80be00d41d8808f1ff63c043ec8079102e17248b48f4f0af22d4a047c05f011e11a403c40eda3c61502047c5c90762017c01a8fd116320f243ec8f4f102e15e48b48ab480ef0d44392839b00be069c1b0827f00ee20cc4118e851a9a3db457f890f12222a3c1e181db1f6e48841398f6b01da0b440478d9304d20b0415f8dcd191a18ec8fa40ed897a262a03bc39b00be00d45018b070e0e06341d88b1907922ae454d405f80be3e3c03b40b785be3e1a02fc3910212017c03b8833105e1f7c7fd8a9f11c223940c880f5073e2a145588f5d0e4a01e411480770ada03d40c8835b043a16d441988251caa3d8c0848ab1105e1e344be913709e62aa405b93b319fa05647e340b78da23b7c575883480bf017c0c8853301e9017e16783b10212017c1cf8a8280bf064410e83b106a203d41af8077106620a4426810900be025442282d1154209ac75984e70c9e2d74646405f80ee16d40c88833104a39542b680f507620d447ae807906be3e1c10e827f0212236c46e82fb105e1e3401a91ff19c613cc69980ed08320874398835f00be02dc17582ac81db2a843bb91fd01da3c6c1a6c4130a210bae3f782eb27b63ad404381be85d71cac2e587ef1f3a4f6c96742cf9ed601da0c8c0771f1e06420e6c391073e2b1a0c8c19102122bc20c8c2cf076a18cc2dd819101ea0d741e08ef705d64ec4351834d06a20e6c16781cd00ee20cc414884d10461efc74284a7073e142456588ff0d563df4317865b159114261ae819907821c3c1aa8237045a3bdc17582e91d324ec4351834d17b20b24136915b07a214247be89128c6716ec0c880f506ba06641e0870f06aa4ec4351839b059e073403b8833105221344118e8505a209241cf862f894e3df45658b1d159116ee0c883c1059e31b40c880f506ba06641e0870f06aa08dc77b82eb05d20d341a8807705a6091c11f8249037e071c0ac857b00f247cc0c08835002a01443688e330c5e457415843a386ba3e52167c39b021206449d886a301ea01dc4198829109a3df489b8a92849b1fbc54a419180ee20cc35c839b00ee20cc41787df02123fec5474077849a0e4416780f5006a01dc0cc870f06ba16ec96581910a66269c570893d04530b4438b419183320d7438792cb0b760e7c1cd80351406264c48c8acf07824ec41da82d11dee3a641aa82e905d64b543238c531c663314159804f0c66060203bc24d072200d47868035059e09340e683a301ea0ed403b81911a260e7c1148b1915ad08a604a835f05a208744408ed904d61e64320801d1c660aac139860504523afc69743a390e6266a0c8c39b006a2c645834077874600d44c3807713622d341af82d1043a025438381911c6a3a3413145bb806a2a8c2998986849b0e7c1cd839107460b3c08480f5006a23d447c898115862abc54d8a8b1eba14cc6898abf154a159c2dd870706be0254168821d0f32220413582390c9e0ec4719871d1b860aac42e837504991c5e04a92dd046e0d7410e826b017e4cf471982b3250a4b542f5816d27521972319c57b0a324a042e4835d0e1e0f049d891cb1d3219148a086ae85c7138c85842cf806a1c5c171880507222a8c570803501ea3d745b18725039a0ed487e8e850faa21d43198b5919fa44dc36882cf16a521d67fd8b32900b1c5c01a81090f970e44557471781ea0b8c29980f505c6042401a811906a20e7c20c835f1eba017c38b83b5272e2b5c497892d169208743198b3f016e1fbc99086d116720b3e27882ce8e2f2a9447988f7157e2a2c38383b10ace08749d18d2f19c61b5436e87571d7a057469c42e38736042401a940d153501fe018807f24b2032a156c50f0a1a459c9ed8cfc83d70ec456a4167a43a3c22084c39f0f9607ac07a839105c61c5c3878195078a3d1c4198829109a209472a8823100600d41a89109169601e43518167055a23c41ad80bf130a21fc5a886471d3208747198109134640ac26d82ab05621afc89f8657159a16044cf42ad878a06544c68ac7055a07f458680e9020e4bc4587471785c620cc41787df0e2e21d47ae835f00f2201404a92bb128e056441a86d1110e3fec5694887843a0b44628826b0bda475a402cffb132d1c5e54c89a92032423a171c391110e1c5c1e28fad06b604644198829109a16d401a835116961a8c17182d309e61afc327865715b64ea404d92fe85c71a8c402835b0e1e0f1474c819506aa191c7d682e31e8e04642b6821d021238cc73382b1017246ac56685811ab226240798f8d169d20161e8851b0a1213cc49386be8e2f221c41988251caa16d42b68195006a3db456983511eba1c94598835f043a3d8c7b583a90e2e05649ed8cfd165a1ddc486883a8e2f) (q (ReplayFast.packedGroup 6 0x25aa41dc00712c520ce0038a1a9037001c4b648198ae23e8a402c54b09391f962bf90ba8a4b206c29247cb8bd646c23e4c5a313cd1e665ff8c2f023631ea3c2d07d23451e0e28293928f034ec47d386a320c11dde07489168eeb137c824477390961b02214c65700f613c4214476783324af238bc12118451b7600386d58b1637045094683857a359a1a0c0310842496c06540e3891e038a166c341059919fe0b88ea68cc7001c4614641a00a1b3c71946318cda18c44184633802e4522258c4b11b3918c639582768c5f0034a12427984fe09e2304c55f21a504561f181148b7702a414d91468b6b18ec156406380c621aa06fc27f01bd070e2ce81c28ae7166c42b45118b36427a285c59d21b1142628793070a2112f622c9236858b028c16244ad88da0b12234c7bd22361e52212d05903fd0dfe1bf86cd05f10e7e43083528737012c02984a08723143c24c438389620de481343518826142a1a7c41307ed0d0e08c810c866319cc175c29722750b3e01880c90195038e09c82a501c50b361a18560858b00e474983dc8583189485442ad896e399a126c6310c261a92114c3ad07622922102c675204d07b607780fb12e107ae3368ec101ce09f20e7cee90b5507367608eaa837b30946198523187901de03d857320021e6c03b41ad84fe39143a58df915b106460bd93732669063e0a791f283173424951418781621c2a084c5190f0103f62bb858c81830ef42a48ee6811f1cd43314077884a06b202fc111033500d60a591bc800f017c198808f00ee001c01a8391073e3bfc5424035811e001c01a8833105e1f7c1cf8ffb150500d60478007006a0e7c545408f80ee03f41cf8109106620bc3ef8007006a0e4448089031ff62b4c1e281a106a21c940478b4b06b21a8c0b080c115ba139c8e9867b1ef61d2a0b0c71121a1042639881db000e017c1a88fb7224e1c2c03c886d22a103f603b8007006a2b841cf8c99000e017c01a8fdf15ad01de03b80fd000e0e6c1cf8a8081fb0e6c00381cd1e2a0e6c41988230f8e001c02f839f05062b1407ac2d501db1c1c0c689da80ef001c01a8ff2800f03f441988231d0a017c6a680fd106620a442688251caa03b41a8808f0b6a001c03b805f0e4a1c3c67e80f51ed604241d483910cf61d6447188df15563e843518f7d0d0624e403c865122a205840c786d5069e20640c3818b1ffe00cc3ba819100f904261a880ed01fa023c3928cfd00ee1c3c4198829109a001c7b583a907221d6455586a3126d03f607e83b501fa017c076835100ee15d41c181bd02b201e41ac91a881fb001c01a87cb01eb03b41a8805f00ee03d403c818f0da2423207ac6f1211903b602f81a7000e03b41cd80f500ba0e4454880fd00f205fc0b082d1194d03f6003805d06a201dc4198829109a4ec43518f7d1526234c46b85c90e660f9c8878a9709b6474c33d87c91c8a2a54368853f240d03d6076883310463a1402f8d4d073603b44198829109a209472a8823100616d4003835100ee017c4bc88d111aa0e4454893b10d463df42798a9323a61afc33d86090ca203d403c915102c2063c36a834f030e062c7ff86d10066064412640f589e60f049d888d311ae1c942e4873307ce391488786d1152e29bc1d240ed806a017c003839b1536440402e8992800f01dc01a8b4b0d460d4407680f5011e1c9467e83c50e1e20cc414884d104a395441188030f7e209c2da81e7065a017c1c8810902323df40e7807922a205840c786d50dba3f8c1a7854703163ffc32883cb006601f43b987751d421e0c3f282331c5e33548e98e971032081400380fc839f1a8c89081a10a3217247d088010cf6076435d86bd0c9e139c49a821d05a20b12084c0f5106600d403b835107222d2c35180ed011e1c9467e8829109a44847bd874b0cf61af427384f3134103d603b803516960d44076805f01ea01e40c786d1072204240d4d0031ef10426890893d03420f143878f47017e38cc323835916a103d603b803516961a8c0d083c50e1e3d1c1a8872501ea03b405f91210de233f41c8893d16b204247139195108e19144018ebb219104263928fa10cf61bc467e86a3127a2d6435e8e27217103d603b835101da02fc89080350342017c387872516960f147bc8f470d460e4449e89a7021201e40c786d119fa03d48014109806a24f435183510e4a01dc05f86f11f4233f407ac69316b2443c2568b5e81db01dc01a83c5169603b478a870f01e903b603b803516961a8c1e280ed1066209c3cd881706a2068402f8f151ef207f40748adf09e6474c7f2867b03c6223c80140f583423d1c78e8b05233a07f4083810302be4b5401482d10f0903b603b80351e2a280a03bc39100ed023e02f86d10de2223403c407786a201dc392827f00be069c01a808f0b6a20cc7b68825104e20bc72a87df07920ea4076891b123e03d403c9151059a058436a86dd1fc60d3c0c3818b0da23ffc32786510cae33f403a8033165a064410e81eb274a0b4465c82652412456207ac7250de23e8467e867b0d261a345969205021103b67b6805f106620bc3ef83c9075203d44128e55104e16d413f803501da01e48a88161031e1b5436e8fe3069e06140c3818b1ffe1b443288657079600cc3f78f5f11b22a8410e819112f64e941688cde8323139c02f8833105e1f7c1e48829109a) (ReplayFast.packedGroup 6 0x139c44f8b4b19323e9c35186fb113603a425b81070d7a1b7c25c846d1c191b563ad8007118e009c00e801500464b0c715882f0fbe4f1444a46cf82be18041e885ef1e2624847344679800e22122c5c0ef1909161e69d85231a6113760038878855f2bbc15782d2898f057c1e783d327ed12fe9d585dc8977367c6ca82b7191d12e643c93f1118d12d614f903889571d1437c42b1800e0ed450a40bd856202f416944638ada35121ddcf491c550b4e00382d307760ed450943bb85a60eec1d88a2887770b4c78a90b485a712d451a84630a26162c36c84b91462174416984bb245a26d425583ff0cae2bcc38c8a2910ba395437183930776289a255c4b5095628d225dc4b5146a162c23186d9145e4b0425544b9896a28d416987af288512d61ca82d300ba284c16984db09ce13b45188a2f1eae28b21ddceff14550e56415923e85a712d451a8965072a28bc274856d23da20bc3ef83bb14260b4c7fd8d1714520684a0183c5232e07f21ddc4b5146a2594274856d23da20bc3ef93bb14520eec1e082d318d90e564b284b5146a0e54516935310522134413881709de15b432b8f7d1fd61a8c51494032762284c1ddc3bb14550e5625a8a35072a259485f86a30eba172c471867b09e6474a25ac58b096a284c1c9839d1456289c64c8a2908c6159c36c8814872b28c44b28395146a12fc4b280f309710e5625d89b50daa162c4b28897072a28a47458ae6897712ec2c584c71f622b9a263ca3112ca284c260c3b5278a1dd43ea44bb9462259451a84bb097f161c50944bb946225940798965097228d40d784aa8973259444b84dd09660f241d883ad14523a2c515446388c61b742bb84ab09721ebc7a880071462133451744b98972001c4b244b9896a12e40038a12897312e42c58fb1000e2b9a25cc4ab000e26d42bb85c10b16195c27880c10fee1ce43b944b59b82162a259c7d50fba200c798924088c7001c51940918e1e0664048835d2595024689b80908823001c538428b800e29b2048c57b129a1d6c39289591eba172428c928103320244206914d0822118c3518757096612e42d58f9f096a055414544b58a321c942e485ab1eba05bc9df92d71d224d2ca1185ed1ca23d742e4849f07da19ec4af8ae108ca13b48e94465800e44a452b4463812206644a685190af64a044ac87110eb6103420884650e4a17241d1816f0052130496b84610b5602cc2319423269217244a687110122066428c857b250225643ad840d082211941d1816f00524b5c39284610b5602cc3a584638dda1b9c3a284630c0911964ac85190af64a04206914d0e4a1c442e4894d097e12d425d8f4b244a02b49c185370efe21ec3738745098e181413a867888232d2c1e28e9f1cb9024638885190af64a040cc841100da24a4048428b9d2214da048c28b06ba0242145c5190af64a043888411002e1c3c145894d0e4a17240f0870b12e611948ec85190af64a043888411002e1c94387828b03c21724820875910de1b9c367833521c525ce387857b0a321c440cc864b05163d742fd82f706ba0d4a048c70f03324b2c2e4851923be0f041aa8bb3046a02424b6c5c926dd22660038898867f0cfc19d838092d708348ae4963870e0cd46d047118e2214642bd81991cf11c460cc8f5d0bea0d74388823706a6258c0438959074645349a5496386ba25862bd90e292bf17243a2869707ee508a4aec0d308ba452a4adc9011bba37943598de69203240435b86b51bd524064808dde92b317240cc92f492af255c147828d1871255e613829319d525566ea8cc90a4637a24a9ccdf051e346a4a3ccdd1aad232627688c8927f1ce4709493da04a41fa49bcf7d147924d6a0e91fa926715bc2b589bc9263077c1388da0925f139c52c492d89fa4622256c0ef01e6287a070c61109590086010801301c24cea493c00712dd24869a08f5915811cb62fe872c839b073413e491f86023cbc4cc473587b21d841c042ef81164c62047c7351d6a00a41c282ef011d22fe04388be812314644a6857b00524a04048817521892476195814f0649246e3988eb5070d24662d3859d09360a9c24c491786360ee20d8c4870361245636593369227008c00b800f003e243a488c4db09e625c2487d00712e51d8624c915f09351cb62f585f30e59176e3b085da8dc3393c19546818dc21a023bec57b103e1df48fb48f582e623d2461c757118524361078fd692072cf41594727820e1c9a480c6b11bc123fe8dd8d3291f7146489a47a3a2221e8a47cc5cb0ad215547ce48f7843a0ca247ac22306551cb63968f850ce6199c155478591fa1e147db45658aca3f52479c1a31d6118be8cd862e8583125416045c78be6171a1f8c5e907e123b600f8ed091d73dd4262428b8a3e2bd20ddc0430375033614580cc8d3f13c434f46038c02180a016c02d21811f9e23687e691cb116427c919f1f3a07640eb8e470051238e22c84f51c923ed481046ff81f61bfa470c0f319e5222e351888a91bf116427c8529233e152a46ed1c9080638ac84d48db800e231a46cc00714a5235e0038a2291ab16747cd48d3841a451472e48d189b61aa457d4769805e1da2461c1070ad215740fe48ad8bd245fa447c00714f1221e0038a248dff1bfc84b912490ff06649e04875800e22c2436c007115921ae0038a2090af001c50c4845800e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2802300d2450c011e0e0038a7f0726297a0f2c757124a03fc0f2893d13c218060818209119e1fdc8ce8053055e04cc30041e58412272402980450eba0794151878293931d5c3fb49258eae24943ae46f7800e1bda47cc45909f2467c2e5872511f207644e449e18c4e26b24eec6111d8d275e6d08387077e48aa4eac9d514ee135c53449d589da136c53249d38d82485c2ef49339266177a4e8c87b03ed273e2f9845b1079273632686049397262424c49c9a332232e10480290a96014c24d46f787420e3c530427f84fe1bda169c8cb05a517de13f85f6936b09fc88f49b184fe49724d6c27f1d6d24c649882d292db25b41694015802a0b4a010c02105a5023e04782d283cb0794169491992320b4a4d5d18305a51cb639682d2918b2314169490392060b4a0d8c1b105a5244e48982d2915322a416948f791ee0b4a4d4cee105a51e1613f87848f8b09fc3e246418c820b4a318c27f0c6102de05b82d2934f4ecc1694897912e0b4a4d1c27f215526867de82d2836b09fc0da481184fe20424cfc27f1ac5267613f8db88c5f09fc317499b84fe45c24cbc27f1565265613f905484ef09fc13b412984fe04a2476c27f11d9264e13f925e91032204169490992120b4a4c8c27f26e9263e13f8ee4931b09fc859498b84fe3b5a4c4c27f2049261e86682d2930b09fc6fc498384fe41e20e8c1d105a5260692182d292fb09fc893497b84fe45f24bcc27f1dfd25ce13f931492d709fc9a8483184fe20c24b2c27f268d218643082d292bf49ec169495984fe47e24a6c27f20f924f613f8e88925b09fc878492984fe3a2a490c27f1dd520b641682d2923709fc73146d58daa0b4a347c68f05a51a3634682d2854f0a9c16942a385460b4a10fc21f05a5089e11382d2845709fc115429b85360b4a150c2a105a50a9615282d2853f0a7c16940dd81ba0b4a14ec29d05a50a5614a82d285330a641694297852e0b4a139c27305a5243e13f8ae081ab0354169421d843a0b4a13ac27f04e9039613f80e485670acc16946958d2a0b4a349c69305a5088611082d285530aa4169469b84fe1a6a168c2d105a5034606882d281af035c169427184e20b4a472ccfd05a51a5e34b82d281b7036c16948e39fda0f140ca8f15233a07f40838a0105ee3e7a46fc9ad005123765d78281178d1bde37b893c91b70a4c69b48d3837a0a1c6818ca50a463432467c0d90fed08660188218919708741ac83228433496c10c48c78ce6181200ac01512d5023e00a808e918b005461f48b1802a47a23bec0150ef922a600a890e914b0054469489f802a239244ec01511bd190600a8640873f00541cf489b802a5002212c0150849059e00a81669133005475445c7802a171a0e4c0150391225e00a919487e300541f8454b802a152a44ac0152359224e00a9312910b00549d3487b802a416243cc0151189074600a81d090eb00549f14873802a3162437c0151a451e9600a87a48f2300543c84861802a4b5242cc01510c120f600a9094902b00549124805802a3ad23fbc0152035114600a84508cb7005432d47f1802a443a3f7c01520091e7e00a8f7e8eff00547d446e3802a3dca11dc01504751b7e00a8e5e8dbb005471c46d5802a38ca302c0150c0900a600a80288d9f454c5394679802a246a29cc539051e0a4c622465d894204e424c4601802a20122fec55d0aa6407a2fbce89017917be0038a1c860732ac1818ce28b2b2f6c41e8ba2839f424c0e745399b0e0a3463544dd852630d2263c1bf21b6066493044b999ba3542238c00711450f4e0038892879f0f4c1e7856d000e083410788a308e2224c25c87dd1e624a9c02e88768973001c107820d08e24f1444943d3871a22621e7c3cf0cc50f46387820b041e0f140d08356879f2264003875b073a232a1b9c00711390c8610682092676312c16942ab85562b6416942118fde0b4a101c5e923a9057e1e18f1681fb166c8d2404f802a08348a24027802a22640118007147203e450a81951e3a059c52185af004e1e7c3278265002a28e407c8a15032a1c1c44c8b73147a3ec42c08b1d258a28ec9e18a41009e1aa480d87570422368a013c4cb028a041c3f840238eb6001c522401d831a237200ac0070046005400e85c9004d008e00a801d0b92008c44a8859114a3d742ca4023800e005400e85c90046009e1b98aed0cf222a479388da80470f4c00e80150e4a1c2c0e5894d10e6227a00ec0070bde17dc01180270cba00742fe869902be233c4588685115239f427f875c804f0054496815e804700540118a870eb9008e2f7801d0bfa1a6400a83cf00461d742bb9279251e14e470d8319064219e426e80bd04fa001c88082831129007600a815f01fa1d7200ac0150daa001c36f86010bde12e437a815f0bfa0f4434c8203098e3c4c367829f054a1d5c7db86dd1ba20eb445240158daa1b7c0af83cf002a360400e935d25164e3412c825f1205007636f8d81000e17bc0af8e5711521b7c6c08875000e00540138023003a1b7496092c28dab0b4c1d080070da91b7e25c875c8dbb12e400a80270046007446786d925851b5646784b9802a009c011801d000e1d6c96188c709722294715851b905e1f7c1d683c889731b54003875b07a6146c94a88b1004e007400a80232586231c7158829109a20bc3ef815f0b5e0f3c30085ef1ff6) (ReplayFast.packedGroup 6 0x2ebc2098b8717822eec5cf80a303c60382017c02f145a140c209859f0aaa165c2a687ad09420f74226809b05890f7612983dd175e19645d047ad805e28b4281848f0f5a094c2dd8a0c8f5b28b4247804b005e082428f85550a9a11341288a0d01524ca4014460d975e0f761438b8a871714043ae402f945a14042cf8597005e128434b875c805f082428c851f118a00bc95a808906364f32017c29b175e0a9c516850308ce104c28c851f0aaa153402482c517822eec5cf8b79089a184401783dd0fd621044ee87370e720e2c5e242c59776146428f804504b205f45df8b9f0c1a1eb416282a117610b165dd84670b3e165c2508b87053a2ebc0f182c48f5b1eb44714a2d8aaa15342248259088d270e00389c2944f146493b48e38a3215542a68b8705260a1c5e08baf176200b4128923516f22e5c08d825316f22eec2aa854d177e113420f881a8f5b1eb402585bb125a2ebc5cb8bb1047e0adc5d647ad944e238c3d64a27944e16ec66e8bc08f5b457c5d7427584ea0a1c3d64a2b89ce13cc4b747438e861c2a514c155029a0c9a4ffc805015a20544ff81e09397248426245878b0e329a4b9c9731395268e24b8e9b13461a743a08ece892f1d2424b9414944f2f041478baa847702fc11d4a25a33a22c42284a238d6e1ad43914a15883e3354019941693eb2ef45df86b51785279667f8287185d24464f2891109be29da4e4c2931391253e718894f10f527964888974850334141408ce6939332d461d49b799ce0a3c6a849838ab2155428f89f492cf153c2a98072926f31ac1438db491c70a045d540dfa826037c24b80a71c421f763a089a28f5b35941468c4c8e4731bc1468d908c172e441468bca8a8725f41bc80e684eb31341408c4281cf25f44c180e704e914fe4e48cea879b30a461082c318750ac642c8ff5005100760c68007079203dc3ea87d90fba1f1c40b879b1e620cbc38e8b710c1600720e5c56f1e924c0a0b3cd9d23660aaa011c00702ce291c0118dc11429059e003816712ce008c50a93cb0396001c0b389670046285407782b107821d6c9d88a4509e60dae69e8f8918f9072e003816712ce008c50a80ef1df223e20b3c0070046017450a4023800e238c51c8023136e059c522856f039633042ef41cb89ce13cc27684db147e0dac4b34167800e008c4718a3906c21d6c87783b1078634ba011c007032a28944b38167148a008c3d7922d148e290451f90af0d0a1aa426885bd01d21af42e981f7108e23e40e587231929059e0038a2512ce059c27384ed09b628fc1b5ca3d1eae29020b3c0071c96065451289671e3a0f3c1b58a411446041c3938825105207dc0cd8a3d1caa21342ce85a30b4e1e7c49b889f0d4628fc2648fc5081a05640b392a314850dae0038a2512ce3ec447c85cf11c628e41d886a913ca3ff40ac83cd147e16c429f836b0ada4c5a1b5c45510461f1c4018e970a8e150c1b543cd812e0f3c28187ad1486158c2d7913311a220943278e55079927963548a3d126e1616423885110063cc44f285850bad289600388e314720ec4512884f148928967d88a249447065400387af0e4e29145118a3c91c706841e281f90b523c5447c919d03fa001c4718967075a3fb49228a27148a13cc69e88e9096e5012513cf15144b1d6c2df48e39e2a392c4718fed0d4623e400389b7079e0eb4877875b148a15d41e487db0fba2134798893723d638ac51f87a51485288e88583cf000e4d4c96c8967147e041c27c845903ee066c8cf8e47005128865348a7b1f9e29fa176c91d05d928761168cf8939f17ac4e74a1b8e4a238a0afc73102bd258e39589628d0316e434045eda4360aaa1f8c5ed07e124a61e88928807f00fc8e649f9841627e2463c20d118d23d61af88f49433312c154491586762452486c90d079d284e8f783ce9303083c36486048b8f17fc2e340b786b202da0d6c1ad13011906349864091db147c47643f180260fc2159cc410565166e2cd9190941f001c5324a0d975e0a245f04a0b82fa0ca2503c07914b90c0606e830085d30b941748360940b001c53549f580e600a24b5c31512d5247e5e8873917a5122e2d0859f17da27d208fcbcf0e722f2a063cd17018e31e208ec11f180604745fd4301843e0aca08fc11f09150bb6886891f05da0c02501cc2d051a337a4ffc155064d27ee34b849c93f30294035802893ef20141c449f597d616aa4f9cbdf0b55231e31d88c68f0b0f0c3c2497992f227c616f82d293df0e641c788f8893f25f424f49ed986a0a3467347179b9637243588dcc8c0336946f782b91b31047608e8bf2823f047c300448b8e2e324a064c0c91c3911ee245847a93d71c3c1ab49e989ce136c14549d5800e27524e4cced0d66339a492c0071491084e0b78028806300c410948f9800e28ea1d3c007074d1806649811b18a907960038a5e804f07944e4875713d624944f48fb70ea6001c10488f9140227c4081860112e61b74008864705ee27b41ab89ef049e0d841cc802693e327243ab89eb124a3edc00382091c7a27b40fe49ef9f6e42841148da71be20e641b48a3a93db067c0ca81a10a960d841148c5c924b25344ac8925050527ae3ab820904461fda4f4c209008a1fda477c87b11de00a24e4c21f041227224f1c39314ad27866f68de30d6e37a2492cfa71f4a38f42ae82f50ad2)) (q (ReplayFast.packedGroup 6 0x792044c75b00f205641e986d10de20c7c18c82832142022400381e514f623642b3894481fb042c3f893068113001c41a8a2d14ba15b44a2407987a61a5c05e805f00f223143ad80dd05560b6404481811d721b9c2bd80dd2736036c06a8697148e1e8c043835d048a097499480fd0a1e10340dc92cd15621d541c0435787520e0483540fd81fa070c47d835681131a5c05e80dd00be0b6403c88c501b61d6c06a85cb05f60c7c37786e90632022476e88bf010e15342a7879107c23a0c13386470fde181422d845f07210f8634b80bd01b6035439b83e10a123d9c55883631a7233fc55a8a45007e04046a54ab58f6a2ace3e883a69563172c39f88b687c3070c82683579b422ac203cc697017a1d6c02f83570996198c1e7801b02b2037406a83e102ee0f4c368904700f10f8606e82d907a71c94472407980f24b0a1abc6970eb6043600d80bd01b6035408683538cc60d4c27689dd09e6392440d43538416506468242b782920f4a02fc75b029a053c6d0814b0a3e009400c8697017a037406a80db0556172c2338725139e23943b88af90b56120402f924706a60adc12e8245063e112c558870f06ae0d743ab817f0a7e14841f08d4b1a921adc6a34ab1a0d60f1c4ea8d3c856f0adc3928aaf046e1abc69c8cff057a31ea557c3c722b10d4e0a5814f048e096c15bc35320d60f1c63e8d01056e33d202fc01900bd0b66574817c836f052c0be8879036e0b62555c0cd0c4e18c434d4aa9800e08a2553c731040910961e18424855b09f43718f3e8077191c01d82ad01792a960038a68931f012c4c74aa3815e07cc1bc81cc954325f48724a9f88263b7254ec61d13012a6e0038a6295071ef48608a831d752a6609b922f05652a5e0708975152e3f3441d4a97800e1f0698e8f151f6e23f4074896904da1a8c1d887c11ff52a566b682fd1b752a4e095813512cd182e305828f05262e22548c57b235e21e232ec45b0cb922de45b811303c23e7222fc6ab08bd2a3e168826a951721ec94940c9806e032251cc0b314712a1e3f8902a950b17c42ff86990ef52a0e2a890ea857f34f467b82bf1901246e00f897d01ce246c0ee85aa8d3719b434d493780f228b443580f914f50a2649b82930512313a540c6611b6d24b637386ed0c0917363a385cc814b02944968103005121fe99c887e94f30ca41e740df8096189c06f4a71985a0a1c67d4a6f9a360a4c61641f1862a07c2532d0c1202e1e523c7c47f090e3a94385802d0f1d297e3a28313238929460549072948f05d42bd88be8e5f09f4721872e948b0ae466d4a4397822efc3588bc29483328c6564a3f8d6e1ac470149cd8aaa14744e64a3d9906321c3588c8494771d4487f49278ea643ea400c3ad03c91eee02d87bb20651e8e99b835d1d9507266608e2a82d3001c3d189690e0e05a4777881a82d317543ae87a30b02072400389690e0e0e3477e884506660f0c0ed81688f470bec2ea8e4b0eba0f3c003819509e614dc427923f075220a41c68399109a29240ed82831f6e1e8c99882730ee229344008a4b0b02407438086e31dfa0f9c52848018baa3bbc445936a82d31724485816915a114de1d8884e8393001c4b4870705f6392c1e78195071a3bf442283330786076c28c85c907ce0f8c40089270eb2481c384870d0da2072470f85368427195c2b88e7082eb05d41094a399dd209f2517c3c5145d28d60a691f294671b8c3ac4a3191ae139c2f743538e1e0d4a517c1a113d528b603c8a50941714640ed88fb23c127760038910932b0e640114985932a0aba4a8c85913d5238e0148841816639ea388c6ed0dce1c44302435790b20d5a3f6c20f0026009450547e387523e1483542a9855207ac15947ad9b5e301c20f8db08ef7082410682aa81770ca405d82f88c2b123ca0a446d911e135c5024045808a432a1eec72b13090e2e20792cc861f026c58942c597160a345e341e38bda074e33986670555052600381ec81c3001c4a840cf8ada0ec400e40cd849e2ed2017c995054100b60168bb50a321474908402d976a095c0178bb50a3243040168255007a418c471402d805e146486085a111ca0334017843b0a3215542a68bbd177e1adc5d8802d178103360178519218215542a6838b089d00f62aa854d0a06416a01cc739170100be0e9802f06362ed2017c1d30aaa1534017831d007211341298bd68073074c017831d04a22f5a017c0cd178a00e401784130b2a2e8c5ed8615007a1fb43bd80cf282604645168099025a2dec9298b98819f168428c8597054e1d2c0708be08073074c2098039019a2e2c28c8ba303c6033c18740cd8a9a155406682c481c31ce40038a7c807315342aa80cd089a1884017841300720f74017854d0aaa033422686210b2a05243d6829501c100e62ca8b9502921eb401c8ba8829349f41518287175d03360e9841304a203342ca851902920c3e52e838f0439052612880cf86c62f8c5d18bdb0c2a1f8c3e1814917aa0c3c5eb40cd84a2165428c807880732fa45ca8039019e184423680cd0b2a0a545d747ad8b42165c3a5800710822ea43d682931729210628c83a114f91eb65d4829307bb2e0c2918b8c83a7147428c81d30c561bea0e9c1d30f5a09541ee47ad8a9a155422686210a3a146437d81d30a9a1554226825707bb008c5f2830b17490b16129844c81c3) (ReplayFast.packedGroup 6 0x4ec4398845308aa008c7338a6303da084438588ac84eb001c15b8823104a1efc13a8a6b16961a8c3928363078a1c3c00388a70342283c1c78465017e0d6410e820306aa05841d6822d150e225c164801b14ce0dc41b787fd14c50ade0038a6913aa48fa13ac1e704bf4bec0bcc00702f220cc13a825f13790a162d1892684eb001c53380eb800e03ac52589e319324f6401140eb8db2159c0038707031a40541c9885b14ae1f1c075828282f305e400389bd1066097e7d889e282f320cc0bc80070b8214642a089e282f3001c45385770b82146412f87d907920ea41c9839d14ae008c0ed8fb717661cc43798179084a16ac33b887b124e0ab212fc737000e069c2bb85c10a323d9452581a10e1e0f14325835513d60d6472591bf1d2a080c7f6424d8e5627da105c9810dbd07b61ce8a0483ab06640c982f4836f065c42a417d89ce13b454d410b80b6285207ec209041a006a067cd85179211ea02fc6ab0d5a2212012c8ad071605d200dc10b0d2201e400d81d50e8a1d04012805f091e125406c80d301fa033c79c844b012e02143f68028819f006c03c810b0d221d143a0805f01fa1d6c0ea848f019e0a040be854b0c5e275207ec51f01fa268a0bec66300ba13b441940cf891e0a044ea88c313f9022628f81d7134501ce38380ce804b0224085874503aa01e400d807326ee097448682750a06092434880d901a604d409580251306268a039c63f0bf217d4085808904921d043a281d50d1601e42e5825d0cb6097c48e832b00be12542a5800d02562a4c0398f33036d00963a280d9004a1d0407e854b0c5e12543458f3902fa01245f78329010a3b1432d824b06b2344c47783c7106d03f60a680fc82fb21d40b680fd91da0ca2012c02526be03f44868e4106be05f20f0c35f0fc9075600d8f8322c5070e22c930c821b286424782aa8217277c00d4089a2c6006a03cc9950035017e49a801b8e4a23943ad801b00f2017c34b80bd01121bc437481c302160b84169410b8d2e02f402f807900361d6c39288e501121bc437786e901b603740e1851f004a006408580d50b960754086832320ee2be47ce89cf0dc61d6483589dd20cd07563928aae8387037406a80db03aa082c462823505f2070a0eac10d14264ae4089c85927fd0436368831311d221140f281131f5a25445038889111a228a085d19d021a042c1898a2f038723a442281e50227001c29b8a48821b467410589f908a1042e5a892b881131c94472801b00f2017c085919d0112008a085c7250eb6006c03c805f0d2e02f406a80db0556172c0118f2119520914849907715f23e7445b89dd057d03f61078a7881e31984546401b80f2017c34b80bd01b6172c233873702160bec00d875b0e4a0f143ab80f106464ae48b581d70ee216ac57c93cf0902277407e8c71193e322c6448aad104103f62f380fd0d06362207ec2150f721db407e8db5057a386207ec28515021a22078c10b0e4a239437486ef0d2e02f406d801b0eae1d6c1d4805f0b960c4c82280f108b223ac265810d01fa2312086c3950cc503c63ad8697017a036c08582ab00360d7c02f872511ca0c4c822824504b609743ab93251f421d5406e80d50b9603c40868b21118a001c51e88b301e621da086c11126221024326888481e31d5c3aa850f21ae160c0e189f501e228ec988889a81e307dc1a9887a8037172c34b8079021602f406a80db01e21c943ab845f11ca1bbc086934d00c24ee445b801b078e1e4c5d58bc1175a2de4196824c821b172c861841708160784012888481e31a5c02f8079021602f406d82ab0eae02f405c800701e220ec0868113029312b451e410d800e0aac41d8757022612b412488e681e3001c1d480f1029204344b892d301c20d7c12f8d831cb61bfc40d4149800e1d5c08981ed147904360a481d50eca1d6c4ee40f1908a296c26f80f10eea4e2a085c07900be1c9447280231e4232a419a82f281133a44654407980f2042c1af8697055601e4108810b06260e043ad87571b42076c05e81dd0de202242a785530b0642fc1c0875701b6096c122825d022601cc15b88c48113084403c86f10eb645e434b872b264a01e4108810b062636840ed80bd0eb60e041d482ab01ba09743aa80890cc604344159008811336842d1872b13ee022444242b782260adc51e410b8d2e017c2338737195634dc6718cff155a1d7a044c40f0ac201bc32640798e56017c34b807903ba0e1c3ab8391017a0aac28f825d15f2008c29f8307196501e61e7821100be1a5c05e88c50112042c03c831907233c84011431986c20cfc01181a312c632a411a85a30d920cd452085610df610340368203143a0c1c66d40798d2e02f406d821100f2042c04483cf118a017c155854f004632a479086c90df6096c314922b11e6044c4b181c309ee13d42c1410b8d2e017c155810b07820d74263410b8422017c08540898422017c044810ba456042a044c05f0112042e654802281131a5c05e82110dce1bb402f82ab01120ddc08542d9860e35ea085c3cf01b6008c79082451482042c93c84890d41042e9d887f1237627741838ce681131cac1e0838680f31cac0ed89d680bf1a5c05e80dd00be01e404483cf03023b249cd810b0422076c4e78da10e224f6a085c0890d2e01e405e805f0eb6008c06e81811d92036c0488169071a))) (q (q (ReplayFast.packedGroup 6 0x744228a971eba1d7202fc26d01d21c3c9d886a3220a11b441187bf059608b4407401d800e25d443b828506c61d74392801d0b02017c0488b4b0666133c4888a2b0716392435686ab10de00b49228078899f146c899405f800e1d744ba8877050a133c4888a2b071a008c1c7805e899f001c4b484c7998248fa00ec00712ea03842b784c712d20eac383801c898f03841b1800712ea0a141e28b4b120a1a8c92292df098e15e4199816506b2008a263cf790b460f1448280e903421c3c003897501c215bc142838b0ac224444b883fd229e177a253c57d01d511b65c28e2b01d63aec1994465800e287a22ad317099e25fc41244518da2056416a88f68853083c106900711d2228a212c007137d105e15581350179100e1b185ec87e3053402443e18a3200b43ca430b87c233bc1858ca087c30c241838cb6877f0bf460a4097812e03aa1dec21d06b20caa1cac44b01d50e460038a5a87171c3c0d0901c86e3026c075405f8e4a42fc02f88e481f70ed407d84db0d52201c0f784a71fb2151c2c8930e86df13543b74335a02e03aa18ccf7b1cda009a109c1db077e3c8a0fcd017004d05e622c80c5a1ca03aa013c02707260314003828502f2009c0758a5503420f140fc89c7042625dc3d7940303fa362c4474213875a502a0fcc3c5034215fc0fc9402818b001c0bc833506de29f43838027075603ac14283630b7e195c7ad885d10c6395473780c512ee502c4e3857f0d3e223c2c6831914e50316075865714fa144c38387af111e11b42e883ff04262bcc38a80c486df0a1407585770b821a8426590b10b1d0cd61c98026856f0874135428582f21d720d9c4b703f905e63ad802706c603ac00381b30cae0dbc19a88d903422d2c0bc89c5056e25d42788801035e29dc0fe84b71c0e2d946e741798eb606cc075817906de0cd446c8b4b0342069c2c181f983fa0a140fc43358cae15c419a436f81d61d6c0d986570ae20f141a9c8d9066b1c6c7f5431986be062a0d9c1b307522d9c07541b381d61c9427686571dde2e1438088290eb2213435186be82f3057c003875b0e4a009c075838f071a008c7ae86f11f42239433d81790822271427185710d823f74428884b0a8a1fe48b2842302b21e9a0bcc4ed0ae2274a0afc65701d5009e013875b02f23ec400381b302be294c07587071eb6216c3e3817905060b5407689c482bf3c540bc4027836605e4003802701d629fc7d8815f138e25dc18c8a551f4e03a41de84f10a923f0a18cc0071f62271c14182d5231a1e5c3e380ec836706cc27680ea836705e40759223105221340d986a31ef906ce1e190ed0e023bba0bcc007004e03ac53081b3108a05e4164c0070baa13bc911882f10521f7c4268ffb14922d2c3518b6a836703ac013800714c21d6c0f281b30592296c179c6570b0a2c9a164c2b714921c1c39288a3020e47c45b9859d0b4616c444f8a58836703ac013800714c21d6c0f281b314b6041c2768eef0e0e38ec52483a9120906ce0f280071376009c07584d507fe24cc41188271006205c3cd81b3149206841e28b4b209607f20d9c5cf0ae2001c7f5902d018632f420186550a26145428b830b0ed105e63ad81e4804f05e416481e5004e211407582f303650bd632b857100f6030439c87f485e7001c09189bb00f613c41de85490a8a3dbc7d98818836705e416481e5000e009c42280eb14921c1c11481b3137615fc169c0070ae213c432b81af1fba296c342858d14b105e601380eb05060b547d880071e2a05e44b480e10e0e06348b4885b0f8e276a0bccf151f62001c1e180eb02f243b43808f5b077a219c65d89b882f303ac2b880071f621a8c0bc865716d6214442587f9102e10a47f589b882f31e744268b6a804f05e40134227844e0aca0bcc7370eba057e1e190071f6e1ebc508878511fa1fdc06b8e6714024cb44d4815e804f0b2407581e50f5e001c52d80272806292435492af1eaa296491689ba804f1ebc0038a5b09ae195c45186a3255e29644068505004e1d5c50392a9119e1b6492281791fb50b262ea92fa857f0abc50c86270d310af639b84ed0f0500ee7a1803a856f23c450d42758786076c398877108b24c742ab851f0a3a2d0c45887f1096e0fc212fc8a5001e1cba0f6c3b51e5105e633d80bc81d707b440d80eb154a001c0bc8537149505e60bc883301d62a940f6881b000e3c5442783ad14ad05e607581ed10362a9427986b9247d03ae07580071b82097a075c007106609d452b875b0e623ec41418a6b137a0b540bc80eb14ce17045058a4b0e0e224213ac0070726097e3ad8a6a83db07b402e883283db097c3ad8aa504ea001c15e810703da0ada15ec25f04ea0af47d38464857b097c13a875b154a001c15bca4b00e626f47d8846484bf079c0038a6b04be1ebc3ae42758eb62a940038725114e09d44ea817d0b9615a42aa889e84eb1d6c55280070e4a09d433d8fa114ce44cc41787df000e3fec1e48a4b075a326452b42758eb62a9400388a7056e283c083819b057a26f47d88f5d032a23c452b8a671e3a292c2d7879f0e0e3fe4327835f071e09d215ec00700e6474c6858a4a856f1d6c5528007094a07b452582b700e626f215bc0071eba299c899921710d109d610e8a8e8423065c3be41ed800e283c4ea82b71046200c13a8a5703b61e044948c991f6e) (ReplayFast.packedGroup 6 0x12e2093c0450216049c066804b0e4a2042093c0451f0604e40158280808b01141298934808b3e0c02284fd01d6195c48340459f0600ac1448d690412093c1288627024e1014811844b008a154c541874505b6093472485690455049e0af80e798d20a1c6d9402b9f0600ac07380eb09c6135c0be828b0f5e1522015c0e7099600ac4ae827906660f7449e82e5073203ac2658135025603648e8828f13aa18a409342e5899600ac4ae833307ba039c08582e5093a1974175433384f2132c01580e701d6006c4a380e705ca195213cc4cb005625740738279062f094c00d402b8d22042c2d4874500550b963ca86f1131100ae17280e709961d6c4ea877108b215342ac85570aaa00ac26142e58216168c17282510c62006a172c2e5062e06d400d431785ca169c07384cb02160c5c1279173047e28a4465862f15263d444ea43178b4e039c26591171312014c1278a290c290b962d1810b099602b4710813e849b006c129844b092a18b4022810b0b521e3a073cf830132132c19980e70036094c225824d092a093c4f2424d8666039c00d8f830132132c129844b131203f4085895d049a452c29485730a16116c3a58885062e101c1c4918f071d093619980e700363e0c04c84cb04a6112c4c48045047e03f4085812b1cda392422b838f00320b9412640e786663e0c04c80fd0996042c4be876107ca039c2a685590aae155401e849700560924336895d1305039e199810b12fa3e0c07e891b0c62039c44e92951cda017423284db11ad0e3e48784db071e0e42199c3331f050f3600386de8667042c73683328733288c623433382160ccc26890750b4e16942cf84050996026409f898b0d16428c224433389a2041c345410b8b96042c2e2817d0666172c08585c50b32134479e868a86671d242e485cb0666430408584cb0b8a0074a09839901d629bc128825308950e6627784e508210dae00e84eb000e28ac208433386661d244a943338e92042c2e285cb0b323e0c26584d102fa439483a9069025617da0bec0eb02fa138c208410b821602e43a4895706661d24085829328350cce08580b9066506f690c89528217172c0859413037a0cce3a48a6e837b042c7c141a798ce2fdc634813b88960cca085c5cb021604ec09c8749136e486425c413b82161d244a985cb24322b62085c5c90b96042c50486870e9230e2085c5c90b96042c61a8c2d0e921d1c09989571856430411f81bd241624f41e6410b834e17242e58c35185a1d243a383990276255c61c802317e2430411f8687037a30cc61483150636042ca198c368633001c1b583190982221c01384b30e1e3de41e281a10eba168c0ec81fd0afa3cac08844b394aa1304443802706d6223c18c801d09be431c3548ffb0faa12cc4018a7f232621f2260c36b111e0c64260801c86331d741b5888f00ba221c0138319202e141c52a86cf07621aa4776436b86d6007427d858d14fd13ee3d784fa8b1b0dac00e84fb004e041c3938e49032a06845398711138d13ee02e888686d74ef453f836b110e009c956901709f616647bd8a7321ca29542758f0686d704640f3939722020ed40778a55138e15fc2c68a7309d60dac77c8a6086d74ec41e0836a8e2b13ec0754711946e295237fcf6111ed1bce2048afd259a0d822c0c58101d5023e803808e8dbf13ac26f8a6c8dbb001c50b469f800e26ca033c2b3026e345c159895301b647943bd80670566254c06d868b80ba28c2341c75b16861d1c2a1428f8d06108420d8c05051e3062341c683051e1acc6c646839836107470745af8b5e419232dccd305fe37da240cdd3083e3772093c481024d1956029862d242a439a30ac209027e11b444989d488af00a44b384568b5316842d444978aaa147432d844e889b013424a862507f6267407280a7015650544cb87ef0e150b9e22680ea814b0fc41734089892e02240528145091e18544cd80e50e822c94284464b80460bdc0b544d193d210442688623800e29da2fcd15f00350b9e3a286dd064e0b9c83b45e78fde3eba13cc7cb04f1177e4a68aa0845727fc11545a98b521f722e7c74905890f762e583dd0e9516ce18e89168b230bf4694458f99be0c2418382fd1a3e329c9ed8d0e8b0b0acc31182ca873f1fc4264437b878e0dec1cf4583856639dc50c413d827a444c00e4085810a0caa2a4c05d0bdd14fe0ca850887b70174435408586760ca2033c19b01a204dc020886110f6021403381f707b6275228dc4b501ca125ca0a851791ba1d0471045158e8a1d72284c19b11bd1356184908088db1a8453243af98fa046c6184333883e03aa162ca19058a18c2187c21d06c10b2e159932f143108b604580ea83934ea4075418b84fa02f20b4c82b1e09038620280ea80ab193c32b830f01d5007602a8845000e00741c9875b12ed017e3278657254a03aa02ac00700be01543e0883a80bf1d6c00ec01d1076017c070800712ea2a5c4228f2d075e0e3474285b30046208c4bb92f91c561c944b783330de20e3c472405f800e25d400e883b00be05a407c896882d303ac5c288272002205c4128e5510463a1400380550cae1c9404883330b5e2ddc011853306b621140c58f0b12de0e3c2a48b5711c9017e00380f9226e25a200ec00712ea00744228a97263a0f0c7db819500be25a40e48333045a05a4011422d800e)) (q (ReplayFast.packedGroup 6 0x11c016804912061724025843b011610fc123825b006a019c05e80ab82123e0439f91bc80cf172428c83cf00ce02ac014827d1c8607340eb81550e521f8c1bd80631a7902ae2e485190e7e2102033c5c90a32400c79d90830399012e010802d008e0fdc82793f90c6617ac722818a80930084015809905a22a64350817d1a2d00d6010802d008e00ac01a83f7209e41b42f8896d200614642e4872b0092105c16889a9010602a4439806680934fe431981cd017900d6010802d008e00ac02485c9242a1bbc01a804a8093011c01080491d461bbc873408986760ce2025c6e10649012601087251f4100d604c825b12050086016804700561a4c828941f242a146401a8ea700920c4404c80210116096c3bf89310e4a4b5c154402184b60082024d051283e15e401a867f086210ec28c804700561a4c90a868d005a48ec0248347047634cc0318e6d0095018e2f2836a809302643a085790cfe042402482f900c61a841b5406386c61bc417d802b0e6e35ec7028c5f074e00dc3e787b309a901262bc8109003a1bc44868ea70a321b2c75d806323021dfc0ec88411ca616ac50c80b1048e0f345884035a83e10c4023802b0d264854828874500561a4c2bc868d079e146401a86e30ac100d601a8f3a805b1ef4917802d0092095404440a5806a0ee2044c02b0546371c00e83cd22460daa024c0990f7900b6128922f088200b2020c67312b500b612a8e60805700ac0168a6f011202a402480410f890226016802b141a0124020810b0e4a38843e2402d81be20c4044802b014a0124020810b0e5602ac31380c701c600b43068fc91de61a72016c1df0c4e090c190866d015e02d42d585570aaa14744e6802d0c6603941cf850e81cb189c4c68555003a39a42e98007095a2e62071c1b501bf00ac0528a70818f00ac0528041003a29c44c880c6815700ac05285ce811300ac052804902160222052d15f00920104015810b014a006c24784950906037c12c802d01d6168c2d08bdb17ba106c4f940498156012402080e30bf2504a071c0490056254a055c0e7009302ac015804914e102ae024802b14de012401580aa81b32ff468b8121185902ae4c8813c80930104a098041003a00ac024848f01be00b45ee84f101d50126055804881a7167c1f08498815701042dd40a58082504a044c2590589011622580eb008a02242408c0c8113106c2108c0a808b112c0758ddd181e10746ea4041805601040228ad8809705f483484d0808b01040938045005606f2022c041024e00ac069804512a6012c1ee831d1a21012e020804980562b62022c1270056036402080d3009201141ee4049808200ac08582ab130a39144f7404592f6254a020c1270082034c0da8041024e1a4406980450112006c8b98255112a147c3a28a291345010609380450082039425a804b0c4e0264015825904aa48c404a80a70156266c4cf81290112042c3a087451c421c2c2ac80490a1216541ed404b8056042c28b4045824e0224022804a811303f44ce404b814a03ac025801b0cae049c06c810b091e00ac8b9869105821d1404480e30636371c6e2841d1811038e02e87e910d6161c12b89548097038c093802b01ca012c8b140e3824e00ac00780d30a36049c06989970056029c05580a501d6042c8b9862725ee1fbc32b87cb13e50296093844d024e01143a081330c36049c015810b025608240259173005a038c12b865901a63b3c3d285fd1cb2022405241338216049c015844b091e457c392916301c700b4071412b8056458a093c02b14de00ac0858a71176218c2073c02b1405033e1d78c00819b121c1184045815206d201ec4891d4500ae7c18045007a00ac25c8045007a04e46154045807a033c00d8253008a033c7c1803d0036094401585030896125409340459f0600f4067801b132a088c127823f025603ac12880cd01fa011408587410e8a04d44b581a701ce121c099850508f60a14514815f005220140e1933920d60f1c3d6828718ca318c20f8bf48387243c13f920b000e4afc02e8657143e234449b415f92ce057a0d3c0cd092a3b3c514854b1526057e7e9827f241104d63a2812b01d600ac829803d019e01144d884870a0a14ec14288d310d6001c53d80fb14e904ae01e8317019d039e075802b0cae039a093cd05050e30d2067c0cf049e042c0668965132e189c3f780e3007a2792071c04b1021033e01e802b019e038c14040cf926a00f60158f83019e04e48af89b7019e0bac08589b522be1d2c4c98f83025604d401e820d019a08fc90c804b139e20143048682819f042c0678aab021626d406788310cda48d47c1803d008a09dc2ac929300ba11943548b93051a2f32067c03d12ae093c12988db139230e201ec10b06622564339872b04ee03343058f8302162564395867304ee033449e80b3008a280410188c7066200ac93e803d01d6195c067828d171d01160858f83008a08344da812702be13f407581a70ce609dc066860b206e195c5c7828d1791069e7c1815f026601144da897d021613242ad85550a861d620afcf83008a049c4da802b0216057c09792350bbe14e42348253034e0a4c6a8415f92fa130c26286ab0aaa09da093c97d025604e44e540459f0600ac0858045025604e4317812701fa116406c801b0a96070c4b980cd049e089441e8a290e8a) (q (ReplayFast.packedGroup 6 0x23e21edc0950381072e0e583e703523d7447c857b0b920cb40f2856d0e0e0f94777809701ee4f0c36880a507b50f9e03981e483970b940f283190b7e0f9c0d493030396208c0ac87c708c61b4407a88f687cf079418c85bf0f561c7c42b43e5865a2aa21f1c20504ee14d21eec0eb258e0a221edcf33009234b208cc0e10985027608c809c86a304641a8434d82320d32153c119054d051e08c850c821f046408741118232044200ec147003904fe09f801c8287050c00e4145828a0072121c243003908ee11d801c8133026400e4097812e007206dc0db00390f4e282801c877313e400e43af89fe0072096c12d003904e609c801c826304c400e4137826e0072168c2d10039020e041801c8207040c00e4105820a0072083c107003903fe07f801c81a3034400e40d781ae0072040c08100390236046801c825f04bc00e439f8b7a11ca1b5c68b06d50ab610682ac81770d7443f4085810a02ea1ccc59709150e3e01586408717158c2d743898552179a1bdc20d150d0d1e106894e868b17fc4e7433fa00e19e219dc02b13410ce6015895e86670aa468c40d38b2e034a01ec04d00790c961be8a38863700ac34d4317805627ea18ac02b130d0c3e01589ac85df0aa48a542eb80561b52172c02b0ded0b6e015941485b300ac49842c5805625b2160c02b0d190aa60158696854f104c28742a388260fca149c41307f10a3e20983f481d7113c075428d888e03aa144c44901d50a1e1f480ea850b13d4075427f887203aa13cc43b01d509de1f180ea849b0f9407542438a0603aa11dc4fd01d508c621a80ea845710b40754099813203aa049c09301d5089632c80ea8447110c0754211886e03aa104c44501d508162bc80ea83b3102407541cf880e03aa0e1c007149906f600389b8836b001c52c41a9800e26ea0d3c0071381068e0038a4e833b001c4554193800e22820c5c0071105061e00388ae82fb001c45a415f8bf6171a0a8cf910e6905060158896826b0684350903d04ce2a3c1a282350b5904ce0758e6d0039009e1c58026825715549b1412983421c3c1e880270afa1014977938d071626bc30f851d0fe23fb205fc70f078a2d0c35686ab005602fc44286d50351049e39b802b0d11048639685ec823b03ac283801c821700641084095812a0072084c2c701c5039635492af01c71d6c18c40ab8da21b6418c80a580560f4a045c2970542006a033c50101d5017601587ef01c501260298067218218b402487bd0af20f84104802b061e0174399808b067e258c0ef880510b24cfa045c2090056005413888591cf10176033802b00920c3c86080530c5a485412787bd07c2082401080a507721b9c04587ef0daa039402e870f267d0176010820900a60f8486087bd0c5a485402480670b66093c015830f0eb6022c3f780a5077224b437386d501ca15e41ea81090ab61014216810b01723884055802900ba047446b869f0bde11942b785b108a904760eb90450cde39fc3ac410b855e037c4208677009e073c8228116821315e47e040e58346042a045d0c100a618b490a80a50772019c12782570f7a15e41f082090042101c84e8e7910b2068c0ce80e5027a022c6de80ad0e850396029862d242a0f8439f8e20814b4304029862d242a019c2d980490f7a15e41f08209005619c48419099014a39e43f7860301c71b543a5406780ce3442020c04100a618b490a87bd041200ac07186590fde1d2c34686e301c9039e6cd8da90572380a072c0530f7a18b48609215009215e41f080a5085d038e015821c80971acc6e64041841218b48608053242a1ef42bc806707c2008402587450e7e038c766892d008215e4710878905de3c44015895b0cde075c08481171211010602082ae81c70084033804b04d24304104862d00a648543de83e1085a038c07380e4821721640ce8e210115039e3a28647125a19cc3378ebb055e029c0a8806f005103963a2871681c71d143a98716809708243168053242a019c010804b01c61d2c3f7864904d1038e104802b0d1a1b8a025c02100a643043de862d242a01241dc90e70e82012c015857904123b343208315237d037e08e80c782820072025d0c100a618b490a83b904121ef42168ebb0296031c034804b0051031e01582a700ce008409e406780560a8c86087bd00a618b490a80670ce2439a033c02b05a2094c11f8295054608241dc873f0eb60dac47f86e708be1fc4033892c813734d469b86b11a71019e203870d0c990126010805321821ef431692150092019c2bc83b904124ad481481c1037e093c045873f1521022e157804f0279019e3a283b880c71c342b0404b902a061a024d0c102de19c47ae80530c5a48543de8579041200840158049002e22fc12b8241049e1bcc3c48e0900961d2c346920324dd012e2bc88bf1eba1bcc39582050e820aba024c209218205d433880530c5a4854010802b00921c943a582a3027a02b40c34049a182082496b8174806b1464548819311c602f2016c2d9199d0086023802b00420fdc836872512d9008604d8047005a00d40108ea30c5205fc18580228043172428c8035079e00840168441008e00ac024890304b6012c21d843f08620f9c04580670e56391440281090ce21b9c2d580bd016a00540148063018e054c2b08e011bfe190c51f40c78606008a033c02b0042) (ReplayFast.packedGroup 6 0xd8c1d3830905fa0c1c6aa8d25195e34cc9ed824504ba0cb467b90331a9d00263db87eb037e30d40e58c0303ca320405781b519ce354430982b306321ce433e8d550452354c7218363046e353c9be8d470c521d7433986a10f621f0c3dc86f9207e1bd432882fb13021b0c0048d24846f06d40df81ff056508a63588d4f03ff097469941e581d2046c09f41cb836a06fc159825b1a6506d60da82951a2d06d60da81bf9a2e06fc14b9235131e26da0dfcc811a2e457c14b8331136e354c11f82c319ed06d601584dd060a35420d9c2a90eb906a6350875c832734141b48d2483134ec401340d981b200720b9c29f1859058e054883882c323a41c08026825b0a3401080ea81f7129c03385e481cb1c3c15840ab90b208ba013c0e50eba03940f28027170a209c800881709da02ac2b78f5b0cae3d142a29165084605642919139140d009e07281cb124a079405580fb025a215c0d080270722136c387816302c208145038165270a23e20b1c0e503ca009c1c884db0d5212a435e867b01563c144118803025a215c0e58925078a068407d847107fa076474b84af036a03a40ff8e3d05ca23142854161977a1582013c0e50396249409688570342038401383a90e1e05842b085a31e3d058607281cb124a079423880ab040a1d7450380bf02ca23e2013c0e1025a215c07d80e503ca058401382052076281a013c0e50396009c49241618b3e2ef426184f3020d04b607280ab1f9a079207dc0e503ca02ac2658f0510463a14096885703da03ec11d8390825b03940e589250eee03940e58925025a0e440a2c1a1078a06cca01412d81ca072c49281a103ca02ac2658f05105221344118803094a21a4978867b036a1c3c1e282431fca3bc40fe80b902221cbc05e8e99049e0aba094c4590231048e023828e82430f4c0a24109823a1a82072c10901ca1a843ad811d07a60ebc18c81b522560e42084ca070eb60c6436c80ab140e042409185b903f206d41638685094e17947bd8925205a048442e85892521048e0558a0710ae1d6c18c85b90db206242ba81931e06058c1da93c527ca4e8c3eb87d90b261c143818e551e1e205c340873d0e321a1433e86570a49048636c85130e0e40b483d8bb710b601d420a83d501860ff4144410981ca04741e981090369039600380e481e7073c2b040e5862a038c05580e5140e14642e085771e9e24940d0870f078a009c0908e6b06aa3a640b0839107fa250426f8c4901e61aa43d08d11036a193c123806704ee0e52090c5770a3202ac013839105ea31240da839d04ee176447c40e581564f6436c83a111f204841ac80e4824302ac2ba8925045203da072c7370db202ac9ec88f91eee0564072852108e2068438783c5025242841c8821d27120b84624927104be06d446280bc81cb148423880ab00ea41ec49283c5043a0d649388b51048e0482055c1a9015607940728173036a1d6c18c81bf035202ac0f28123124a017c0b981b50eb60c64342812d0d8232ec42941238352066405581e500be05cc0da857f02461d6c18c8685025a1b045de839d1092214494088f91caa1fe41fe80e11c7e20645038075103d048e05581e5062a06a405581e502e606d4072875b0632048c38a81bf98920e42091c1a9015607942bf875b0632039409189250e0e0b4a0b9c0ab03ca05cc03384f7072206a40d780e482e706a40558fbb03c904b60d484eb01c902ae0d480ab0baa03940e58925025a0b242c08766825b17540e58925277a02445038e2b105e1f7c17640ab815603941648370815701d40728857015606d426984e9105e1e3489740ab825a05cc0ac80ab140e05dc04885be815702ac41a4173825a215c1d190f282db1ae4715412d8baa072c49240e5825a06fc0b9816d01ca072c492809505ca11c41688881043a08d41c583ba837f025407281cb124a04b41ad81be825b039409681cb06ba2492096c8f901ca001c0e58925012a0b940f282d1025a08dc52e82f3036a06640e3930b0b010bce07281e507660ee412182f307210ece04a801c846f025407281cb12c22492096c09501ca001c0e58925025a258452e412d85ca036c07281e5000e23e411b821f125e088429091331d46209c41788170fbe04b43278b76825b025417280d105a203940e5892508e209a40228235025a00a40cd82eda78a215a11bc09505ca0b4447c80e503962494238826304d608d411b83bb01ae03441d9802905da187404a82e504d60eec06d80e5000e072c49281e5125e371c0cc885f08650eee04a82e5135604f21c5c0d10051051606d801c81cb0e2c0da8145023a0ebc0728390828b45542e28319071606d404a83a11b820b4442b8145020e03a4857839087170f4c7dd40ff81fe142218ad3ef10ad0af63148292845f07642b041cb83ca14dc18a81a9045e0c640f280070396297407c87070db2215c8c38b6d032a056415e81c0862b08bc18c80070396297481a81e4845f07941178073035108be0f283e9000e072c52e81e51c56209c40b8563045e0c540ca81c1000e072c52e81e505ca02940da930b134e23e20e0c581012e070218ac1e5000e072c52e82e502b20eec0d483e501b620d41c586d107aa0c521ddc56307750f960f283e507d303e442b43e582b2001c0e58a5d03ca06d482f80970b020f941f3c19522050f960ac81e51016))))) (q (q (q (ReplayFast.packedGroup 6 0x26e06e822300f2006c15481610eae250c127809a81bb0a141218067003601e42e582a9079e044c39582d9070236842d381dd03b60e6c0c0802903b208b40a482af09120b9c12b87550eae03720a4c00704a61d5c927814882a7052c0c041138156009a06ec7590752008c427865b0d52188a055c38d004501e60898285014a1b242e582a9005602ac2a68551040a084437d8e8100f220b406e84a10b4e0734101837521d9037605281130156081474080790a9a1cfc1928af88157029439f8113050a00ac06e807902a611f4055870b15f24cc4849870f0d920dd437d82030eb1054e0c7802b014a1b2406e8079105a044c2e582a90942116c0ef8153205e0754915834b0126099c1128a9c83bf0aa42e5818f0942116c2cf80dd056601e40528113050a077c2ad8ec10b4e167c1ba8e0b21d9077e1e785610e1e4f6c37180230c3a0b9c12d8f2083ab0f3c0a988592455063e05281130d9209dc11440dd822602942e582a901ba063c25082771d01063e06e8155014a18ac08986c90b960f3c23c845b08ba18140e78e8100c6476c29a885927b505562e582a90b3e0f8425040dd814a1cfc089802b08fa02ac3858e808157037406a83cf0b46055491588c50e1e02aa089c0a50eb6172c154802b079e08dc0c785a30b4e0554748922b03be0df41bb80790736201442c82350e1e044c2b0824f081a08cc157418f8e4a063c23c870b014a18a489e418f846e02943ad84cb0b96063c29a88fb27b61c2c0488262831f08dc05286c90b960aa4123817f1dbe4f6c0c781f103aa1c3c25080790b3e11641ba8e0b0eb10a061ba8f16848f008c052875b055200ac3b588ad1d02195c54e82470ee22be4153826f85a20aca123cba7060e2f2211bc0a50d921d6c26585cb0a9a1cfc11b86fb0af6091c0aa8f930ee2098e22986d10cae1c6442d886510063cc4124825f8c463c140d3424987fe3b8a123c0a50da2132c748922b0cae4ec438c86a3102508de052875b0e7e15442a686c9005617a42f5862b00f220b411b815506fa3a4211bc5cb0ee207343578375168508ce15380da845f32fc66c83071b1d08a631486fa844f476c8d780bc84370d7c1b882b6841f035c11341ff88b2408434a849b008e0a4a0f2c5e50b32041c261855d1511072e7d88026837f179400084f1094d06d62cc90ac8367065c11741a987fa0b9a087cc1f0d6e307206ccdad06d237da020c363135500c608e875c803f007c0d4803100823cdc058c62706360a72020c0b1003e347401880d9027a0abc53789430442095c5d88c2d1a3619843ae873700821d1c0879213054e17cc31e83831685043e13f810e80831cdc0528041069a043e3f38d1481631d6c00f8d1d035200c4058894304ae3442058c3051e69007e0d4803101b204f419084b7036a189c187821d043e0a740e5801f094e06cc0a3401f8eae06fc0b084b703ca02c400f810e8163424c25b82f700521b3405680b108f616ac91485c5028d0796849801900da01a4178808926a9072e09e8627061e0a7410f821d096e0d4415385e305521d5c2df81bf8e9e1d4c19f87c9070d06d606c813d096e00c41578a6f248a087c9278757068d06a601882411a21064e243834e8063036409e8a030566286405780311e8601ac4d588fd068500c609e8a1901b209942da8d1d19e218dc66f82b304c6193c33d8a0317fa132c36088530fbe00c43d88ea11ff608ca018c0311d7a0bf468f8a5f1a1d043e8ce810e82770c2c0a78d2c825b026400e40098c4a0a32000cd17000204b477640018002002468281a90276091c0c941a9801234141248193856a33da096c0010012341415c8cf70492091c09d4001836a002409680010556125450c400183fe0002096c1b5001204b415580011a0a092467b82b505723bb2096c0010882300c0f2861f001206d41408ce71a0a04b41528c35014609240188cf70f621ed415c84a30fa2354c114836720cd04b600084411806079430f8009036a0a046738a19006201341fd87b5069e148435087d1108608943ae87370e8a0e9c6aa81930c2e1b9410786c305d5000668b81b519ce353c30780090502341432b8001017a30d431280a3006e072c0f2821b0f621ed425187d104520d9c096917b0046419c5f78d53048a06fa096c0091a0a06d414080bd186a028c6738d4f0c1e00dc10d87b109461ed43e882290326083c42181a9040a14840da8ce71a9e183c39b82c10e8a04b46aa81cf0dca1b0c302422984de0e9c32f87370d31072e00081b5001202f46a78657003612440e540019a9e195c00481b50002006c24981cb81f61d72000c009036a0a041528d511a9e1ac46a981cb009a3a8c0f290670d4200240da828119ce34141b392fb000107960da8ce706120c1c6aa8671195d00061d387cf0f9a1ecc251800107d5072e00481b50502339c68286291aaa1ce418487571a7a0d9c1d387cf0f9a1ecc25184d50003000418641bf857233da0dacd33049e345a09dcd4f180604ec6a34009837e06d44f680090532345a004c1b519ce06fc61a8d510cca06d467381bf0566072c6018c3503ca32046a8861313da2ef43d887b50f723a843e8876d001208a40138ec1248a409c6a985eb0bf6197c35881271a9e252c1248cf71daa0cb41db8d3d078e2a8c90a874704ba0044028833b0c9508a639b89ed19ce) (ReplayFast.packedGroup 6 0x35dc2e588ad04ee0f8c295828c80c70294012801d005a00bc6bb85cb05520f3c031892d04ee422a031c2a9004a00b4017895b0046172c015876b1d021abc810875705360e04043402f805a007401285cb055200ac1e7804b062e0bbc810850b08b606d4314802f049e0a5411f8063115a3a04357820b004e03646d586b301cd018e18b82770cae13c46ff402f8552009402582ef036a0c5c016801d004600bc45682770666195c2788d85060e335a017c01b0552009402582ef036a1b4422e845b04fa142c2b983170c5226041c283a90b96408403686af0176008a016c01d004600942e582a9079e00bc025825304ba0c5c177850b0036187c2cf845b08ba06d413e802d044a09dc126898111320c0c36381531db500b62788a9f005900be01282a900f2095c031863b005d018e011807904ae022c661802b0442009415480d30602172c1e783890fde018c3b58181029a3e74357802e811700ac03c8221003a00941e7808b09e208941c480631d01022e03c8257004a371a03cc2a900560c0400e8023004a172c159807901aa13c40d68bdd152a35b430e86c903aa0c1c90986fb22ea14ac6634079805603542e582a9035a187451386d10602193c0118025079e08943f780630ed61bec2f689810d8e01e476d815310f221641b0830280f305441d4806d9ce61c62031c5cb055224b408a908a809700ac045402f9b96012c6e3401d804a0aa401580db003a0b44159825504b2398200ec0250056036c00e802b05a100960178023014a1b44012826d00f2132c2e582a900561cfc031829705a2026c3ad806d050a027406e811302b61a8c08b83a90e32216c3df884f11c2188a08bc285004a172c3ac85510abe155c4208117038e42640888798822f00942e582a904f2024c1b884a103223b02089c0230c9e1ac46bf8203205619cc3ab8a2704ce21040498371032209f206ecd7d05fa37d204ec0a5013600ac0128063052e0b4403c86d1004600bc3ad806d050a132c154846704ba096c04e80bb1cce22b413b852b01e502ee05d85910d620bf469540bb99da1ac4675409d8e32218c42686c10d7e1984674802b0e6e184c1df86891d1e2522031c063013700bc01180791951018e2e580a5005e0aa4159802b0602035423e873f004600941e7939b0b5628d49b986e70dda14ac0ba8a910056021c00a840f00c5021e1c6802680db172c15482a7153e44b2017c0a50da201b412186570e320094036802b053605542e580a50e7e21041e984cb0da20a5412183b9010e026c3158079079e04f404e802f05063b04551872e805f0f3c052802500560a6c315806d0486021c26586d1052a0f4c1dc809b013a04f407488651e62216c40181550b961cfc420821f00f20aa491e811713ce15ec01790d5094202ec229893720de44cc311409d8b960aa486e86e3153e50da04dc6570ae2172c154871910b6218c43288031cde3cc412f83ff08460f5425084530491021e036824304b209547b8406d814a026c12a825905520094015829b0b9601b4250845b08b2169c87b821f02aa18ac14a802300f2021c06e80670cae027484c8148810f0f3c043802925a205bc45686fb1da61b1c0dd40dd879e0a9c1048371046208b4371817b0ac200a40a583e281370094015829b052a007a036c025004601e4036802b05360a5400f825502bd01b623c802b004a0a6c0aa80a50b962a7c75c82110456052c0a6874c805f16042bd8292804b02943ad801b013618ac012802b043e0a4c089802f00f20aa401180dd02fe05840af825700d9044e08985cb0552063a06ec01b0c56009445686fb0d8e289c06e802f0056006c10f83cf0b961fbc43c8113013601e41549213054e2be42b0905d081a1d6438b89f7118a0d740eb83c682f7008c0bf8cc281bb0aa42e5801b0136009406e862b0056087c1498113079e22b43f785e302f60a840c7c4a108b20a9a0bdc0250136153403c82a9055e2be40118a350cae32c417f8d2681bb18ac4569212804b006c03c8025014a14ac01180dd04ae057a06ec025014a008c03c852b0036057c12780dc82bf348417f8caa81bb0aa40b0806d8eae250a012c0a50b96026c03c802b079e03740bd80d5091214d4012873f079e05d400d8519047224b40d981b6804b01b400d80dd00560f3c03c809b0b9605ec06a84890a6a05d4043873f0226132c012892d02be1a8c858884b16d501b628c80dd00560f3c03c809b0552172c113817b01aa122429a8175032e044c036818f1136473c927418f8b96006c06e83cf00f2026c0bd802f00560354244853502ea01ac39f818f125a06ce3a9815e831f190c79b417b80360aa4157824f04a2094c32b82a90b96089c39f81c7032e06540cc89f706ae0f1c6fe40dd80360aa42e58113013601e401180dd0a6a1224157824f04a6195c0a4ccd105fe37ca089c2a90056036c16882ae81bb0aa42e5822726e6420c84c809b0036037429886570226144415788fb049e094c0888c9b182e046c6304113803601e40178da1234e009a06ec01b055200ac12882af01b6426404e409b80f2026c102827712161b9c00d862b0b960f8c15482270a320374102827712161cfc00d85cb07c61464154802b079e0dc40b780f3125a057c22d8753094206cc46240f3839e089417340dd879e05ec9b9816102960d143aa80f30c09)) (q (ReplayFast.packedGroup 6 0x339402d86350c261ac4065807f0d4a350c3da832d031a1f442ba87070eba0d8439b82fb074e213c88093a316fe0d8c46b86d106ca491480181fa80d700d402483a900d600941e491010faa1f6446b87c7102e1e6c1e283c311b2009c0c6838d0046472481692e701d901ae1d4884f0069007e331818b01a60ea40b4401397222df408d8b9a80230174108827904fe00d424380b300220a1c03585190182004c1158a25003e0a647298755113501ae05688088023121c980862500920044011830b13b21d1437e40118a2a030402e8279006a121c980801f053203340088013016608ac10884cb00920f541de83290eba3edc3928749010a2aa48b5856100d62d0c0fa84c908a61cdc1e4884f0fae027420887d31caa11ba035c15b0eae033a009c05d0166121c3128035045609e410880490182007c14c806b019a4c04006800f002600441a1811313b20c2c01186e325620ef40d285610a3a1fc4095406b84fe08ac13c8211050e01bc312851500d501be243875d0a3219c429780b502ee05c431282c1022e2024133923b0dc61584037834b0349045e16086710c4a0914056831102c23d0437187570c9a0baa05ac023027634b487480b52229030605984870c4a00d402e827f045609e41088049009a00f415285190181044e33393d6815b18942ff83cf0d323d741ac921503163d3c1b94019815a00640eb8342818309941358e0910720b3400b846126c102ce24381470069013e3129228806b0174121827f045609e4108804905a24774132826b009e18a433880b31d46146429680c10eba1bc439f82cd06c2070487080348183145402740b3809a1454159404f80ba09e4024827f05a20994059926501820ca4027800d0022013450c837f1d7e4562027c04901660304194805d04f209fc168826b0436099411d8211009e04f4089862507f601ae79d92150eb9013e704806b14320acc02780af05d24caa060c0b300ba09e413f804905a2099402880c11c1201ac50c82b3009e05c406640c180ba09e4024827f05a209ac059831124ca086c13291dd0476090c09e80d102ce01443ae8f410e4a045c3858fab0181045e0a683f1005208e40a040c180a216ac385921524124c12059c05d04f2012413f82d104d6099411d82430456008c05980c10615044e0bd82aa8183008c696804d27363b2c05ac915037102ce50c82b3027a36743128e77247a01ac1658f150e56076c11e870b0bea45ec140816a80ef2664195802280bb02d4059807700ba03041a7828f0bd609f43ae872b0589030602e8077022d017632b8077099601241ea805d0362044c36890df104e1d7400d922305a21064060802480bb013403b8049069a09bc03b836d008e013405a805d0092189414c866d054605bc09e85190b9212dc1c187450b923cec2a88b42816b15c405984cb00920f5405a804d017a19ec32b86c110a2212c3fc88171fe102d609282ab017a04e42448838816701dc024800f024a058c06880bd016a02cc3ae81170e4a1c2c1474163801e01dc1a681178eba045c052405d80ba01dc54f811280bb058c02e8051024a01dc024828f0a320d3406880bd217a21020b1c051090a14bc147405d953e0144092805d1c8a01dc3ae405d80920144092807700ba0d3424480bd041a09f472185eb0cea0a4c28c82a71f3a05349df802911624c1a0afc049036201ea02ec051024a012402e848902720d3c92882aa80bb01440928a9f00ee012405e820d04fa17ac2f985fb00ba1d72092c6250325045e31482bd069e1bc400d40778eb601da03dc2b3055601340b1407786320f5403b848709120f4c27b8049017a01ec39d873909960f5432b921f1e9a212c35f86a30726009c1388273276206bc0d1802f1cea11941f682ac80f7195c26586c110a21fe408b807500f60e740af802303c20d7c927809b193901de0bf82d100ee0134265804907aa0494368818f017a19ec32b921f0ee5063e31486d100a2003c18c83d502a6487c3ff884b10e22dac45e86a30726009c4bc827303860ab473a85ee824b01dc02884cb00924e3c3b181250046195c117412580a20c6447a83bd0ae2195c0cb8685058e3f743838a2c80ef0c6402483d5069e0a3c2f585f10c4a18a428c85c10aee3cec0ac818f017a0e741c98023004e05dc138819106a209ec0cb868504e209ec2658077037a0ec409283831a810496092858b0d3d04961388a8a80ef01ec03b87a90fb21e1c42581ed1ff6049482b86dd01d22cda0cbc425238e070a0c8c2d102fd063e14785c10a3205fc09c88391c420c641c981818e62009a0bfc049036205bc312861f05660aac02680a910720ebc09b826502f740ac4a1416f869e0134165415f835e069a0adc4b7028d012610e804902ab0c640a9c39d0045012600d80488297166c01341498786009a094c283004d0426084875c81ff005c07f4117884e14f421541159bca1ce46f44113814a1d72073c4f309be188a06ec3c1004d03661e9875c800f001c92a40d3800e10a2064c007019102ee0039160813b001c510409b800e12b2045c007059d01e6003829080c7001c8b6402f800e29d2016c00714f5009600389c480370094154802b079e0074016802f12b635dc052807900c6006c15981e31cce0354094875b04ea2c5c1a184bd04c901e61548025005a00bc4ad8645003a) (ReplayFast.packedGroup 6 0x39e008842481ab004414540bd81c6004405281c30022051c0a291010bdd0296000804f8022035427580a51412132c27984f1079a104407084a7037e16742e283190db237042b383930bde02f402780f70385035600884eb099613cc2088023037e17141ce8318814b004426584f309d61a84208406d80ee0442034c0712085019e008804d051e0d3c314938e8097169c009404180223ab201ac041018d00766e0869e8023007400884f10069004600883350eb900d601a800080230aa401a85cb0022012c810801d0eb6019a00dc4a70519004600880e700d218f431d873f0da2193c3f0806c802300ac01a82a9002203542e5801b043a06b2034c0e7005600d4154801101aa172c07e8069035a18841c44069806a007405280e700d2484c0bc80670b9603ea052c0fd003600ac05240e7855203f400d802b006a256c07380a5814a221410e81d281cf1d6c154803512b61ab401a801d00cf039c0004035806a019c3ae410183b20b9a078cdc10db9019e3ad80670072006c24780d5043a123402581ad00d21ba408682fb01fa1cdc0a0801d08ce053415386570fe203c40808d731ade35c433092130c22049c2f9883f01122aca080c619042e1ed43dc87d10eda04046f283a7242617cc20141018d12197c04483a681e3375c6b58dd90202184c078414d803600e410e806700960bec033848f007205042338cdf1a36345430989a4828300e40064027a63a009a09dc3630b0504e61098026826b0d8c554412d86c6078a095c2e9004d04964f8802682432b8c0134015802a009a08fc36322d5046e7578026822f244c01341139152009a05bc0b7004d04461ec802681db326401340db86c6314206ccfb7004d034e0e88026819f4a7c01340cda526009a060c805004d02f688c8026816b14cc01340b39f4e009a053cef5004d028e0ee8026811f076c013408986c609f2043c385004d02161ba802680ef0b7c01340698dde006a033c0350eba00e400682a91fee144446a8771006a007415385cb094243dc00d821d017a3b040338f5f263a01a408840678072003400e8467249e026c6398ae518fd00d603384f7003a1d6c18c8dc1035e07e4232401d806a00ac00e82a901b60b4410e82b2806b036401a406f84d240ac38b403580d600d201ecf25004d00d601a81f9007a02143ae4035807a01bc03b8035010e031c0478089004d023e19080110d2a1a3c371873121da023c0a880a312320a741c340a39432028c132826b205612f419b9042811f1cc4489832100221a5434786e321da012450c80a304ca09ac8158647097a0dec82190a7011e0e5c1f784aa814718ec9094089810a0d8c4d583630111021e01e803500ee02140438a19009224644958387011308742df4087807a021401a875d0286170c037803d015e1a840ff924c806b00f4042803480ef00f4042875700ed021601582a9002101de3a8806f0cae00f43ae85c3010e021422c904d09361554205862500ee484c50c8c570091021e157849f0021021618c83a10eba170c01e80851432012424d845d010d021634a875d0b861d4401e808514a2021e090924d02850216037803d08fe01dc28c8293008e49ac063407786f207aa037c03d025a01ae01c82d080bb09cc013403d81b600e6015803587420c62008c0110939004e20681050985004602482b2801b0174008871500ce004c00680390eb60c646e0803d0d0a17bc2f08034809f0ec404281c2807b34dc1ce85e10eae008c01a8d4106b202b201cc05d002209fc009800d023a1c5403385e1007100ee2128c49034d00e601a924f013628f201ac75b0a820c641c98026801b01740088067001a1d6c027400d80221d6c312801300ba004403393330d3219a400685e10b55006647e8026801b189402e801100ce1a6432f931f063200ec14c82a50026047438a827f045609e41088049001a0a1c01a924f003207cc0ed816105f2022409a40358726009c0ed809b19062fe463b8c2118e6032c0518ec2801b01740088067265a0c6401d8299023a1c5498080cd001a003c088839d0726008c01389f103b608f404d88e680270174008811d0e2a156428c85a300260334006800f022207dc04d8b96802700d418c801100ba168c28e8519023a1c54033827f04f2012452182031d4600f437a800d001e02f408f8399022240ac30786510026247c01c87570d4a0ec45dc403b80ba004408e8067042201240af80350c4a0b2c02683fb1072029c2e08e9c806b1d6c008c05d006a004413c82110ece01ac03788d7032a440c01d802280df09e41088767272e2362035c27904221d9c42783a915523bd4056403b91b24e5c46b8fb1010d0046008806f00d634ba008c011075a009a008c05d04f209fc024806f04ce00d400883a900ee02b411a8809045608449d887310076244c072804d0f3102b61da83b10db901de1d4822b042202145548e312346156470480bd068e0144143824d00ee3c84258802306461734843408587523c7c0d085a31f8101be01a804900ba09e413f801102be01ac03780850996007c115821107620ed41d68027015a1a7c36e873106b24ec4489802303d20594479886b050e0392056c011006a057c02e8e31233a067c8d1855f1e7e1d3c26c824d11510216012910107620eb446b88d900ff3c54013406f848a33d46008d411a7e))) (q (q (ReplayFast.packedGroup 6 0x19b414c80210c9e00dc0028007008a303400586250196000c07e87b50f6e1cdc3e8877900fa00d40dd83a700a2005a003c1790016027c003400b8c1e0322003c1790532003468a80a10006193c0bc8299000a001c20f8bfc800f05e4058866d053208ec9d28bfb04ca40ac91e8089003100160bc829f01620a64021860f02f2014c0108179053219b400f803d0c1e31e401b8179053e02c414c820d026202bc6f1830909aa001c3d88003000a1f0c00540438e8a06b2005c0610016331c0218029029e36ec362813b05b900f66e9813119210086010803d02f20a64336804d003e3452026c03d02f20a7c058866d05321ad4265864f008a189407e804f018e013462d8d731826022c0018340809b02c40bc8299041a09941358647219e1d4c3a28337071d00f602786b7007a015460880211bae00ac02482b3009a02a46b884cb1202193c106834104ca09ac02b8059208600a464b812d154e1d5c19b80a3010d015601086b7007a375c265805509da048c27186a102e101560278098807b013c01e40538142032201ec2d100571adc35a802b007a0cc46ad403d809e1adc35a80210056132c327803d025e2534087897d0e4638442368421018a064a01ec03d0055011e08c8192807b132c09f825112ad00ae01086b7099624046eb894d12420acc316805301be013c0dd80988043013c20d84cb0c9e0f5404c8394803f008431280fc8023007c00880e2802f005c18383090e8a332a00bc74523090046008801f0726072c1ce8023016a02b401c821d06be0074342873709d600ac38383c91a6e1f543ec87db02b63a1440b884d1eb6233436083710c9e017c02a8809013608f49f38017021621aa015c011003e0e4c0e5839d004602d4056801d0b7a1a1427586dd01de31240d1805f0d82211c42488511d0a3c3c3c590fd03de44bc2c9818500ea1cf440f86d914590076015817f00760074008839d272e008c05a81b0805700740e58010803b0e4c01d401b8c4a4ccc08680c48023006c0c5809d0c9e013c00f80390cae129c3ad8319003a00ac0a481810252045c008871501c203ac116809301ca044c0de812b076237ea00dc0a70632054c18c801b0d0a061c0ce803d03620634383818302fe0e4c09482d516fd00f618c86850726440403b812902fd006e18c801b06b234dc688815f0726037401e401b86320e4c18c801f013a195c253801b008e17047a740478e0e007c04e8657094e193c0278039008e00046e0800d0e2a21ac2328513226223342e8807510b606a406140478e0e04a416a889080370c6404e801f0cae129c3278039036203c40478a2d1eee05640c08149024231240d1871501c2006c0758047045a044a047c31901e2027400f8657094e013c01c80b70b82023c0b18d37062604a205bd28f001a000204ec04f003e00e4015809d014e0c642ba8153016e1b047ee884b0e0e205c8b2871902b21b4436c8125271e28b205bc6850e721c6443387df22023fec0bf80ed0361029e3ad801e813b007c3ad804f01ce0c6434286c110a61f7c0158181073a008c00e81391ff606f2015c01f0726038a013d23f1052213441388170ada1afc445871c803f00ac27980390002051c0db800d01c2007c2c08027032a0dc4881809d21760b9c011825d04ae163a013c02b09e600040db801f0b020dc43b380a6803f009c01c802b09e6000400681b7028e15b491f80a70eba2094417870f0e6e39543ef803b0b62007c1e483a916861aac35680bd22020eb4079886b02ca02dc01140f3840a24b448540bd876a1a7a053c0ad109d009e01584f30002051c0138145026a213a015c0a711b200ac3ae40a7814e013c0008145028d029e02788d700024e5c88081b711b2009404ec58106e21d9a015c7370056029c9cb88d68057248c3ea8e852062235c3ec879b102e1f5c72a87c707561c1c39b803b00560274012916f1c4a22447168451004502761d587071eb61cdc0ca858106e202f40e2835f00462e7416b8721013902f60ac80bd005a036e7ae80aa817b1c1c7ad83710b020cb401585b7071a159c919852700463fac36883d506be087432780f30672036c133811f0e122bda053c5371ff61f643cd80bd02b238940a4875b014e009205ec5371ff61f6440b87d50f8e0ec4383802b017a15d49d1889126da1b4416a88f7004502f63838f5b02521d6c16a8025065e06542c0837121220714368835f013a2e7401140278002051c01384b7003100ee01d853701c605c201dc31900761d6c0b8403b83620c6405e804f01ce024407d81771052213401d80b50312008c351846b1efa05640e4403b8baa013c048817710522134417878d10461efc742816700560e34011835b075a2c040bf80bf043a06ac06a4011802200ea03dc01100f505be008816e837700441a741b780220d320dac01106d9051e0088146830f00440c3419d80220672091c011024506ce00883dc8043004401041b18022070a0d7c011258d06b60088584834b0044165419f80220afa0cbc01106d5064e00884d083230044518418f80222a120bfc0110bdd05e600882da82ef004425f4171802210420b5c0112755059e008886c82c7004474e416180224d920afc01126b1056e008932c82a300448e1414d80220d220a0c0110c71049e0089322821b004491440fd80221a6207dc0111411) (ReplayFast.packedGroup 6 0x8a017c005002200b40c980ab1eba00bc46b84cf10d500be00880970b020f9a016c23b00290026004800b03ce00b405d8623279200ea016c6b900390026005804b0022005411d8009007215ec00684cb076a00bc71d802c805f00e400882d1005e3452004c039002a00342658011047600141da801100121fcc3fd8e550fbe38ec7fd88d9012202549d6802d02b20102004c5710cae0ed471d8353000a00e432b801101220664387802d005e00241fe82d11cc9012e00880150476002c8ab8024800b001418c40098aca0022024c9390011011e03c8008808b13340044043a16e0022020d2a3001100fe2708008807b31d4004403ba5e2002201bce97001100d67f380088063417c004402f87ae0022010c5b10011006e2718008802b004400a40198b9215ec1718008802b002400c802100d604642cc81330286006c00a4021820e002c01740158042235c01c80d701a200540cd86630052012c4e84021801200640028021094e24ec18c402f832e0002010c00103ce065a00fc10522ed007645d80088037002427380008033138c000401781d600341734015820e00542d383af201a079200ac3af020e428c0f2400f836a0002004c005007600240b3800f01ce06540038017020600542bd817507b500560048017020e0354354800b0326003c073801501d206c40ca817101f605ac899836f104e025c40b801a802f002400a81b1001e039c0ca800b02e2059c8f885a7003203ec00b8827102e007429f808d00350076040801b973a2304011858122050066004800f01ce0654066800501b60c6200ac00f002a039a00bc17101f605ac89985d70996011a00ac03906ba0b44688400f8012002c0b88073036206841e2800f02d20eb403f401381a601ba007c4cb003e064c08391b7023100260048171001700140714009801205fc2ea81970d723c12004c00902fe039c0d8800b02da03ea005c00501220c62004c0f902fd00161d0801105a21cdc0028d10800f003c0ca80fe800b002412e875d0032002c0028007251d001618c800b000a1a1407d801b073a008c1ac835f002d001600d8319000a0e4c0c0839d0046002c15582b301520064008820f031e002432780150d461d5c31d8e6702360ebc0148ded0d76004c36c885300da32ec5164015800a006418c801100120e74011820f035e002c00a86071bda375c6f58d710da60f2c100815d007d005618c8005072606240c0839d0046002c06780190556017415980a90022002410781af031e005415686e3146618fc0428329211237b46eb8dbf03721b641e58207138628b40c1886a8037095c00440198012001412b825d12a5002601c80190012001418c800b001a007400d800b0632001408a80198eba00240028319001600e4024800d00560aac03d895b0042278439c8d870612008c1ac8657003100ae00882d0803f138c2768170803b24fc70b40178ace1b640d880e7230e40540ac885b06521f1c07a4009800a004418c83a105a2002c00f8657022900160028179002e08740114005800a18940bc800d001200740b780a505a100160158319000a1b6c011835f06b21b64005875d251e28b44e1871b20e100ae00486570039007e04c8031072900760ad81790632004416880350eb9006e02782d0802f0c6436d80048013058433380170282049c0bc80110632056c30d866d0cd6484c00286db0dae098412580090da6197c00e8d731826006c6cb401d887a007410a8d60803b1ec435486a702fa207200dc05b0431002611d80c4800b001400480178c36095c12e81a480130044002817900160b440048003033e286433382410c0100260bc82d1001637a2002c75d000a007400b4005803e21240ad800b000a138c015801b001100ae05c867b09c611dc0bc800d251e00441d78869005d002600586571c2d001601584a702f20a7c093815b00160014808810d01c21c540044035894e00441ce811d0132008c075826524ca076411e40058c020aec19e8065047a01c400281008057007c42e88b8803f049c0a08179053e02e478787d30cf60c64005802b002e0e7c01a84cb09c60f5404c839502c2074c1258600802f049c0ad800b002e195c6f4801b8c36484a00bc00b02f2035c00b8141024e35d45728dda802f049c0bc800d0082006c31280d5021a1aa46f7400b8da2002c327861d06321c6442e87d31e1e005c12b81ad017200ac00f867b02f205440a6815b053e0c7c189835906be484c1c982050296036429a83d5006a05fc0d892e901cd00d62de8474805700742758685073d007e00b800b04ae254c0d6861d01ae007c90981bb207e43e42ec875c803f007c08486f8803f005c0058257035a035c11282ab015209840c78319063e0c4c3ae861d023a129c00f86eb03660e4c2ae81d9005203040ab401f8726005200bc25d00170c640a98039002e0534005875c802f005c008831d00720b44155801f026e09943ae83af02f5007e3ae831d00220c6400b835900720b444ad81d3031e035c0688313063e006403385d9207e0e4c3578181003e020c01487570235007e4ad826520861d5c088923680330264253826500d203aa00bc01102aa0c740d682d102f2311c615875d0056195c08e89ec80171764003c00d0d41001600680ea800705e414c80030162337a001c179053205cc0bc829f0162)) (q (ReplayFast.packedGroup 4 0x3fb41e88003002a12dc05f80ab0165000e00380050e4a3fb435180090aea188c0078657000e00142ba80090e4a3fb43518623001e0f441e2806b1402006433d800305d600f406c864701d20eb425d4019800a001c01c806b078a15d400487251fda1a8c311800f0c9e004e04c80190166036409481170206004a00cc039025a0874055400f8d7e211c4258803102e3fbc01b4009899600540c94007800e0024008869f001600940238021001e00b40d380190bba208c401877700750066003800b004a011c26381bc801f001c0058025170a20a44268827102e15ac004869f0cae3fac0de8b4b0d460122003c0090016001400381cb11ae003c5c2856b104e205c32b8feb0dba02444358031007e23240ac86d100460d6c03b8326801f001c0e588d7032200442c080970072004401684650042177441188291006213435486bf0086193c1fe8016800f00bc00c800f000e01143114007807200440ca800f0cc6001c083819b03fa47c42d382d10072198c0088095027a035c0148757003d003e0ca8011001e041c88591f1033607f42d3801b00722e1441388170ad6004404a86571fd604f406b87570022007c26480630a9e1d9a00dc0390055003e00d800e8033001401788d7170a209c020801910d5010601c803f0da200c40ac89a71192) (q (ReplayFast.packedGroup 3 0x15442ad8016801b001c01c800902d20ea401386570ca6007441188030042010c2a384011c463e6410c8023043a337a002c007000600240b483a9004e195c016801d104e205c4118803004200041d2902d0e0215140d18b430d4600da001c007000215d446c83b1000e00e4383818d07923ee407b87d526da056436887c70dfe008a000c039000e01ac004832d000600040068d111a2a0d640118035071a03740c486a3000a1afc0138853278e235a002c0391a22195c04c83df17fa337c01987bb048233c2001c005000e00e43928fed0d460f1403580090aea000c01091d30bb619ec3278657005a004a001c0050e4a) (ReplayFast.packedGroup 1 0x2c0088007000201ac004800302d20ea4013864f0cae00b404c80050e26003c5a186a3001a01cc0d1400f8072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31466 : (runProg 6 (evenMask 217) (s31466,get4 s31466 0) p31466).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h32 h56 h60 h64 h78 h80 h84 h87 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u56 (R u32 (R u23 Z1210 23) 32) 56)
  have u94 := (R u30 Z1519 30)
  have u96 := (R u32 Z1625 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31466 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5010,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1802 43),(R (R Z6771 u16 16) u80 80),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2518 113),(R Z7755 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z172,Z4032,Z172,Z172⟩,⟨(R u30 Z1100 30),Z5209,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1976,(R (R Z7062 u16 16) u80 80),Z1976,Z1976⟩,(R u56 Z2745 56)⟩,⟨⟨Z330,Z4326,Z330,Z330⟩,⟨(R u30 Z1314 30),Z5589,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2086,(R (R Z7324 u16 16) u80 80),Z2086,Z2086⟩,Z2999⟩,⟨⟨(R Z510 u78 78),Z4779,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1513 u94 94),Z6022,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2277 107),(R Z7451 u28 28),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z922 84),(R Z5067 u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1856,(R (R Z6885 u16 16) u80 80),Z1856,Z1856⟩,(R u113 Z2552 113)⟩,⟨⟨(R u1 Z195 1),(R Z4145 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1133,Z5250,Z1133,Z1133⟩,⟨Z1994,(R (R Z7173 u16 16) u80 80),Z1994,Z1994⟩,(R Z2786 u120 120)⟩,⟨⟨Z366,Z4472,Z366,Z366⟩,⟨Z1353,Z5632,Z1353,Z1353⟩,⟨Z2155,(R (R (R Z7343 u16 16) u28 28) u80 80),Z2155,Z2155⟩,(R u45 Z3113 45)⟩,⟨⟨(R u107 Z557 107),Z4851,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u32 (R u30 Z1534 30) 32),Z6174,(R u32 (R u30 Z1534 30) 32),(R u32 (R u30 Z1534 30) 32)⟩,⟨(R u109 Z2323 109),(R Z7573 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3816,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1017 84),(R Z5120 u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1879,(R Z6934 u24 24),Z1879,Z1879⟩,(R u113 Z2605 113)⟩,⟨⟨Z260,(R Z4169 u78 78),Z260,Z260⟩,⟨(R u23 Z1166 23),Z5301,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R Z2043 u111 111),Z7200,(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,⟨⟨Z402,Z4548,Z402,Z402⟩,⟨Z1394,Z5685,Z1394,Z1394⟩,⟨(R u43 Z2214 43),(R (R Z7373 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u128 Z3186 128)⟩,⟨⟨(R Z613 u80 80),(R Z4914 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u127 Z1611 127),(R (R Z6278 u16 16) u80 80),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u109 Z2356 109),(R Z7640 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1035 84),(R Z5146 u78 78),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u109 Z1931 109),(R Z6996 u28 28),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u49 Z2682 49)⟩,⟨⟨(R Z295 u78 78),Z4210,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1283,Z5459,Z1283,Z1283⟩,⟨Z2060,(R (R Z7296 u16 16) u80 80),Z2060,Z2060⟩,Z2963⟩,⟨⟨Z472,Z4749,Z472,Z472⟩,⟨(R (R Z1462 u96 96) u124 124),Z5736,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7399 u24 24),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3319⟩,⟨⟨(R Z665 u78 78),Z4979,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1756,(R Z6478 u24 24),Z1756,Z1756⟩,⟨(R u128 Z2475 128),(R Z7675 u24 24),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3686,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5030,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1819 107),(R (R Z6819 u24 24) u28 28),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2523 49),Z7805,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z176,Z4078,Z176,Z176⟩,⟨(R u30 Z1104 30),Z5216,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1982,Z7076,Z1982,Z1982⟩,Z2759⟩,⟨⟨Z341,Z4362,Z341,Z341⟩,⟨(R u30 Z1325 30),Z5596,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R Z2096 u120 120),(R (R Z7328 u16 16) u80 80),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R u43 Z519 43),Z4811,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1517 u94 94),Z6042,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2304 45),Z7476,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z927,(R Z5090 u78 78),Z927,Z927⟩,⟨Z1862,(R (R Z6918 u16 16) u80 80),Z1862,Z1862⟩,(R u113 Z2556 113)⟩,⟨⟨(R u65 Z226 65),(R Z4156 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1142 u94 94),Z5259,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2017,(R (R Z7177 u16 16) u80 80),Z2017,Z2017⟩,(R u56 (R u23 Z2797 23) 56)⟩,⟨⟨Z380,Z4490,Z380,Z380⟩,⟨(R Z1358 u94 94),Z5645,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2178,(R (R Z7349 u16 16) u80 80),Z2178,Z2178⟩,(R u109 Z3139 109)⟩,⟨⟨Z567,Z4857,Z567,Z567⟩,⟨Z1572,Z6218,Z1572,Z1572⟩,⟨(R u109 Z2327 109),(R Z7591 u28 28),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3827,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1022 84),(R Z5127 u78 78),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1885,Z6942,Z1885,Z1885⟩,(R u113 Z2616 113)⟩,⟨⟨Z268,(R Z4181 u78 78),Z268,Z268⟩,⟨(R (R u23 Z1170 23) u24 24),Z5434,(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨(R Z2048 u111 111),(R Z7233 u24 24),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u1 Z414 1),Z4628,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1399,Z5693,Z1399,Z1399⟩,⟨(R u43 Z2224 43),(R (R Z7378 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u128 Z3198 128)⟩,⟨⟨(R Z617 u80 80),Z4922,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R u32 (R (R (R Z1650 u16 16) u24 24) u28 28) 32) u64 64),Z6330,(R (R u32 (R (R (R Z1650 u16 16) u24 24) u28 28) 32) u64 64),(R (R u32 (R (R (R Z1650 u16 16) u24 24) u28 28) 32) u64 64)⟩,⟨(R u109 Z2361 109),(R (R Z7647 u24 24) u28 28),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1040 84),(R Z5160 u78 78),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1956,Z7022,Z1956,Z1956⟩,(R u113 Z2712 113)⟩,⟨⟨Z300,Z4228,Z300,Z300⟩,⟨Z1292,Z5475,Z1292,Z1292⟩,⟨Z2064,(R (R Z7302 u16 16) u80 80),Z2064,Z2064⟩,Z2979⟩,⟨⟨Z480,(R Z4756 u78 78),Z480,Z480⟩,⟨(R u30 Z1471 30),Z5789,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u43 Z2246 43),Z7419,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3326⟩,⟨⟨(R Z746 u16 16),Z4985,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1772,Z6646,Z1772,Z1772⟩,⟨(R u113 Z2506 113),(R Z7680 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z883,Z5045,Z883,Z883⟩,⟨Z1833,(R Z6825 u24 24),Z1833,Z1833⟩,⟨(R u49 Z2528 49),Z7827,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u84 Z181 84),Z4116,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1114,Z5236,Z1114,Z1114⟩,⟨Z1986,(R Z7111 u24 24),Z1986,Z1986⟩,Z2777⟩,⟨⟨(R Z349 u87 87),Z4424,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1336,Z5602,Z1336,Z1336⟩,⟨(R Z2101 u120 120),(R (R (R (R Z7333 u16 16) u24 24) u28 28) u80 80),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u43 Z531 43),Z4830,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u32 (R u30 Z1522 30) 32),Z6086,(R u32 (R u30 Z1522 30) 32),(R u32 (R u30 Z1522 30) 32)⟩,⟨(R u45 Z2310 45),Z7483,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3765,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z954 23),(R Z5095 u78 78),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1867,(R (R Z6924 u16 16) u80 80),Z1867,Z1867⟩,Z2575⟩,⟨⟨(R u65 Z233 65),(R Z4160 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1146 u94 94),Z5266,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2026,(R (R Z7183 u16 16) u80 80),Z2026,Z2026⟩,(R u56 Z2841 56)⟩,⟨⟨Z386,Z4508,Z386,Z386⟩,⟨(R Z1384 u28 28),Z5657,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2201,(R (R (R Z7355 u16 16) u28 28) u80 80),Z2201,Z2201⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨(R Z589 u28 28),Z4896,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u32 (R u23 Z1577 23) 32),(R (R (R Z6246 u16 16) u24 24) u80 80),(R u32 (R u23 Z1577 23) 32),(R u32 (R u23 Z1577 23) 32)⟩,⟨(R u45 Z2331 45),Z7607,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3831,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1027 84),(R Z5132 u78 78),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1889,Z6967,Z1889,Z1889⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨Z276,Z4201,Z276,Z276⟩,⟨(R u84 Z1239 84),Z5441,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u56 Z2052 56),(R Z7252 u28 28),(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z2946⟩,⟨⟨(R u65 Z443 65),(R Z4733 u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1409,Z5719,Z1409,Z1409⟩,⟨(R u107 Z2229 107),(R (R Z7384 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u128 (R u127 Z3241 127) 128)⟩,⟨⟨(R u45 Z631 45),Z4931,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6386,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7665 u24 24),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3876,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1076,(R Z5167 u78 78),Z1076,Z1076⟩,⟨Z1965,Z7047,Z1965,Z1965⟩,(R u113 Z2719 113)⟩,⟨⟨Z309,Z4232,Z309,Z309⟩,⟨Z1301,Z5483,Z1301,Z1301⟩,⟨(R u56 Z2068 56),(R (R (R Z7308 u16 16) u24 24) u80 80),(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z2991⟩,⟨⟨Z495,(R Z4761 u78 78),Z495,Z495⟩,⟨(R u30 Z1475 30),Z5805,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7430 u24 24),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3339⟩,⟨⟨Z750,Z4994,Z750,Z750⟩,⟨Z1776,(R (R Z6715 u16 16) u80 80),Z1776,Z1776⟩,⟨(R u113 Z2510 113),(R Z7689 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z907 u20 20),(R Z5062 u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1847,Z6865,Z1847,Z1847⟩,⟨(R u49 Z2532 49),Z7837,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4138 u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1125,Z5241,Z1125,Z1125⟩,⟨Z1990,(R Z7131 u28 28),Z1990,Z1990⟩,(R Z2781 u120 120)⟩,⟨⟨Z353,Z4452,Z353,Z353⟩,⟨Z1343,Z5620,Z1343,Z1343⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z7338 u16 16) u24 24) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨(R u107 Z548 107),Z4843,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u32 (R u30 Z1530 30) 32),(R Z6122 u24 24),(R u32 (R u30 Z1530 30) 32),(R u32 (R u30 Z1530 30) 32)⟩,⟨(R u109 Z2315 109),(R Z7510 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3774,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z972 84),(R Z5115 u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1875,(R (R Z6928 u16 16) u80 80),Z1875,Z1875⟩,(R u49 Z2591 49)⟩,⟨⟨Z247,(R Z4165 u78 78),Z247,Z247⟩,⟨(R u23 Z1161 23),Z5286,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2034,(R Z7190 u24 24),Z2034,Z2034⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z395,Z4530,Z395,Z395⟩,⟨Z1389,Z5675,Z1389,Z1389⟩,⟨Z2205,(R (R (R Z7359 u16 16) u28 28) u80 80),Z2205,Z2205⟩,(R u30 Z3176 30)⟩,⟨⟨Z594,(R Z4909 u78 78),Z594,Z594⟩,⟨Z1584,(R (R Z6262 u16 16) u80 80),Z1584,Z1584⟩,⟨(R u45 Z2335 45),(R (R Z7633 u24 24) u28 28),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1031 84),(R Z5140 u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 Z1918 109),(R Z6978 u24 24),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u84 Z2664 84)⟩,⟨⟨Z286,Z4205,Z286,Z286⟩,⟨Z1257,Z5452,Z1257,Z1257⟩,⟨Z2056,Z7285,Z2056,Z2056⟩,(R u60 Z2958 60)⟩,⟨⟨Z459,Z4739,Z459,Z459⟩,⟨(R u84 Z1441 84),Z5727,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u107 Z2234 107),(R (R Z7390 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u109 Z659 109),Z4957,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1745,(R Z6462 u24 24),Z1745,Z1745⟩,⟨(R Z2457 u16 16),(R Z7670 u24 24),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3616⟩⟩,⟨⟨⟨Z152,(R Z3980 u78 78),Z152,Z152⟩,⟨(R Z1091 u87 87),(R Z5176 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1970,(R (R (R Z7056 u16 16) u24 24) u80 80),Z1970,Z1970⟩,Z2731⟩,⟨⟨Z318,Z4236,Z318,Z318⟩,⟨Z1306,Z5494,Z1306,Z1306⟩,⟨Z2079,(R (R Z7317 u16 16) u80 80),Z2079,Z2079⟩,(R Z2995 u124 124)⟩,⟨⟨Z505,Z4771,Z505,Z505⟩,⟨Z1506,(R (R Z5966 u16 16) u80 80),Z1506,Z1506⟩,⟨(R u107 Z2270 107),Z7442,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3357⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5004,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1781,(R (R Z6732 u16 16) u80 80),Z1781,Z1781⟩,⟨(R u113 Z2514 113),(R Z7695 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3680,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5023,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1807,(R (R Z6773 u16 16) u80 80),Z1807,Z1807⟩,⟨(R u113 Z2519 113),(R Z7756 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u84 Z173 84),(R Z4050 u78 78),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1101,Z5210,Z1101,Z1101⟩,⟨Z1979,(R (R Z7063 u16 16) u80 80),Z1979,Z1979⟩,(R u56 Z2746 56)⟩,⟨⟨Z331,Z4328,Z331,Z331⟩,⟨Z1315,Z5590,Z1315,Z1315⟩,⟨Z2088,(R (R Z7325 u16 16) u80 80),Z2088,Z2088⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨(R Z511 u78 78),Z4782,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1514 u94 94),Z6034,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R Z2294 u124 124),Z7468,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z923 84),(R Z5068 u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1858,(R Z6889 u24 24),Z1858,Z1858⟩,(R u113 Z2553 113)⟩,⟨⟨(R u1 Z200 1),(R Z4146 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1134,Z5252,Z1134,Z1134⟩,⟨Z1995,(R (R Z7174 u16 16) u80 80),Z1995,Z1995⟩,Z2787⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4480,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1354 u94 94),Z5636,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2175,(R (R Z7345 u16 16) u80 80),Z2175,Z2175⟩,(R u45 Z3115 45)⟩,⟨⟨(R u107 Z558 107),Z4852,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u32 (R u30 Z1535 30) 32),(R Z6186 u24 24),(R u32 (R u30 Z1535 30) 32),(R u32 (R u30 Z1535 30) 32)⟩,⟨(R u109 Z2324 109),(R Z7575 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3817,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1018 84),(R Z5121 u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1880,(R Z6936 u28 28),Z1880,Z1880⟩,(R u113 Z2612 113)⟩,⟨⟨Z262,(R Z4170 u78 78),Z262,Z262⟩,⟨(R u23 Z1167 23),Z5305,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R Z2044 u111 111),(R (R Z7228 u24 24) u28 28),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2893⟩,⟨⟨(R Z403 u80 80),Z4592,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1395,Z5687,Z1395,Z1395⟩,⟨(R u43 Z2216 43),(R (R Z7374 u16 16) u80 80),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3189⟩,⟨⟨(R Z614 u80 80),(R Z4915 u78 78),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u127 Z1614 127),(R (R Z6282 u16 16) u80 80),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u109 Z2357 109),(R (R Z7644 u24 24) u28 28),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3862,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1036 84),(R Z5157 u78 78),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u109 Z1936 109),Z7009,(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u49 Z2688 49)⟩,⟨⟨(R Z297 u78 78),Z4211,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1284,Z5462,Z1284,Z1284⟩,⟨(R u56 Z2061 56),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z2965⟩,⟨⟨Z474,(R Z4751 u78 78),Z474,Z474⟩,⟨Z1466,Z5738,Z1466,Z1466⟩,⟨(R u43 Z2243 43),(R Z7411 u24 24),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3323⟩,⟨⟨(R u30 Z688 30),Z4980,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1768,(R Z6486 u24 24),Z1768,Z1768⟩,⟨(R u128 Z2478 128),(R Z7676 u24 24),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3688,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5034,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1827 107),(R Z6822 u24 24),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2524 49),Z7819,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u84 Z177 84),Z4080,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1105,Z5217,Z1105,Z1105⟩,⟨Z1983,Z7101,Z1983,Z1983⟩,Z2768⟩,⟨⟨Z344,Z4363,Z344,Z344⟩,⟨(R u30 Z1326 30),Z5599,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R Z2098 u120 120),(R (R Z7329 u16 16) u80 80),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u43 Z521 43),Z4826,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1518,(R Z6054 u24 24),Z1518,Z1518⟩,⟨(R u45 Z2306 45),Z7479,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3397⟩⟩,⟨⟨⟨Z35,Z3762,Z35,Z35⟩,⟨Z934,(R Z5091 u78 78),Z934,Z934⟩,⟨Z1863,(R (R Z6919 u16 16) u80 80),Z1863,Z1863⟩,(R u113 Z2557 113)⟩,⟨⟨(R u65 Z227 65),(R Z4157 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1143 u94 94),Z5260,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2018,(R (R (R Z7178 u16 16) u28 28) u80 80),Z2018,Z2018⟩,(R u127 Z2827 127)⟩,⟨⟨Z382,Z4492,Z382,Z382⟩,⟨(R Z1359 u94 94),Z5654,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2197,(R (R Z7350 u16 16) u80 80),Z2197,Z2197⟩,(R u109 Z3141 109)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4874,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u32 Z1573 32),(R (R Z6234 u16 16) u80 80),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z7593 u28 28),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3828,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1024 84),(R Z5129 u78 78),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1886,(R Z6959 u24 24),Z1886,Z1886⟩,(R u113 Z2617 113)⟩,⟨⟨Z270,(R Z4182 u78 78),Z270,Z270⟩,⟨(R (R u23 Z1171 23) u24 24),Z5436,(R (R u23 Z1171 23) u24 24),(R (R u23 Z1171 23) u24 24)⟩,⟨Z2049,(R Z7236 u24 24),Z2049,Z2049⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z434 65),Z4652,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1400,Z5696,Z1400,Z1400⟩,⟨(R u43 Z2225 43),(R (R Z7379 u16 16) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3209 u94 94)⟩,⟨⟨Z618,Z4924,Z618,Z618⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6334,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2363 109),(R (R Z7648 u24 24) u28 28),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1041 84),(R Z5163 u78 78),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1959,Z7023,Z1959,Z1959⟩,(R u113 Z2713 113)⟩,⟨⟨(R u23 Z303 23),Z4229,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1293,Z5476,Z1293,Z1293⟩,⟨(R u56 Z2065 56),(R (R Z7303 u16 16) u80 80),(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z2982⟩,⟨⟨Z484,(R Z4757 u78 78),Z484,Z484⟩,⟨(R u30 Z1472 30),Z5791,(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u43 Z2247 43),(R Z7427 u24 24),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3327⟩,⟨⟨(R Z747 u16 16),Z4986,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1773,Z6674,Z1773,Z1773⟩,⟨(R u113 Z2507 113),(R Z7682 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z904 u20 20),(R Z5058 u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1837,(R Z6826 u24 24),Z1837,Z1837⟩,⟨(R u49 Z2529 49),Z7833,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4122 u78 78),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u30 Z1115 30),Z5238,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1987,(R Z7112 u24 24),Z1987,Z1987⟩,Z2778⟩,⟨⟨(R Z350 u87 87),Z4436,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1337,Z5603,Z1337,Z1337⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z7335 u16 16) u24 24) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u107 Z542 107),Z4833,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u32 (R u30 Z1523 30) 32),Z6090,(R u32 (R u30 Z1523 30) 32),(R u32 (R u30 Z1523 30) 32)⟩,⟨(R u45 Z2311 45),(R (R Z7502 u24 24) u28 28),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3767,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z960 u20 20),(R Z5096 u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1869,(R (R Z6925 u16 16) u80 80),Z1869,Z1869⟩,(R u49 Z2578 49)⟩,⟨⟨(R u65 Z237 65),(R Z4162 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1147 u94 94),Z5277,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2028,(R (R Z7184 u16 16) u80 80),Z2028,Z2028⟩,(R u56 Z2843 56)⟩,⟨⟨Z389,Z4520,Z389,Z389⟩,⟨(R Z1385 u28 28),Z5658,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2202,(R (R (R Z7356 u16 16) u28 28) u80 80),Z2202,Z2202⟩,(R u109 Z3150 109)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4904 u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u32 Z1578 32),(R (R (R Z6253 u16 16) u28 28) u80 80),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u45 Z2332 45),Z7618,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3832,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1028 84),(R Z5133 u78 78),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1890,(R Z6974 u24 24),Z1890,Z1890⟩,(R u60 (R u56 Z2639 56) 60)⟩,⟨⟨Z277,Z4202,Z277,Z277⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),Z5443,(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨Z2053,(R Z7254 u28 28),Z2053,Z2053⟩,(R u60 Z2947 60)⟩,⟨⟨(R u65 Z446 65),Z4734,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,Z5720,Z1410,Z1410⟩,⟨(R u107 Z2230 107),(R (R Z7385 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R u45 Z633 45),Z4932,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6394,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7667 u24 24),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3613⟩⟩,⟨⟨⟨Z139,Z3878,Z139,Z139⟩,⟨Z1077,(R Z5170 u78 78),Z1077,Z1077⟩,⟨Z1967,(R (R Z7053 u16 16) u80 80),Z1967,Z1967⟩,(R u113 Z2720 113)⟩,⟨⟨(R u23 Z310 23),Z4233,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1302,Z5486,Z1302,Z1302⟩,⟨(R u56 Z2069 56),(R (R (R Z7310 u16 16) u28 28) u80 80),(R u56 Z2069 56),(R u56 Z2069 56)⟩,Z2992⟩,⟨⟨Z499,(R Z4762 u78 78),Z499,Z499⟩,⟨Z1484,Z5823,Z1484,Z1484⟩,⟨(R u43 Z2251 43),(R Z7431 u24 24),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3351⟩,⟨⟨Z764,Z4996,Z764,Z764⟩,⟨Z1778,(R Z6719 u24 24),Z1778,Z1778⟩,⟨(R u113 Z2511 113),(R Z7692 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3724,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,(R Z5064 u78 78),Z908,Z908⟩,⟨Z1849,Z6874,Z1849,Z1849⟩,(R u113 Z2549 113)⟩,⟨⟨(R u84 Z187 84),(R Z4140 u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1127,Z5242,Z1127,Z1127⟩,⟨Z1991,(R Z7132 u28 28),Z1991,Z1991⟩,(R Z2782 u120 120)⟩,⟨⟨Z354,Z4469,Z354,Z354⟩,⟨Z1347,Z5623,Z1347,Z1347⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z7339 u16 16) u24 24) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨(R u107 Z551 107),Z4844,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u32 (R u30 Z1531 30) 32),Z6154,(R u32 (R u30 Z1531 30) 32),(R u32 (R u30 Z1531 30) 32)⟩,⟨(R u109 Z2316 109),(R Z7525 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3801,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z982,(R Z5116 u78 78),Z982,Z982⟩,⟨Z1876,(R (R Z6929 u16 16) u80 80),Z1876,Z1876⟩,(R u113 Z2602 113)⟩,⟨⟨Z255,(R Z4166 u78 78),Z255,Z255⟩,⟨(R u23 Z1163 23),Z5290,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2035,Z7191,Z2035,Z2035⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩,⟨⟨Z398,Z4532,Z398,Z398⟩,⟨Z1390,Z5678,Z1390,Z1390⟩,⟨Z2206,(R (R (R Z7360 u16 16) u28 28) u80 80),Z2206,Z2206⟩,(R u30 Z3178 30)⟩,⟨⟨Z606,(R Z4910 u78 78),Z606,Z606⟩,⟨(R u23 Z1586 23),(R (R Z6266 u16 16) u80 80),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u45 Z2336 45),(R Z7637 u24 24),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3858,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1032 84),(R Z5141 u78 78),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u109 Z1924 109),(R Z6979 u24 24),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u84 Z2670 84)⟩,⟨⟨Z289,Z4206,Z289,Z289⟩,⟨Z1258,Z5455,Z1258,Z1258⟩,⟨(R u56 Z2057 56),(R (R Z7293 u16 16) u80 80),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u60 Z2959 60)⟩,⟨⟨Z460,Z4740,Z460,Z460⟩,⟨Z1442,Z5730,Z1442,Z1442⟩,⟨(R u107 Z2238 107),(R (R Z7392 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨(R u109 Z660 109),Z4960,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1749,(R Z6466 u24 24),Z1749,Z1749⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7671 u24 24),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3617⟩⟩,⟨⟨⟨Z159,Z4005,Z159,Z159⟩,⟨Z1093,(R Z5178 u78 78),Z1093,Z1093⟩,⟨Z1972,(R (R (R Z7058 u16 16) u28 28) u80 80),Z1972,Z1972⟩,Z2734⟩,⟨⟨(R u23 Z320 23),Z4246,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1307,Z5497,Z1307,Z1307⟩,⟨Z2080,(R (R (R Z7320 u16 16) u24 24) u80 80),Z2080,Z2080⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z506 u78 78),Z4772,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1507,(R Z5982 u24 24),Z1507,Z1507⟩,⟨(R u107 Z2272 107),(R Z7447 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3359⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z5005,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1782,(R Z6736 u24 24),Z1782,Z1782⟩,⟨(R u113 Z2515 113),(R Z7742 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3683,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5024,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1815 107),Z6786,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2521 113),(R Z7757 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z174,(R Z4052 u78 78),Z174,Z174⟩,⟨Z1102,Z5211,Z1102,Z1102⟩,⟨Z1980,(R (R Z7064 u16 16) u80 80),Z1980,Z1980⟩,(R u56 Z2748 56)⟩,⟨⟨Z333,Z4344,Z333,Z333⟩,⟨Z1317,Z5592,Z1317,Z1317⟩,⟨Z2090,(R (R Z7326 u16 16) u80 80),Z2090,Z2090⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨Z512,Z4802,Z512,Z512⟩,⟨(R Z1515 u94 94),(R (R Z6037 u16 16) u80 80),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2299 45),Z7474,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z924 84),(R Z5071 u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1859,(R (R Z6901 u16 16) u80 80),Z1859,Z1859⟩,(R u113 Z2554 113)⟩,⟨⟨(R u65 Z221 65),(R Z4148 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1137,Z5253,Z1137,Z1137⟩,⟨Z1996,(R (R Z7175 u16 16) u80 80),Z1996,Z1996⟩,(R u56 (R u23 Z2791 23) 56)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4484,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1355 u94 94),Z5638,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2176,(R (R Z7347 u16 16) u80 80),Z2176,Z2176⟩,(R u127 (R u109 Z3134 109) 127)⟩,⟨⟨Z559,Z4853,Z559,Z559⟩,⟨(R u30 Z1538 30),(R Z6194 u28 28),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u109 Z2325 109),(R Z7576 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1020 84),(R Z5122 u78 78),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1881,Z6940,Z1881,Z1881⟩,(R u113 Z2613 113)⟩,⟨⟨Z263,(R Z4171 u78 78),Z263,Z263⟩,⟨(R u23 Z1168 23),Z5431,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R Z2046 u111 111),(R Z7230 u24 24),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z404 u80 80),Z4600,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1397,Z5688,Z1397,Z1397⟩,⟨(R u43 Z2222 43),(R (R Z7375 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u128 Z3195 128)⟩,⟨⟨Z615,(R Z4916 u78 78),Z615,Z615⟩,⟨(R u127 Z1617 127),(R (R Z6286 u16 16) u80 80),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u109 Z2358 109),(R (R Z7645 u24 24) u28 28),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3863,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1038 84),(R Z5158 u78 78),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1939,Z7011,Z1939,Z1939⟩,Z2705⟩,⟨⟨(R Z298 u78 78),Z4212,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1286,Z5473,Z1286,Z1286⟩,⟨Z2062,(R (R Z7299 u16 16) u80 80),Z2062,Z2062⟩,Z2971⟩,⟨⟨Z475,(R Z4753 u78 78),Z475,Z475⟩,⟨(R u30 Z1467 30),Z5741,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2244 43),(R Z7413 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3324⟩,⟨⟨(R Z693 u16 16),Z4982,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1770,(R Z6562 u28 28),Z1770,Z1770⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z7678 u24 24),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3707,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5040,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1828 107),(R Z6823 u24 24),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2525 49),Z7821,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z178,Z4092,Z178,Z178⟩,⟨(R u30 Z1112 30),Z5220,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1984,(R (R Z7108 u24 24) u28 28),Z1984,Z1984⟩,Z2769⟩,⟨⟨(R Z347 u87 87),Z4364,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1327,Z5600,Z1327,Z1327⟩,⟨(R Z2099 u120 120),(R (R Z7330 u16 16) u80 80),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R u43 Z522 43),Z4827,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u32 (R u30 Z1520 30) 32),Z6074,(R u32 (R u30 Z1520 30) 32),(R u32 (R u30 Z1520 30) 32)⟩,⟨(R u45 Z2308 45),Z7480,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z936,(R Z5093 u78 78),Z936,Z936⟩,⟨Z1864,(R (R (R Z6920 u16 16) u24 24) u80 80),Z1864,Z1864⟩,(R u113 Z2558 113)⟩,⟨⟨(R u65 Z231 65),(R Z4158 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1144,Z5262,Z1144,Z1144⟩,⟨Z2020,(R (R Z7180 u16 16) u80 80),Z2020,Z2020⟩,(R u127 Z2830 127)⟩,⟨⟨Z383,Z4494,Z383,Z383⟩,⟨Z1360,Z5655,Z1360,Z1360⟩,⟨Z2198,(R (R Z7351 u16 16) u80 80),Z2198,Z2198⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨(R Z587 u16 16),Z4889,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u32 (R u23 Z1574 23) 32),(R (R Z6238 u16 16) u80 80),(R u32 (R u23 Z1574 23) 32),(R u32 (R u23 Z1574 23) 32)⟩,⟨Z2329,(R Z7594 u28 28),Z2329,Z2329⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3829,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1025 84),(R Z5130 u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1887,(R Z6961 u28 28),Z1887,Z1887⟩,Z2626⟩,⟨⟨Z272,(R Z4183 u78 78),Z272,Z272⟩,⟨(R (R u23 Z1172 23) u24 24),Z5437,(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨Z2050,Z7246,Z2050,Z2050⟩,(R u113 Z2937 113)⟩,⟨⟨(R u65 Z437 65),Z4656,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1407,Z5700,Z1407,Z1407⟩,⟨(R u107 Z2226 107),(R (R Z7381 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u128 (R u127 Z3238 127) 128)⟩,⟨⟨(R u45 Z622 45),Z4925,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6338,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2381 u78 78),(R (R Z7649 u24 24) u28 28),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1042,(R Z5165 u78 78),Z1042,Z1042⟩,⟨Z1962,Z7027,Z1962,Z1962⟩,(R u113 Z2714 113)⟩,⟨⟨(R u23 Z306 23),Z4230,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1296,Z5479,Z1296,Z1296⟩,⟨(R u56 Z2066 56),(R (R Z7304 u16 16) u80 80),(R u56 Z2066 56),(R u56 Z2066 56)⟩,Z2989⟩,⟨⟨Z488,(R Z4759 u78 78),Z488,Z488⟩,⟨(R u30 Z1473 30),Z5800,(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7428 u24 24),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3328⟩,⟨⟨(R Z748 u16 16),Z4989,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1774,Z6682,Z1774,Z1774⟩,⟨(R u113 Z2508 113),(R Z7683 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z905 u20 20),(R Z5060 u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1841,Z6834,Z1841,Z1841⟩,⟨(R u49 Z2530 49),Z7834,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4124 u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1122,Z5239,Z1122,Z1122⟩,⟨Z1988,(R Z7113 u24 24),Z1988,Z1988⟩,Z2779⟩,⟨⟨(R Z351 u87 87),Z4440,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1341,Z5606,Z1341,Z1341⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z7336 u16 16) u24 24) u80 80),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u60 Z3066 60)⟩,⟨⟨(R u107 Z545 107),Z4836,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u30 Z1525 30),Z6094,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u45 Z2312 45),(R Z7504 u24 24),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3771,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z970 84),(R Z5097 u78 78),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1870,(R (R Z6926 u16 16) u80 80),Z1870,Z1870⟩,(R u49 Z2579 49)⟩,⟨⟨(R u65 Z239 65),(R Z4163 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1159 23),Z5280,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2029,(R (R Z7185 u16 16) u80 80),Z2029,Z2029⟩,(R u56 Z2846 56)⟩,⟨⟨Z391,Z4524,Z391,Z391⟩,⟨Z1387,Z5661,Z1387,Z1387⟩,⟨Z2203,(R (R (R Z7357 u16 16) u28 28) u80 80),Z2203,Z2203⟩,(R u109 Z3151 109)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4906 u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u32 (R u23 Z1580 23) 32),(R (R (R Z6254 u16 16) u28 28) u80 80),(R u32 (R u23 Z1580 23) 32),(R u32 (R u23 Z1580 23) 32)⟩,⟨(R u45 Z2333 45),Z7619,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3493⟩⟩,⟨⟨⟨Z87,Z3847,Z87,Z87⟩,⟨(R u84 Z1029 84),(R Z5136 u78 78),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u45 Z1892 45),(R Z6976 u24 24),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u60 Z2642 60)⟩,⟨⟨Z283,Z4203,Z283,Z283⟩,⟨Z1254,Z5448,Z1254,Z1254⟩,⟨Z2054,(R Z7255 u28 28),Z2054,Z2054⟩,(R u60 Z2949 60)⟩,⟨⟨(R u65 Z449 65),Z4736,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1411,Z5723,Z1411,Z1411⟩,⟨(R u107 Z2232 107),(R (R Z7386 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨(R u45 Z634 45),Z4935,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1731,(R Z6450 u24 24),Z1731,Z1731⟩,⟨Z2435,(R Z7668 u24 24),Z2435,Z2435⟩,Z3614⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨(R Z1089 u87 87),(R Z5172 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1968,(R (R Z7054 u16 16) u80 80),Z1968,Z1968⟩,(R u113 Z2725 113)⟩,⟨⟨Z315,Z4234,Z315,Z315⟩,⟨Z1304,Z5488,Z1304,Z1304⟩,⟨Z2076,(R (R Z7312 u16 16) u80 80),Z2076,Z2076⟩,(R Z2993 u124 124)⟩,⟨⟨Z500,(R Z4763 u78 78),Z500,Z500⟩,⟨Z1503,Z5826,Z1503,Z1503⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7432 u24 24),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3352⟩,⟨⟨Z767,Z4997,Z767,Z767⟩,⟨Z1779,Z6723,Z1779,Z1779⟩,⟨(R u113 Z2512 113),(R Z7693 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3733,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z920 84),(R Z5065 u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1850,Z6875,Z1850,Z1850⟩,(R u113 Z2550 113)⟩,⟨⟨Z189,(R Z4142 u78 78),Z189,Z189⟩,⟨Z1128,Z5245,Z1128,Z1128⟩,⟨Z1992,(R Z7133 u28 28),Z1992,Z1992⟩,(R Z2783 u120 120)⟩,⟨⟨Z357,Z4470,Z357,Z357⟩,⟨Z1348,Z5626,Z1348,Z1348⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z7340 u16 16) u24 24) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨(R u107 Z554 107),Z4847,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u32 (R u30 Z1532 30) 32),(R (R Z6169 u16 16) u80 80),(R u32 (R u30 Z1532 30) 32),(R u32 (R u30 Z1532 30) 32)⟩,⟨(R u109 Z2317 109),Z7554,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z988 u87 87),(R Z5118 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1877,(R (R Z6930 u16 16) u80 80),Z1877,Z1877⟩,(R u113 Z2603 113)⟩,⟨⟨Z256,(R Z4167 u78 78),Z256,Z256⟩,⟨(R u23 Z1164 23),Z5296,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2038,(R Z7192 u28 28),Z2038,Z2038⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨⟨(R Z400 u80 80),Z4536,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1391,Z5681,Z1391,Z1391⟩,⟨(R u43 Z2212 43),(R (R Z7371 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3179 u64 64)⟩,⟨⟨Z607,(R Z4912 u78 78),Z607,Z607⟩,⟨(R u23 Z1589 23),(R (R Z6270 u16 16) u80 80),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u45 Z2337 45),(R Z7638 u24 24),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3859,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1033 84),(R Z5142 u78 78),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u109 Z1925 109),(R Z6993 u28 28),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z292,Z4208,Z292,Z292⟩,⟨Z1279,Z5456,Z1279,Z1279⟩,⟨Z2058,(R (R Z7294 u16 16) u80 80),Z2058,Z2058⟩,(R u60 Z2960 60)⟩,⟨⟨Z463,Z4743,Z463,Z463⟩,⟨(R u84 Z1447 84),Z5732,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u107 Z2239 107),(R (R Z7395 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u128 (R (R (R Z3316 u96 96) u120 120) u124 124) 128)⟩,⟨⟨(R u109 Z663 109),Z4961,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1754,(R Z6470 u24 24),Z1754,Z1754⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7673 u24 24),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3618⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4007,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1094 u87 87),(R Z5181 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1973,(R (R Z7060 u16 16) u80 80),Z1973,Z1973⟩,(R u56 Z2736 56)⟩,⟨⟨Z322,Z4248,Z322,Z322⟩,⟨(R u30 Z1312 30),Z5501,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2082,(R (R Z7321 u16 16) u80 80),Z2082,Z2082⟩,Z2997⟩,⟨⟨(R Z507 u78 78),Z4773,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1509,Z6014,Z1509,Z1509⟩,⟨(R u107 Z2273 107),(R Z7449 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3373⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z5006,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1784,(R (R (R Z6767 u16 16) u24 24) u80 80),Z1784,Z1784⟩,⟨(R u113 Z2516 113),(R Z7743 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3684,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5027,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1818 107),Z6810,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2522,Z7803,Z2522,Z2522⟩⟩,⟨⟨(R u84 Z175 84),Z4076,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u30 Z1103 30),Z5213,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1981,(R (R Z7065 u16 16) u80 80),Z1981,Z1981⟩,(R u56 Z2750 56)⟩,⟨⟨Z335,Z4361,Z335,Z335⟩,⟨(R u30 Z1324 30),Z5593,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2093,(R (R Z7327 u16 16) u80 80),Z2093,Z2093⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R u43 Z516 43),Z4804,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1516 u94 94),(R (R Z6038 u16 16) u80 80),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2301 45),Z7475,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,(R Z5089 u78 78),Z926,Z926⟩,⟨Z1860,(R (R Z6917 u16 16) u80 80),Z1860,Z1860⟩,(R u113 Z2555 113)⟩,⟨⟨(R u65 Z225 65),(R Z4154 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1140,Z5256,Z1140,Z1140⟩,⟨Z2012,(R (R (R Z7176 u16 16) u24 24) u80 80),Z2012,Z2012⟩,(R u56 (R u23 Z2794 23) 56)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4488,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1356 u94 94),Z5641,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2177,(R (R Z7348 u16 16) u80 80),Z2177,Z2177⟩,(R u109 Z3137 109)⟩,⟨⟨Z565,Z4854,Z565,Z565⟩,⟨(R u30 Z1544 30),Z6214,(R u30 Z1544 30),(R u30 Z1544 30)⟩,⟨(R u109 Z2326 109),(R Z7589 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3826,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1021 84),(R Z5125 u78 78),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1884,Z6941,Z1884,Z1884⟩,(R u113 Z2614 113)⟩,⟨⟨Z267,(R Z4172 u78 78),Z267,Z267⟩,⟨(R (R u23 Z1169 23) u24 24),Z5432,(R (R u23 Z1169 23) u24 24),(R (R u23 Z1169 23) u24 24)⟩,⟨(R Z2047 u111 111),(R Z7232 u24 24),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z405 u80 80),Z4604,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1398,Z5691,Z1398,Z1398⟩,⟨(R u43 Z2223 43),(R (R Z7377 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u128 Z3196 128)⟩,⟨⟨(R Z616 u80 80),(R Z4919 u78 78),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z6302 u24 24),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u109 Z2360 109),(R (R Z7646 u24 24) u28 28),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3864,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1039 84),(R Z5159 u78 78),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1943,Z7016,Z1943,Z1943⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z299 u78 78),Z4220,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1287,Z5474,Z1287,Z1287⟩,⟨(R u56 Z2063 56),(R (R Z7301 u16 16) u80 80),(R u56 Z2063 56),(R u56 Z2063 56)⟩,Z2978⟩,⟨⟨Z478,(R Z4755 u78 78),Z478,Z478⟩,⟨(R u30 Z1468 30),Z5745,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z7417,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3325⟩,⟨⟨Z724,Z4983,Z724,Z724⟩,⟨Z1771,Z6638,Z1771,Z1771⟩,⟨(R u49 Z2505 49),(R Z7679 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5042,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1830 107),(R Z6824 u24 24),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2526 49),Z7823,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u84 Z179 84),Z4096,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u30 Z1113 30),Z5235,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1985,(R Z7110 u24 24),Z1985,Z1985⟩,Z2770⟩,⟨⟨Z348,Z4422,Z348,Z348⟩,⟨Z1335,Z5601,Z1335,Z1335⟩,⟨(R Z2100 u120 120),(R (R (R Z7332 u16 16) u24 24) u80 80),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R u43 Z530 43),Z4829,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u32 (R u30 Z1521 30) 32),Z6082,(R u32 (R u30 Z1521 30) 32),(R u32 (R u30 Z1521 30) 32)⟩,⟨(R u45 Z2309 45),Z7481,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 Z953 23),(R Z5094 u78 78),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1866,(R (R (R Z6922 u16 16) u28 28) u80 80),Z1866,Z1866⟩,Z2574⟩,⟨⟨(R u65 Z232 65),(R Z4159 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1145 u94 94),Z5263,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2021,(R (R Z7182 u16 16) u80 80),Z2021,Z2021⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨Z385,Z4496,Z385,Z385⟩,⟨(R Z1383 u28 28),Z5656,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2199,(R (R (R Z7354 u16 16) u28 28) u80 80),Z2199,Z2199⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4892,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u32 Z1575 32),(R (R Z6242 u16 16) u80 80),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u45 Z2330 45),Z7605,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1026 84),(R Z5131 u78 78),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1888,Z6965,Z1888,Z1888⟩,Z2628⟩,⟨⟨Z273,(R Z4184 u78 78),Z273,Z273⟩,⟨(R (R u23 Z1173 23) u24 24),Z5438,(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨Z2051,(R Z7251 u28 28),Z2051,Z2051⟩,Z2942⟩,⟨⟨(R u65 Z440 65),Z4668,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1408,Z5718,Z1408,Z1408⟩,⟨(R u107 Z2228 107),(R (R Z7383 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u128 (R u127 Z3239 127) 128)⟩,⟨⟨(R u45 Z627 45),Z4926,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6342,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7661 u24 24),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1067,(R Z5166 u78 78),Z1067,Z1067⟩,⟨Z1964,Z7031,Z1964,Z1964⟩,(R u113 Z2718 113)⟩,⟨⟨(R u23 Z308 23),Z4231,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1299,Z5482,Z1299,Z1299⟩,⟨Z2067,(R (R Z7305 u16 16) u80 80),Z2067,Z2067⟩,Z2990⟩,⟨⟨Z489,(R Z4760 u78 78),Z489,Z489⟩,⟨(R u30 Z1474 30),Z5802,(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u43 Z2249 43),(R Z7429 u24 24),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3337⟩,⟨⟨(R Z749 u16 16),Z4991,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1775,Z6694,Z1775,Z1775⟩,⟨(R u113 Z2509 113),(R Z7685 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z906 u20 20),(R Z5061 u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1844,(R Z6843 u28 28),Z1844,Z1844⟩,⟨(R u49 Z2531 49),Z7835,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z185,(R Z4130 u78 78),Z185,Z185⟩,⟨Z1124,Z5240,Z1124,Z1124⟩,⟨Z1989,(R Z7114 u24 24),Z1989,Z1989⟩,Z2780⟩,⟨⟨(R Z352 u87 87),Z4444,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1342,Z5619,Z1342,Z1342⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z7337 u16 16) u24 24) u80 80),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u107 Z547 107),Z4838,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u30 Z1529 30),(R (R Z6106 u16 16) u80 80),(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u109 Z2314 109),(R Z7509 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3773,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z971 84),(R Z5100 u78 78),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1874,(R (R Z6927 u16 16) u80 80),Z1874,Z1874⟩,(R u49 Z2588 49)⟩,⟨⟨Z244,(R Z4164 u78 78),Z244,Z244⟩,⟨(R u23 Z1160 23),Z5283,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2032,(R (R Z7186 u16 16) u80 80),Z2032,Z2032⟩,(R u56 Z2852 56)⟩,⟨⟨Z392,Z4528,Z392,Z392⟩,⟨Z1388,Z5674,Z1388,Z1388⟩,⟨Z2204,(R (R (R Z7358 u16 16) u28 28) u80 80),Z2204,Z2204⟩,Z3158⟩,⟨⟨Z593,(R Z4908 u78 78),Z593,Z593⟩,⟨(R u23 Z1583 23),(R (R (R Z6255 u16 16) u28 28) u80 80),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u45 Z2334 45),Z7620,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3495⟩⟩,⟨⟨⟨Z88,Z3848,Z88,Z88⟩,⟨(R u84 Z1030 84),(R Z5139 u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u45 Z1899 45),(R Z6977 u24 24),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨Z285,Z4204,Z285,Z285⟩,⟨Z1255,Z5449,Z1255,Z1255⟩,⟨(R u56 Z2055 56),Z7278,(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u60 Z2957 60)⟩,⟨⟨Z455,Z4738,Z455,Z455⟩,⟨Z1412,Z5726,Z1412,Z1412⟩,⟨(R u107 Z2233 107),(R (R Z7388 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R u109 Z657 109),Z4955,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1742,(R (R Z6454 u24 24) u28 28),Z1742,Z1742⟩,⟨(R Z2456 u64 64),(R Z7669 u24 24),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3615⟩⟩,⟨⟨⟨Z146,(R Z3978 u78 78),Z146,Z146⟩,⟨(R Z1090 u87 87),(R Z5173 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1969,(R (R Z7055 u16 16) u80 80),Z1969,Z1969⟩,(R u113 Z2726 113)⟩,⟨⟨(R u23 Z317 23),Z4235,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1305,Z5492,Z1305,Z1305⟩,⟨Z2077,(R (R Z7314 u16 16) u80 80),Z2077,Z2077⟩,(R Z2994 u124 124)⟩,⟨⟨Z501,(R Z4766 u78 78),Z501,Z501⟩,⟨Z1504,Z5841,Z1504,Z1504⟩,⟨(R u107 Z2269 107),(R Z7434 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3353⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z5000,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1780,Z6725,Z1780,Z1780⟩,⟨(R u113 Z2513 113),(R Z7694 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3735,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z921 84),(R Z5066 u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1853,Z6878,Z1853,Z1853⟩,(R u113 Z2551 113)⟩,⟨⟨Z194,(R Z4144 u78 78),Z194,Z194⟩,⟨Z1131,Z5247,Z1131,Z1131⟩,⟨Z1993,Z7159,Z1993,Z1993⟩,(R Z2784 u120 120)⟩,⟨⟨Z360,Z4471,Z360,Z360⟩,⟨Z1349,Z5630,Z1349,Z1349⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z7341 u16 16) u24 24) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨(R u107 Z556 107),Z4850,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u32 (R u30 Z1533 30) 32),(R (R Z6170 u16 16) u80 80),(R u32 (R u30 Z1533 30) 32),(R u32 (R u30 Z1533 30) 32)⟩,⟨(R u109 Z2322 109),(R Z7570 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3814,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1016 84),(R Z5119 u78 78),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1878,Z6933,Z1878,Z1878⟩,(R u113 Z2604 113)⟩,⟨⟨Z257,(R Z4168 u78 78),Z257,Z257⟩,⟨(R u23 Z1165 23),Z5298,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2041,Z7197,Z2041,Z2041⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,⟨⟨(R Z401 u80 80),Z4546,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1393,Z5682,Z1393,Z1393⟩,⟨(R u43 Z2213 43),(R (R Z7372 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u128 Z3185 128)⟩,⟨⟨(R Z612 u80 80),(R Z4913 u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1610,(R (R Z6274 u16 16) u80 80),Z1610,Z1610⟩,⟨(R u45 Z2338 45),(R Z7639 u24 24),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1034 84),(R Z5143 u78 78),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u109 Z1930 109),(R Z6995 u28 28),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2681⟩,⟨⟨(R Z294 u78 78),Z4209,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1281,Z5458,Z1281,Z1281⟩,⟨(R u56 Z2059 56),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u60 Z2962 60)⟩,⟨⟨Z471,Z4746,Z471,Z471⟩,⟨(R u84 Z1453 84),Z5733,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u107 Z2240 107),Z7398,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3317⟩,⟨⟨(R u109 Z664 109),Z4964,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1755,(R Z6474 u24 24),Z1755,Z1755⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7674 u24 24),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3619⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4008,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1095,(R Z5185 u78 78),Z1095,Z1095⟩,⟨Z1975,(R (R Z7061 u16 16) u80 80),Z1975,Z1975⟩,(R u56 Z2737 56)⟩,⟨⟨Z328,Z4320,Z328,Z328⟩,⟨(R u30 Z1313 30),Z5587,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2084,(R (R (R Z7322 u16 16) u28 28) u80 80),Z2084,Z2084⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z508 u78 78),Z4778,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1510,Z6018,Z1510,Z1510⟩,⟨(R u107 Z2275 107),(R Z7450 u28 28),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3375⟩,⟨⟨(R Z776 u111 111),Z5007,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u43 Z1789 43),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2517 113),(R Z7754 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3674⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31466 ok31466)
