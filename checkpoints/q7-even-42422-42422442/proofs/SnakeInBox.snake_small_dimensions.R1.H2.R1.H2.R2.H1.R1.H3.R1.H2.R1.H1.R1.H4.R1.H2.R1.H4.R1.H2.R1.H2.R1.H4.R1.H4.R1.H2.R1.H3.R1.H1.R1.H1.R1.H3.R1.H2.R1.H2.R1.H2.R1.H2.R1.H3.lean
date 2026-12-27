import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s39072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 16376103028) (lf 57349)) (node (lf 57727112224777) (lf 918826688060915740) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769540) (lf 9298086860234290741312) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282128667113555558440) (lf 93468018163726) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11342520453) (lf 3449251) (lf 11342520453) (lf 11342520453)) (node (lf 8707709974640019669132) (lf 7084306415907579953182) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1513254010252525640) (lf 1071979315988381704) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16040960233) (lf 93469226237994) (lf 16040960233) (lf 16040960233))) (node (node (lf 10805682313) (lf 1144021518340046878) (lf 10805682313) (lf 10805682313)) (node (lf 103915996881045) (lf 9297933724652820332584) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510288969) (lf 1004417077924724784) (lf 6510288969) (lf 6510288969)) (node (lf 17114800375) (lf 936838887815708708) (lf 17114800375) (lf 17114800375))) (node (node (lf 86441664369572064459407374) (lf 1144019866924638272) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115691421873) (lf 8265060173910305767468) (lf 106115691421873) (lf 106115691421873)) (node (lf 1585320401457348688) (lf 6051171644292049518604) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1148553160883421374) (lf 103365904629808) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1597579) (lf 3457357) (lf 1597579) (lf 1597579)) (node (lf 1044931881915957412) (lf 1144008871808172060) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 44535388921869) (lf 8265096218100487585864) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835670185) (lf 765699907515662356) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 11476770955) (lf 3473791) (lf 11476770955) (lf 11476770955)) (node (lf 7449600043) (lf 9371720695450234617886) (lf 7449600043) (lf 7449600043)) (node (lf 15101206729) (lf 1004396184921784334) (lf 15101206729) (lf 15101206729)) (node (lf 7852679219) (lf 104464342564920) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422724115) (lf 810742501865848876) (lf 3422724115) (lf 3422724115)) (node (lf 135252682358950) (lf 9298023796645367906344) (lf 135252682358950) (lf 135252682358950)) (node (lf 1007691) (lf 134154580099188) (lf 1007691) (lf 1007691)) (node (lf 136905708437736) (lf 129753378816036) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 15101075617) (lf 1144026466477916236) (lf 15101075617) (lf 15101075617)) (node (lf 55531042054213) (lf 9372080991117006307372) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876131) (lf 1062937482385784844) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 8781587024572645507120) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 1135012667535654940) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306960629957) (lf 9298167931624653324364) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 8707655917696434176020) (lf 15772246187) (lf 15772246187))) (node (node (lf 11610988683) (lf 112161125400604) (lf 11610988683) (lf 11610988683)) (node (lf 12953460909) (lf 9298023791147809767454) (lf 12953460909) (lf 12953460909)) (node (lf 9003002018649834406084) (lf 122608298491966) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329169461) (lf 13959954512) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14295670933) (lf 878307492533633076) (lf 14295670933) (lf 14295670933)) (node (lf 139101174472877) (lf 8265096200508301541416) (lf 139101174472877) (lf 139101174472877)) (node (lf 1663131) (lf 15571083368) (lf 1663131) (lf 1663131)) (node (lf 2072701) (lf 107763280150566) (lf 2072701) (lf 2072701))) (node (node (lf 99517413531813) (lf 1117015860944044067) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 9150503893848021368884) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 6567833600744187363340) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 134152364916786) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3342697) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125925) (lf 1008919572671741980) (lf 130303739125925) (lf 130303739125925)) (node (lf 100948774286038799349235726) (lf 9372081013107238862932) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980484269) (lf 747687708834709540) (lf 16980484269) (lf 16980484269))) (node (node (lf 10671480967) (lf 756691603313459230) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864371) (lf 9298113863140357341214) (lf 64325255864371) (lf 64325255864371)) (node (lf 581655) (lf 122608164323366) (lf 581655) (lf 581655)) (node (lf 139104664461493) (lf 9002776810074652622884) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 237595) (lf 927847087293972544) (lf 237595) (lf 237595)) (node (lf 1040447) (lf 9297969755648862617644) (lf 1040447) (lf 1040447)) (node (lf 16980386013) (lf 91268592222216) (lf 16980386013) (lf 16980386013)) (node (lf 1139548160517701820) (lf 1062942977796014122) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1384489) (lf 756691601501437980) (lf 1384489) (lf 1384489)) (node (lf 57729796874249) (lf 7527172407557188288576) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074085041038983332) (lf 8781587004781436207116) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3309873) (lf 16375513144) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 129755526299716) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 1116985074618007580) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443769480) (lf 9298113881832055013440) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16712016103) (lf 96766553096206) (lf 16712016103) (lf 16712016103))) (node (node (lf 1384585) (lf 3219847) (lf 1384585) (lf 1384585)) (node (lf 3288686607) (lf 7822176178857304195102) (lf 3288686607) (lf 3288686607)) (node (lf 14027448521) (lf 1004393985764278284) (lf 14027448521) (lf 14027448521)) (node (lf 16040927409) (lf 936842191719497770) (lf 16040927409) (lf 16040927409))) (node (node (lf 14027071629) (lf 878296496611885096) (lf 14027071629) (lf 14027071629)) (node (lf 846776247694688404) (lf 7527082322370501181480) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14564368585) (lf 14966718512) (lf 14564368585) (lf 14564368585)) (node (lf 2023667) (lf 1098968476816965668) (lf 2023667) (lf 2023667))) (node (node (lf 999887088878043278) (lf 1117002669690388552) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 869299194305052832) (lf 9150512896649229615148) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 8302034753247350751392) (lf 6272559594774731063308) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3227907) (lf 1062946276330897456) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3457359) (lf 1089541) (lf 1089541)) (node (lf 1044931881915941000) (lf 927840484519739420) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 59928820162629) (lf 9371954905720602493000) (lf 59928820162629) (lf 59928820162629)) (node (lf 8255283307) (lf 6272631656766815633428) (lf 8255283307) (lf 8255283307))) (node (node (lf 11476885643) (lf 86865915133980) (lf 11476885643) (lf 11476885643)) (node (lf 7449403407) (lf 7600869293167915466782) (lf 7449403407) (lf 7449403407)) (node (lf 1745107) (lf 1004410478573158414) (lf 1745107) (lf 1745107)) (node (lf 16846348531) (lf 1310776) (lf 16846348531) (lf 16846348531))) (node (node (lf 945853788618653843) (lf 864785690951942188) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 66524816023593) (lf 8265042157312772997160) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827037) (lf 1004410481794383934) (lf 1827037) (lf 1827037)) (node (lf 136905574121688) (lf 93469628776486) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 352291) (lf 1008919579315667022) (lf 352291) (lf 352291)) (node (lf 97926681115943859833552900) (lf 7822284277342989189172) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 738667308461096972) (lf 1892515) (lf 1892515)) (node (lf 3326221) (lf 9003074054247129382960) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074117765) (lf 3473761) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964941) (lf 954873077803057180) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898132676) (lf 9372081008709192351820) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429788191944845590572) (lf 9002812830075578630164) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13758472325) (lf 116561319460892) (lf 13758472325) (lf 13758472325)) (node (lf 12953460905) (lf 9150485867354883948574) (lf 12953460905) (lf 12953460905)) (node (lf 9003002017000365523092) (lf 1728672) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641320661) (lf 15839002732) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 2080563207) (lf 1008905279020367907) (lf 2080563207) (lf 2080563207)) (node (lf 138551351550132) (lf 9150593959243499175976) (lf 138551351550132) (lf 138551351550132)) (node (lf 6510321749) (lf 15973736558) (lf 6510321749) (lf 6510321749)) (node (lf 1711436586065690716) (lf 6567833617236861780010) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 125906229469349) (lf 1135030262339436640) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893181639) (lf 8265069185507607035956) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 8781442889593360089100) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 130854501072952) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122313) (lf 3309933) (lf 1122313) (lf 1122313)) (node (lf 103915728511141) (lf 1008922871206674460) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405532717255) (lf 9372081032898448162936) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127393965) (lf 1044925284241702948) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 113810124955783) (lf 878307491057238046) (lf 113810124955783) (lf 113810124955783)) (node (lf 31339638464533) (lf 9371954882630858309662) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777863) (lf 1004399485335765034) (lf 1777863) (lf 1777863)) (node (lf 9298276040563618513076) (lf 846773497975144484) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 86871821664394) (lf 1008911880586788928) (lf 86871821664394) (lf 86871821664394)) (node (lf 17114341567) (lf 7600923344060025405484) (lf 17114341567) (lf 17114341567)) (node (lf 794719) (lf 882808890184990728) (lf 794719) (lf 794719)) (node (lf 14093884496544902529118) (lf 1062952877561839658) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 57727112241189) (lf 900806791724777500) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877768) (lf 9150485886046581620800) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040927463) (lf 765699907113009166) (lf 16040927463) (lf 16040927463)) (node (lf 3522869) (lf 1098982775300456510) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 129757942218856) (lf 1335429)) (node (lf 128104447402149) (lf 864785690750451740) (lf 128104447402149) (lf 128104447402149)) (node (lf 99740291179273090748661770) (lf 9371954901322555981888) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608430249) (lf 855787292823371790) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1138699) (lf 3441021) (lf 1138699) (lf 1138699)) (node (lf 7449485351) (lf 9371702681051725103134) (lf 7449485351) (lf 7449485351)) (node (lf 1712335) (lf 950363984375562252) (lf 1712335) (lf 1712335)) (node (lf 15906513073) (lf 11409817642) (lf 15906513073) (lf 15906513073))) (node (node (lf 14027202697) (lf 1008898686447255592) (lf 14027202697) (lf 14027202697)) (node (lf 1098981675319459988) (lf 9297969753449839362088) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16711950553) (lf 14966734898) (lf 16711950553) (lf 16711950553)) (node (lf 2039929) (lf 1071960076413943844) (lf 2039929) (lf 2039929))) (node (node (lf 1319071) (lf 927853686511222860) (lf 1319071) (lf 1319071)) (node (lf 106115489988768) (lf 9150539918246993887276) (lf 106115489988768) (lf 106115489988768)) (node (lf 843877) (lf 81373255860236) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 936852088397889584) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 3375445) (lf 4630585349) (lf 4630585349)) (node (lf 129204227498123) (lf 1135006070465789980) (lf 129204227498123) (lf 129204227498123)) (node (lf 100344237589254090412032012) (lf 7822347340931912024140) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7181262891) (lf 846766899831537684) (lf 7181262891) (lf 7181262891))) (node (node (lf 24740957888523) (lf 94568939094044) (lf 24740957888523) (lf 24740957888523)) (node (lf 3288703017) (lf 9297969747952281223198) (lf 3288703017) (lf 3288703017)) (node (lf 1744981) (lf 1004392886789505044) (lf 1744981) (lf 1744981)) (node (lf 66528306159701) (lf 129754989854828) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 46732801187861) (lf 1008913530458210348) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371210584090) (lf 7822338313941447966760) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 1810587) (lf 1071979319612260414) (lf 1810587) (lf 1810587)) (node (lf 1040507) (lf 8560081975002093977638) (lf 1040507) (lf 1040507))) (node (node (lf 1400995) (lf 1144027568137027662) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 9371810779537410097204) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 90169349013516) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 1098976173398360114) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221798021) (lf 3162467) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 1144024264971190300) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 9298167932724164952142) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726093) (lf 9932570644) (lf 15906726093) (lf 15906726093))) (node (node (lf 1171471) (lf 136352529055772) (lf 1171471) (lf 1171471)) (node (lf 11289920812058490978322) (lf 8265060166213724373022) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 729111) (lf 122606552809508) (lf 729111) (lf 729111)) (node (lf 134706483601589) (lf 7674593222366639472676) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14563942537) (lf 1135006073083625524) (lf 14563942537) (lf 14563942537)) (node (lf 1564735) (lf 9372062974519473537064) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 76974940848136) (lf 6241820749) (lf 6241820749)) (node (lf 139105067180221) (lf 8560081977201117233194) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8412526040113757855906) (lf 1135043458626453624) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13893165191) (lf 9150539922645040398388) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 103363488710668) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 1071961172301299768) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1188989886728839174) (lf 3178869) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 130304812916909) (lf 1117015860944044060) (lf 130304812916909) (lf 130304812916909)) (node (lf 8781650092566125297806) (lf 1004392885984198664) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735119) (lf 801732003874881574) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879440525) (lf 954852741804097566) (lf 11879440525) (lf 11879440525)) (node (lf 11363716797751741530132) (lf 6641602578033813061672) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1827015) (lf 14161362986) (lf 1827015) (lf 1827015)) (node (lf 9298276040562678857908) (lf 8781442902787499622436) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1279072873654468620) (lf 1116998268757762112) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1581121) (lf 9298023798844391161900) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 12617580552) (lf 1843423) (lf 1843423)) (node (lf 115457101795695841518534718) (lf 114360618450986) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 31338833174537) (lf 1008893184392282140) (lf 31338833174537) (lf 31338833174537)) (node (lf 110514274869385) (lf 7822338327135587500096) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 7231862345302922264590) (lf 16040911047) (lf 16040911047)) (node (lf 3359035) (lf 13154877508) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 1335431) (lf 1335431)) (node (lf 97318121808009) (lf 954857684640038940) (lf 97318121808009) (lf 97318121808009)) (node (lf 15772278987) (lf 8265060189303468556360) (lf 15772278987) (lf 15772278987)) (node (lf 128108474212521) (lf 12617629710) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 5033287691) (lf 3359103) (lf 5033287691) (lf 5033287691)) (node (lf 4228210727) (lf 7822194193255813709854) (lf 4228210727) (lf 4228210727)) (node (lf 15101206733) (lf 14966423564) (lf 15101206733) (lf 15101206733)) (node (lf 1071986469257216176) (lf 11812470832) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 936845489046913160) (lf 1134999473395925027) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 12752142502) (lf 7600923341861002149928) (lf 12752142502) (lf 12752142502)) (node (lf 2040025) (lf 127558314950712) (lf 2040025) (lf 2040025)) (node (lf 13872496543863466033208) (lf 107763145932836) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15100813471) (lf 1117004868713644108) (lf 15100813471) (lf 15100813471)) (node (lf 1630403) (lf 9298167914032467279916) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 792721504743063564) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 1098981674983522352) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3539285) (lf 2483200005) (lf 2483200005)) (node (lf 1053936882281627786) (lf 927847081589604380) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 121510062301381) (lf 9150539935839179931724) (lf 121510062301381) (lf 121510062301381)) (node (lf 16846282987) (lf 8707628896098669903892) (lf 16846282987) (lf 16846282987))) (node (node (lf 9887797121270128132100) (lf 105564055535644) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1369129474381414440) (lf 7600923336363444011038) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 102762974726248130400632852) (lf 122606687879206) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867061) (lf 12751994942) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14295408787) (lf 1135014320024813612) (lf 14295408787) (lf 14295408787)) (node (lf 1414197356559417370) (lf 8265069178910537269288) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 1728715) (lf 13154017348) (lf 1728715) (lf 1728715)) (node (lf 16980599027) (lf 11140530214) (lf 16980599027) (lf 16980599027))) (node (node (lf 88253503491431971867082756) (lf 1008922877850550356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7822338331541218279556) (lf 9371846808334429126708) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 765688906225369100) (lf 7315726437) (lf 7315726437)) (node (lf 3473693) (lf 12617924658) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617319431) (lf 3178857) (lf 2617319431) (lf 2617319431)) (node (lf 97318390292621) (lf 1117004865827602460) (lf 97318390292621) (lf 97318390292621)) (node (lf 61028331806735) (lf 9298167936022699835476) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980484325) (lf 107762072190996) (lf 16980484325) (lf 16980484325))) (node (node (lf 43432789794823) (lf 139648916504604) (lf 43432789794823) (lf 43432789794823)) (node (lf 1089970077883973778) (lf 7822347315643144585246) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 778311) (lf 14966620196) (lf 778311) (lf 778311)) (node (lf 136905641205973) (lf 6567806592340562624548) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14496727176) (lf 900825489529700416) (lf 14496727176) (lf 14496727176)) (node (lf 4362592287) (lf 7527082324569524437036) (lf 4362592287) (lf 4362592287)) (node (lf 6241755165) (lf 1044923083607834632) (lf 6241755165) (lf 6241755165)) (node (lf 139104127525053) (lf 846774597889441834) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10847144904496058220550) (lf 1144050657881211000) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259986953) (lf 9371954894725486215220) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 1098981672567603212) (lf 15906676901) (lf 15906676901)) (node (lf 3457325) (lf 1044949469739221048) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13490004103) (lf 3252619) (lf 13490004103) (lf 13490004103)) (node (lf 6936768500368374268044) (lf 1144050653250650140) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523156041) (lf 122604673761288) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040911055) (lf 1062940782262845478) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026924169) (lf 1116982328389730334) (lf 14026924169) (lf 14026924169)) (node (lf 134702859460787) (lf 7600833269868454576168) (lf 134702859460787) (lf 134702859460787)) (node (lf 1777753) (lf 122608164405296) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 8707664933691781955620) (lf 8121147495) (lf 8121147495))) (node (node (lf 10551960965571011592206) (lf 1135012667535679552) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926223028280) (lf 8265042159511796252716) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843297) (lf 127552476479496) (lf 1843297) (lf 1843297)) (node (lf 140204310388927) (lf 134151828045866) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 26940786647049) (lf 774711497837576220) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455598217) (lf 9371864829330008408128) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 846767998940528654) (lf 1908841) (lf 1908841)) (node (lf 3522875) (lf 1071984267280367720) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 8781587035567761784900) (lf 90117)) (node (lf 31339370061833) (lf 927833887449874460) (lf 31339370061833) (lf 31339370061833)) (node (lf 7969930299079227113608) (lf 9371873836529263165504) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751456828358694338600) (lf 846773496498749454) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13490004101) (lf 3473785) (lf 13490004101) (lf 13490004101)) (node (lf 8707709976289488437388) (lf 7379454321087469649950) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858317001) (lf 1004380791624548364) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040960209) (lf 103365502828586) (lf 16040960209) (lf 16040960209))) (node (node (lf 11879424137) (lf 774711497837576227) (lf 11879424137) (lf 11879424137)) (node (lf 134702859460773) (lf 9371720700947792756776) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120967257) (lf 1044957720908464176) (lf 8120967257) (lf 8120967257)) (node (lf 16712130791) (lf 1044925280483213348) (lf 16712130791) (lf 16712130791))) (node (node (lf 105014166282395) (lf 1144021520621748288) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115691421857) (lf 9298077842039919706156) (lf 106115691421857) (lf 106115691421857)) (node (lf 1585320401457315920) (lf 846754804666581004) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9408965512754617893054) (lf 855780690384846896) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1335443) (lf 3359055) (lf 1335443) (lf 1335443)) (node (lf 8560081976655523119240) (lf 864790088797028380) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928551710789) (lf 9371900862525073948744) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150634525732254580904) (lf 87970862792724) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (node (lf 7449436175) (lf 7084360459103108497438) (lf 7449436175) (lf 7449436175)) (node (lf 1712329) (lf 1004399483456716814) (lf 1712329) (lf 1712329)) (node (lf 16577896691) (lf 107762877497400) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403094675) (lf 878300894926897196) (lf 10403094675) (lf 10403094675)) (node (lf 35737953542185) (lf 9371810772940340330536) (lf 35737953542185) (lf 35737953542185)) (node (lf 614427) (lf 1540179) (lf 614427) (lf 614427)) (node (lf 136905708437720) (lf 130852890460196) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 15101075617) (lf 1144026463994478659) (lf 15101075617) (lf 15101075617)) (node (lf 46734143692805) (lf 7379562419573154644020) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925351) (lf 10738565132) (lf 1925351) (lf 1925351)) (node (lf 3195149) (lf 114361021104176) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416811) (lf 1144019866924613660) (lf 59926672416811) (lf 59926672416811)) (node (lf 121509793800333) (lf 9371954907919625748556) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224444023324234301610) (lf 9002803822876323872788) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13758472331) (lf 112163272884252) (lf 13758472331) (lf 13758472331)) (node (lf 12953460909) (lf 9371810767442782191646) (lf 12953460909) (lf 12953460909)) (node (lf 8117540287063797563540) (lf 129757338665068) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 112434528969722038816768052) (lf 1062977066146562152) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 117110136283269) (lf 918833290969448500) (lf 117110136283269) (lf 117110136283269)) (node (lf 139100905971885) (lf 9150539916047970631720) (lf 139100905971885) (lf 139100905971885)) (node (lf 2056347) (lf 1071986468652433516) (lf 2056347) (lf 2056347)) (node (lf 14020088513050675347548) (lf 114360350015526) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 95119098552453) (lf 1117015863829921888) (lf 95119098552453) (lf 95119098552453)) (node (lf 5302198343) (lf 9298077846437966217268) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 792710503989641228) (lf 7315693637) (lf 7315693637)) (node (lf 3473695) (lf 104466221613112) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355835527) (lf 3178861) (lf 13355835527) (lf 13355835527)) (node (lf 103915460059277) (lf 1117005965339246620) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364644900102929465358) (lf 9298276029010826690656) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906480301) (lf 765702107344224292) (lf 15906480301) (lf 15906480301))) (node (node (lf 13892706439) (lf 774708756708950046) (lf 13892706439) (lf 13892706439)) (node (lf 29140480991253) (lf 9371900839435329765406) (lf 29140480991253) (lf 29140480991253)) (node (lf 974871) (lf 1004407181648838694) (lf 974871) (lf 974871)) (node (lf 139104664330421) (lf 93469494558756) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 253979) (lf 927848738507571264) (lf 253979) (lf 253979)) (node (lf 8523341855) (lf 9371756731943835041836) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 93467615510536) (lf 14832804045) (lf 14832804045)) (node (lf 9335178535360133824700) (lf 11408965674) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 26940786663461) (lf 774706000279355420) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485877828) (lf 7600959383852160712768) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892455) (lf 114358605185036) (lf 1892455) (lf 1892455)) (node (lf 3162419) (lf 936853188714823742) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 130855037943876) (lf 1106053)) (node (lf 89464347826477860678565896) (lf 1134999473395925020) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8560262142083443753096) (lf 9371900858127027437632) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257865) (lf 846774596010393614) (lf 15638257865) (lf 15638257865))) (node (node (lf 1646729) (lf 3375485) (lf 1646729) (lf 1646729)) (node (lf 7449485355) (lf 8264898036627138740254) (lf 7449485355) (lf 7449485355)) (node (lf 14027448521) (lf 1004396184787566604) (lf 14027448521) (lf 14027448521)) (node (lf 16040730801) (lf 1044928582776586282) (lf 16040730801) (lf 16040730801))) (node (node (lf 14027202701) (lf 864783498371137576) (lf 14027202701) (lf 14027202701)) (node (lf 1098981675319574692) (lf 7600869298665473605672) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711885013) (lf 116011094655026) (lf 16711885013) (lf 16711885013)) (node (lf 17114783975) (lf 11006312484) (lf 17114783975) (lf 17114783975))) (node (node (lf 999903581619609754) (lf 1117002671837872200) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 106115624304816) (lf 9298086849239174463532) (lf 106115624304816) (lf 106115624304816)) (node (lf 1013431976714764448) (lf 6493920523659648335884) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3252619) (lf 11811618864) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 3539279) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 954862082686615580) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 9298276015816687157320) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742795) (lf 6493992585651732906004) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624500363) (lf 107212987154460) (lf 13624500363) (lf 13624500363)) (node (lf 7449600015) (lf 7822230222052832739358) (lf 7449600015) (lf 7449600015)) (node (lf 1728707) (lf 1004417075643023374) (lf 1728707) (lf 1728707)) (node (lf 16846315699) (lf 104466222415934) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220629) (lf 878307491996762156) (lf 1220629) (lf 1220629)) (node (lf 1405189058732695604) (lf 9150485872852442087464) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1810643) (lf 1004417078864248894) (lf 1810643) (lf 1810643)) (node (lf 2056315) (lf 792724797640802342) (lf 2056315) (lf 2056315))) (node (node (lf 417827) (lf 1117005968225271886) (lf 417827) (lf 417827)) (node (lf 117111747322053) (lf 8265006135112823734324) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 846766899294666764) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 129754184122416) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 1008916274136809500) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 8265096221399022469198) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13429720636300764741676) (lf 97866467393556) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13758734477) (lf 123156241842204) (lf 13758734477) (lf 13758734477)) (node (lf 1450153) (lf 9298059819944828796958) (lf 1450153) (lf 1450153)) (node (lf 729171) (lf 1004393987374891044) (lf 729171) (lf 729171)) (node (lf 136905641320629) (lf 16375873652) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10805747849) (lf 1008905283517022260) (lf 10805747849) (lf 10805747849)) (node (lf 138551351550124) (lf 9298167911833444024360) (lf 138551351550124) (lf 138551351550124)) (node (lf 6510321741) (lf 16376291444) (lf 6510321741) (lf 6510321741)) (node (lf 1711436585663037532) (lf 792726996664057898) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 99517413499013) (lf 1135030264486920288) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503794375) (lf 9150512901047276126260) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 96766418878476) (lf 6778560549) (lf 6778560549)) (node (lf 3195173) (lf 134153036005432) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1188972292462395396) (lf 3342701) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 97318390243469) (lf 1117009263874179100) (lf 97318390243469) (lf 97318390243469)) (node (lf 113813078204559) (lf 14966587475) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298226494919463764140) (lf 1062939682751217700) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 927828394254614662) (lf 900827138461597726) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64325255864357) (lf 9298275992726942973982) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023641) (lf 1004407181917274154) (lf 2023641) (lf 2023641)) (node (lf 9298276040563618382004) (lf 7674638258362913259556) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1279038238836817932) (lf 1008913531800387648) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200686117023) (lf 7822284272944942678060) (lf 140200686117023) (lf 140200686117023)) (node (lf 778319) (lf 936852085713534984) (lf 778319) (lf 778319)) (node (lf 14093884496544902398014) (lf 1071960076816597034) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 31339370061863) (lf 918821190502694940) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135754527527676485861384) (lf 9298059838636526469184) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577798375) (lf 6125057700878335901710) (lf 16577798375) (lf 16577798375)) (node (lf 3178809) (lf 12752224318) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1597573) (lf 3375433) (lf 130857453863016) (lf 1597573)) (node (lf 97318121824393) (lf 900814488306286620) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893214411) (lf 9298276011418640646208) (lf 13893214411) (lf 13893214411)) (node (lf 16712016101) (lf 882808890587643918) (lf 16712016101) (lf 16712016101))) (node (node (lf 1006739467) (lf 3473789) (lf 1006739467) (lf 1006739467)) (node (lf 4228259855) (lf 6641602572536254922782) (lf 4228259855) (lf 4228259855)) (node (lf 123709085556937) (lf 1004407179904008204) (lf 123709085556937) (lf 123709085556937)) (node (lf 15638077617) (lf 103365905481776) (lf 15638077617) (lf 15638077617))) (node (node (lf 14027202721) (lf 1008898681950724136) (lf 14027202721) (lf 14027202721)) (node (lf 12819259559) (lf 9371756729744811786280) (lf 12819259559) (lf 12819259559)) (node (lf 1843417) (lf 14161510456) (lf 1843417) (lf 1843417)) (node (lf 66528306077753) (lf 1098981674178215972) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12953329823) (lf 954875282128011340) (lf 12953329823) (lf 12953329823)) (node (lf 565315) (lf 9298113870836938735660) (lf 565315) (lf 565315)) (node (lf 876647) (lf 738678309214519308) (lf 876647) (lf 876647)) (node (lf 3326211) (lf 1044938479454978096) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3391829) (lf 1409392645) (lf 1409392645)) (node (lf 94569476931722) (lf 1144013269854748700) (lf 94569476931722) (lf 94569476931722)) (node (lf 130305886871749) (lf 8265069198701746569292) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 9002749779680795328532) (lf 16040960235) (lf 16040960235))) (node (node (lf 42334217805837) (lf 107213926793244) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362477613) (lf 9371756724247253647390) (lf 4362477613) (lf 4362477613)) (node (lf 64327135043605) (lf 116011094409236) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306159669) (lf 130854501482606) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10182836931262867980292) (lf 1135001672419213347) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1414197357364789290) (lf 8265060171711282511912) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 1827019) (lf 14966833214) (lf 1827019) (lf 1827019)) (node (lf 1007731) (lf 96768163708966) (lf 1007731) (lf 1007731))) (node (node (lf 1466531) (lf 1008922871206674467) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 7600959377255090946100) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 91268860657676) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 11945836594) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7231862348606289805445) (lf 3228003) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11068532859376786243596) (lf 927853678659469340) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8707854109071898083468) (lf 9371954909019137376334) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726061) (lf 855787293226024980) (lf 15906726061) (lf 15906726061))) (node (node (lf 2080497675) (lf 138549404860444) (lf 2080497675) (lf 2080497675)) (node (lf 12148170899) (lf 9150503881753393463326) (lf 12148170899) (lf 12148170899)) (node (lf 680007) (lf 1004407181514620964) (lf 680007) (lf 680007)) (node (lf 139104933028069) (lf 8560036937906308562980) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10738630792) (lf 1135014320561684532) (lf 10738630792) (lf 10738630792)) (node (lf 532543) (lf 9372080988917983051816) (lf 532543) (lf 532543)) (node (lf 8389369941) (lf 78074452492296) (lf 8389369941) (lf 8389369941)) (node (lf 139104664527069) (lf 8707655929791062081578) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8412490009117514285188) (lf 1144050653250650147) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503777927) (lf 9371900851529957670964) (lf 15503777927) (lf 15503777927)) (node (lf 15638241445) (lf 1062926485121597452) (lf 15638241445) (lf 15638241445)) (node (lf 3162407) (lf 12751192120) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188989886728839172) (lf 3277173) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 130304007577741) (lf 1135030259721961500) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125265038) (lf 1004393985495842824) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718443) (lf 91270202982438) (lf 17114718443) (lf 17114718443))) (node (node (lf 14026924173) (lf 954870333990141982) (lf 14026924173) (lf 14026924173)) (node (lf 11363716797751741415444) (lf 7084324435803647606824) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 2023647) (lf 14966669354) (lf 2023647) (lf 2023647)) (node (lf 2023543) (lf 9002803831672416895012) (lf 2023543) (lf 2023543))) (node (node (lf 10478164980977407000588) (lf 1116999922857476160) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35738356228145) (lf 9371810775139363586092) (lf 35738356228145) (lf 35738356228145)) (node (lf 1827023) (lf 104462731952136) (lf 1827023) (lf 1827023)) (node (lf 140204578889967) (lf 9003074050948594499626) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 57728185999399) (lf 1116979577059786780) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035271) (lf 8265060184905422045248) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 7674584203072756809742) (lf 16040911015) (lf 16040911015)) (node (lf 3391803) (lf 1044949475376562256) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597575) (lf 3244363) (lf 1597575) (lf 1597575)) (node (lf 128104984289445) (lf 1008900880973791260) (lf 128104984289445) (lf 128104984289445)) (node (lf 13893197963) (lf 9150503904843137646664) (lf 13893197963) (lf 13893197963)) (node (lf 16712016073) (lf 8560172033800502018062) (lf 16712016073) (lf 16712016073))) (node (node (lf 5033517067) (lf 3383707) (lf 5033517067) (lf 5033517067)) (node (lf 2886000655) (lf 8264916051025648255006) (lf 2886000655) (lf 2886000655)) (node (lf 15101206733) (lf 122606285078542) (lf 15101206733) (lf 15101206733)) (node (lf 130857723101360) (lf 103366039699506) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 936845490254889100) (lf 1134999476013858856) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 16510337202) (lf 7822284270745919422504) (lf 16510337202) (lf 16510337202)) (node (lf 761931) (lf 1826872) (lf 761931) (lf 761931)) (node (lf 13872496543862660726840) (lf 8781695104366632828964) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 123708011454623) (lf 1117004870861127756) (lf 123708011454623) (lf 123708011454623)) (node (lf 1663171) (lf 9371954890327439704108) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 103364831576076) (lf 1925349) (lf 1925349)) (node (lf 3227913) (lf 12617908272) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 4630683653) (lf 4630683653)) (node (lf 128654337392778) (lf 954868679756480540) (lf 128654337392778) (lf 128654337392778)) (node (lf 130306155323589) (lf 9298113888429124780108) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 9002776801278559600660) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887797121271134789642) (lf 107215269134364) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 106114751766697) (lf 7822284265248361283614) (lf 106114751766697) (lf 106114751766697)) (node (lf 102762974726246480931749908) (lf 122606956314666) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 66528306045013) (lf 936856485370658884) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 117110136283283) (lf 1144008874291871788) (lf 117110136283283) (lf 117110136283283)) (node (lf 11585104751532353863706) (lf 9150512894450206359592) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 2056403) (lf 1044957723055947856) (lf 2056403) (lf 2056403)) (node (lf 16980599019) (lf 855787294433984550) (lf 16980599019) (lf 16980599019))) (node (node (lf 88255274378863047984037892) (lf 1117009268907638868) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 7600977391653600460852) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 846770197829599244) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 104465550524466) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577771) (lf 1135019264605519900) (lf 130304007577771) (lf 130304007577771)) (node (lf 61028197556295) (lf 9371954912317672259668) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906676941) (lf 9003074038853966594068) (lf 15906676941) (lf 15906676941))) (node (node (lf 5301854223) (lf 139646432993308) (lf 5301854223) (lf 5301854223)) (node (lf 1482805) (lf 9150512888952648220702) (lf 1482805) (lf 1482805)) (node (lf 974943) (lf 1004396186532397094) (lf 974943) (lf 974943)) (node (lf 136905641205941) (lf 765702100364902436) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14496825480) (lf 900827140743299136) (lf 14496825480) (lf 14496825480)) (node (lf 8523358271) (lf 7822230229749414133804) (lf 8523358271) (lf 8523358271)) (node (lf 8389369885) (lf 1062937482117349384) (lf 8389369885) (lf 8389369885)) (node (lf 1139548161054703836) (lf 8707664936990316838954) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 11342766215) (lf 1144052854756982908) (lf 11342766215) (lf 11342766215)) (node (lf 57729796874309) (lf 9298276004821570879540) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 12617613324) (lf 16443547845) (lf 16443547845)) (node (lf 3457327) (lf 1071984262045827128) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13490004103) (lf 3375481) (lf 13490004103) (lf 13490004103)) (node (lf 8707709976289488486564) (lf 1144052852273938460) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750412365) (lf 122608164077576) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718415) (lf 11141382182) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879587983) (lf 1116999920575774750) (lf 11879587983) (lf 11879587983)) (node (lf 99517816152213) (lf 7822194198753371848744) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288981) (lf 1004407182319927344) (lf 6510288981) (lf 6510288981)) (node (lf 8523800691) (lf 9002812838871671652388) (lf 8523800691) (lf 8523800691))) (node (node (lf 10551960982613777399830) (lf 1135014321366990912) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223028272) (lf 9150485875051465343020) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738600517712) (lf 129751499767816) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555360443678942) (lf 846774598292095024) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 57727649128485) (lf 810740295393411100) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668906181) (lf 7822347334334842257472) (lf 128107668906181) (lf 128107668906181)) (node (lf 66527500754985) (lf 91268994875406) (lf 66527500754985) (lf 66527500754985)) (node (lf 3350935) (lf 15570796648) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3522881) (lf 114362363281476) (lf 90119)) (node (lf 57728186064937) (lf 954855485616750620) (lf 57728186064937) (lf 57728186064937)) (node (lf 8560226109437932765320) (lf 8265096213702441074752) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282196222757367775272) (lf 7674638246268285353998) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 11342520453) (lf 3506553) (lf 11342520453) (lf 11342520453)) (node (lf 3288686631) (lf 7527028273677414498334) (lf 3288686631) (lf 3288686631)) (node (lf 14027448525) (lf 950340894631034892) (lf 14027448525) (lf 14027448525)) (node (lf 16040960177) (lf 855777398426681386) (lf 16040960177) (lf 16040960177))) (node (node (lf 14026907785) (lf 774711505823563816) (lf 14026907785) (lf 14026907785)) (node (lf 134702859460757) (lf 7084360464600666636328) (lf 134702859460757) (lf 134702859460757)) (node (lf 8120901705) (lf 1062972119417978928) (lf 8120901705) (lf 8120901705)) (node (lf 2040055) (lf 1062939679261130788) (lf 2040055) (lf 2040055))) (node (node (lf 105014166282383) (lf 927851487487967304) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691323553) (lf 9371864818334892130348) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709622460577) (lf 8559928838321111941132) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162371) (lf 936845484885475376) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3408207) (lf 1597587) (lf 1597587)) (node (lf 1044928033423917192) (lf 900818886352863260) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 42336231399437) (lf 9150593976835685220424) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 103364831641620) (lf 1925227) (lf 1925227))) (node (node (lf 10403045515) (lf 3539327) (lf 10403045515) (lf 10403045515)) (node (lf 4228177935) (lf 7379508364282998194206) (lf 4228177935) (lf 4228177935)) (node (lf 1843409) (lf 122608164126734) (lf 1843409) (lf 1843409)) (node (lf 16846332147) (lf 129753110380600) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013707411) (lf 864785690750451747) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023605) (lf 7527172394363048755240) (lf 66524816023605) (lf 66524816023605)) (node (lf 1007643) (lf 1728700) (lf 1007643) (lf 1007643)) (node (lf 1121531563521933528) (lf 134151425392676) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 303139) (lf 1144026468625399884) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 7527136372163099492404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 6272631652368769122316) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 8781695110963702595632) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 918844280247222300) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 9298276018015710412876) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 96766955749396) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835723) (lf 113262784528412) (lf 112711552835723) (lf 112711552835723)) (node (lf 1450157) (lf 7822320294045380313118) (lf 1450157) (lf 1450157)) (node (lf 9003002018649834406036) (lf 130856850292846) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 112434676543674628493180980) (lf 15570567272) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 954862087049461892) (lf 918841538447507508) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105565801316524) (lf 9298113868637915480104) (lf 105565801316524) (lf 105565801316524)) (node (lf 9224371956932425629850) (lf 1099008065611399276) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1711436586065756268) (lf 127554489745446) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 125905692598437) (lf 1117015860944044099) (lf 125905692598437) (lf 125905692598437)) (node (lf 6912811079) (lf 9371864822732938641460) (lf 6912811079) (lf 6912811079)) (node (lf 7315693605) (lf 846773496364531724) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 107764756545592) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3195245) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884139) (lf 1135020364117164060) (lf 130304812884139) (lf 130304812884139)) (node (lf 100949364644900102929432590) (lf 9372063005305799114848) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127590605) (lf 792723705108496420) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13892837519) (lf 878296495940796446) (lf 13892837519) (lf 13892837519)) (node (lf 64324987412517) (lf 9150593953745941037086) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777875) (lf 1062972118746890278) (lf 1777875) (lf 1777875)) (node (lf 134705544077493) (lf 6567833613938326896676) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671579283) (lf 954868685058244672) (lf 10671579283) (lf 10671579283)) (node (lf 8523341855) (lf 7379562415175108132908) (lf 8523341855) (lf 8523341855)) (node (lf 16980353237) (lf 96766150443016) (lf 16980353237) (lf 16980353237)) (node (lf 1139544861982818492) (lf 855787294702420010) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 31338833174565) (lf 810734797835190300) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135164195684672269221896) (lf 7822320312737077985344) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 129751768203276) (lf 7449944167) (lf 7449944167)) (node (lf 3309875) (lf 1062953978281427006) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 134153572876356) (lf 1138821)) (node (lf 97318121824421) (lf 1144006672784883740) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663051) (lf 9150593972437638709312) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 103363622928398) (lf 15638257833) (lf 15638257833))) (node (node (lf 13490266249) (lf 3391869) (lf 13490266249) (lf 13490266249)) (node (lf 4228259879) (lf 9150341752166807830558) (lf 4228259879) (lf 4228259879)) (node (lf 15101206735) (lf 1004399483322499084) (lf 15101206735) (lf 15101206735)) (node (lf 15906709713) (lf 1062942981286101034) (lf 15906709713) (lf 15906709713))) (node (node (lf 11879587977) (lf 954870334661230632) (lf 11879587977) (lf 11879587977)) (node (lf 1098981675319574676) (lf 8264952085320225423400) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1777877) (lf 950367285460631602) (lf 1777877) (lf 1777877)) (node (lf 2089207) (lf 855787294299766820) (lf 2089207) (lf 2089207))) (node (node (lf 999903581619609742) (lf 1135017070347386952) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 106115624304800) (lf 9371873825534146887724) (lf 106115624304800) (lf 106115624304800)) (node (lf 1013431976714698912) (lf 8707529812508821061644) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3285391) (lf 855787295105073200) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 3244369) (lf 1409359877) (lf 1409359877)) (node (lf 368683) (lf 1008905279020367900) (lf 368683) (lf 368683)) (node (lf 59928820162573) (lf 9372062992111659581512) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742763) (lf 6567779561946705330196) (lf 7315742763) (lf 7315742763))) (node (node (lf 7453250302387237781643) (lf 92369915805724) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328850567661961230) (lf 8264952079822667284510) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 1990867) (lf 1071979316391034894) (lf 1990867) (lf 1990867)) (node (lf 9224480056519836713138) (lf 107764757299268) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46731190509587) (lf 918841537910636588) (lf 46731190509587) (lf 46731190509587)) (node (lf 1405189058262892584) (lf 9371846801737359360040) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 1810635) (lf 1044957721847988286) (lf 1810635) (lf 1810635)) (node (lf 8523849851) (lf 846773498109362214) (lf 8523849851) (lf 8523849851))) (node (node (lf 1351843) (lf 1117005970372755534) (lf 1351843) (lf 1351843)) (node (lf 125907840344261) (lf 9150449850652492824628) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925315) (lf 8707601870102859120652) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 130853695766576) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416805) (lf 1117002666804314140) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707800064226900869260) (lf 9150539936938691559502) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110016824868412175078228012) (lf 103364025581588) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 112711552835717) (lf 123158389325852) (lf 112711552835717) (lf 112711552835717)) (node (lf 1581233) (lf 9371846796239801221150) (lf 1581233) (lf 1581233)) (node (lf 729159) (lf 1004396186398179364) (lf 729159) (lf 729159)) (node (lf 139104664576213) (lf 6494001601647080685604) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14563942549) (lf 1008905279020490804) (lf 14563942549) (lf 14563942549)) (node (lf 138551150149804) (lf 9371954888128416448552) (lf 138551150149804) (lf 138551150149804)) (node (lf 8389402717) (lf 16376389748) (lf 8389402717) (lf 8389402717)) (node (lf 139105067245805) (lf 846773498377797674) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 125906229502117) (lf 1144037461594194016) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512007) (lf 9371873829932193398836) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 8707664920497642422284) (lf 15906709733) (lf 15906709733)) (node (lf 3227941) (lf 1540152) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205152082650513412) (lf 3285391) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130304007577765) (lf 1135023662652096540) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297862) (lf 1004379691844468744) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 11007164452) (lf 1957999) (lf 1957999))) (node (node (lf 9597722761) (lf 918841536971112478) (lf 9597722761) (lf 9597722761)) (node (lf 64325255864341) (lf 9372062969021915398174) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728711) (lf 1062972119015325738) (lf 1728711) (lf 1728711)) (node (lf 9150688575524852891828) (lf 8560081973902582349860) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10478164980977407000588) (lf 1116998268757737507) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114325151) (lf 8265006130714777223212) (lf 17114325151) (lf 17114325151)) (node (lf 1040479) (lf 1044938476770623496) (lf 1040479) (lf 1040479)) (node (lf 14093884496544365527102) (lf 1098981674580869162) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 26940786663433) (lf 927828389891653660) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614661) (lf 9371846814931498893376) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 846766899428884494) (lf 15638257863) (lf 15638257863)) (node (lf 3211577) (lf 936856487249707076) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1138823) (lf 3408201) (lf 130857722298476) (lf 1138823)) (node (lf 128104984289447) (lf 918828887084204060) (lf 128104984289447) (lf 128104984289447)) (node (lf 15772262603) (lf 9372062987713613070400) (lf 15772262603) (lf 15772262603)) (node (lf 15638241481) (lf 1044938477173276686) (lf 15638241481) (lf 15638241481))) (node (node (lf 2885787659) (lf 3506557) (lf 2885787659) (lf 2885787659)) (node (lf 7449600049) (lf 7084324430306089467934) (lf 7449600049) (lf 7449600049)) (node (lf 14027432137) (lf 1071979316256817164) (lf 14027432137) (lf 14027432137)) (node (lf 130857723298000) (lf 855780696961564720) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 792721504878035080) (lf 1008913530189774888) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 16577355943) (lf 7379562412976084877352) (lf 16577355943) (lf 16577355943)) (node (lf 16711885001) (lf 116011227922488) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466164312) (lf 12617809956) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15100813471) (lf 954875284275494988) (lf 15100813471) (lf 15100813471)) (node (lf 614467) (lf 9371900847131911159852) (lf 614467) (lf 614467)) (node (lf 942183) (lf 747685508469276684) (lf 942183) (lf 942183)) (node (lf 3350935) (lf 1062952877964492848) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3424597) (lf 2483134469) (lf 2483134469)) (node (lf 128654404575394) (lf 900825483422728220) (lf 128654404575394) (lf 128654404575394)) (node (lf 112713566560397) (lf 9150512914241415659596) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846266603) (lf 90169885884436) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887652997285959254020) (lf 98966985670684) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362477609) (lf 7379562407478526738462) (lf 4362477609) (lf 4362477609)) (node (lf 102762974726248130400632900) (lf 950367283447365652) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329415253) (lf 134153036365940) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10182981059645083369476) (lf 1135001675037114412) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1414197357364789274) (lf 9150503887250951602216) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 2056415) (lf 1004417079266902084) (lf 2056415) (lf 2056415)) (node (lf 1007723) (lf 936839987327336486) (lf 1007723) (lf 1007723))) (node (node (lf 1351717) (lf 1008922875703066708) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 7822320306140008218676) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 6494019602851450667020) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 855787295239290930) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3309923) (lf 1105927) (lf 1105927)) (node (lf 97318390292645) (lf 954875276826345500) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 9298276019115222040654) (lf 1695823) (lf 1695823)) (node (lf 139104127639725) (lf 1098981673104474132) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 43432789794827) (lf 138551552344092) (lf 43432789794827) (lf 43432789794827)) (node (lf 16308936883) (lf 9298077834343338311710) (lf 16308936883) (lf 16308936883)) (node (lf 974931) (lf 1044957720103157796) (lf 974931) (lf 974931)) (node (lf 139104933028053) (lf 91270471270436) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 118757994430600) (lf 1144013272338382900) (lf 118757994430600) (lf 118757994430600)) (node (lf 4362592287) (lf 7084360466799689891884) (lf 4362592287) (lf 4362592287)) (node (lf 6241820701) (lf 765699906710355976) (lf 6241820701) (lf 6241820701)) (node (lf 139104664527037) (lf 9002803834970951778346) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8412526037914533249156) (lf 1144050655733727352) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486430125394151096454) (lf 9150593965840568942644) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 9395699724) (lf 16443613413) (lf 16443613413)) (node (lf 3227943) (lf 936856480001851448) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122439) (lf 3309941) (lf 1122439) (lf 1122439)) (node (lf 103915460010125) (lf 1144037459110920220) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092016033906830) (lf 1004396184519131144) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 103365234393126) (lf 16040943823) (lf 16040943823))) (node (node (lf 10805698697) (lf 1008895937332641822) (lf 10805698697) (lf 10805698697)) (node (lf 103915996995749) (lf 7379472340983537303592) (lf 103915996995749) (lf 103915996995749)) (node (lf 2023623) (lf 1004400585250062384) (lf 2023623) (lf 2023623)) (node (lf 8121147507) (lf 96768029491236) (lf 8121147507) (lf 8121147507))) (node (node (lf 1279072873654419468) (lf 1135012667535654947) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1441187619047669808) (lf 7527172396562072010796) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2089183) (lf 107761266884616) (lf 2089183) (lf 2089183)) (node (lf 140204578889919) (lf 129753781469226) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 57727112241161) (lf 1134993975837704220) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614601) (lf 9150503900445091135552) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 8560027918612425900046) (lf 16577781927) (lf 16577781927)) (node (lf 3440955) (lf 1071971073140834384) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204363) (lf 3293515) (lf 1204363) (lf 1204363)) (node (lf 128104447385737) (lf 1116987273641295900) (lf 128104447385737) (lf 128104447385737)) (node (lf 8634004080183119200394) (lf 9371864833728054919240) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712016041) (lf 129751902421006) (lf 16712016041) (lf 16712016041))) (node (node (lf 9597722763) (lf 3408255) (lf 9597722763) (lf 9597722763)) (node (lf 7449436199) (lf 9150359766565317345310) (lf 7449436199) (lf 7449436199)) (node (lf 1712333) (lf 1004392886386851854) (lf 1712333) (lf 1712333)) (node (lf 130857454665904) (lf 11946688562) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 936845490254889096) (lf 1134999473396146216) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 16510238886) (lf 8265006128515753967656) (lf 16510238886) (lf 16510238886)) (node (lf 1007709) (lf 116011228954686) (lf 1007709) (lf 1007709)) (node (lf 13872496542763149099064) (lf 127554355527716) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1581217) (lf 1135019269370642508) (lf 1581217) (lf 1581217)) (node (lf 1613893) (lf 9298276000423524368428) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 882793497290637324) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 104465416306736) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 1008911876090232860) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 9371900864724097204300) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943787) (lf 93468420816916) (lf 16040943787) (lf 16040943787))) (node (node (lf 81000834017453136196747268) (lf 109962102112284) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879686313) (lf 8265006123018195828766) (lf 11879686313) (lf 11879686313)) (node (lf 134705007206597) (lf 122607358967856) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528305913909) (lf 1062957274937262148) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12147925125) (lf 1144021519279570988) (lf 12147925125) (lf 12147925125)) (node (lf 106115557138605) (lf 9298086847040151207976) (lf 106115557138605) (lf 106115557138605)) (node (lf 1728667) (lf 1071979320820219984) (lf 1728667) (lf 1728667)) (node (lf 17114816755) (lf 1071960076548161574) (lf 17114816755) (lf 17114816755))) (node (node (lf 88255274414891845003001860) (lf 1135023667417153620) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670170696942895236) (lf 7822338320538517733428) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 8707628891700623392780) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 127555295051826) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208302727) (lf 3228009) (lf 11208302727) (lf 11208302727)) (node (lf 103915460059301) (lf 1144026463994478620) (lf 103915460059301) (lf 103915460059301)) (node (lf 61028197556239) (lf 9298276022413756923988) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906676909) (lf 129752305074196) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671480971) (lf 139651063988252) (lf 10671480971) (lf 10671480971)) (node (lf 31339638579237) (lf 8265096195010743402526) (lf 31339638579237) (lf 31339638579237)) (node (lf 778263) (lf 1004399485067329574) (lf 778263) (lf 778263)) (node (lf 136905641074869) (lf 846770199440212004) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1269787) (lf 918839888039215168) (lf 1269787) (lf 1269787)) (node (lf 69823350956063) (lf 8264952087519248678956) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305045) (lf 10738532360) (lf 15101305045) (lf 15101305045)) (node (lf 1139548161054703804) (lf 97867943788586) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15503532199) (lf 1144052852273938499) (lf 15503532199) (lf 15503532199)) (node (lf 44535120437257) (lf 9372062981116543303732) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 8781532961585907662860) (lf 16443547813) (lf 16443547813)) (node (lf 3211569) (lf 15570108472) (lf 3211569) (lf 3211569)))) (node (node (node (lf 110512261111943) (lf 3408249) (lf 110512261111943) (lf 110512261111943)) (node (lf 8707655931444491223180) (lf 6346436652957855711262) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750412361) (lf 1004407179635572744) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773485263) (lf 792727003643379754) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14027071631) (lf 1134996726899245086) (lf 14027071631) (lf 14027071631)) (node (lf 134702322573477) (lf 8264916056523206393896) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973385289) (lf 950367285326413872) (lf 5973385289) (lf 5973385289)) (node (lf 8523800679) (lf 97867541135396) (lf 8523800679) (lf 8523800679))) (node (node (lf 10551960982613777399822) (lf 1144019866924613667) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047669808) (lf 9298059827641410191404) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 130851011411976) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555360443547838) (lf 8707664940288851722288) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 31338833158153) (lf 864783491727163420) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595131529) (lf 8265069192104676802624) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500509225) (lf 846770197963816974) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375425) (lf 15839232108) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 127556503011396) (lf 155655)) (node (lf 57727649128457) (lf 1008898681950502940) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262138234951729288) (lf 9150539929242110165056) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282196222757233557544) (lf 8560081961807954444302) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 13490004101) (lf 3187075) (lf 13490004101) (lf 13490004101)) (node (lf 4228259883) (lf 7600815249972386922526) (lf 4228259883) (lf 4228259883)) (node (lf 14027448525) (lf 122606285062156) (lf 14027448525) (lf 14027448525)) (node (lf 16040927441) (lf 882798996190953514) (lf 16040927441) (lf 16040927441))) (node (node (lf 11879587981) (lf 774711499381112872) (lf 11879587981) (lf 11879587981)) (node (lf 134702322458773) (lf 7379508369780556333096) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272277) (lf 1071979318672736304) (lf 15101272277) (lf 15101272277)) (node (lf 17114783987) (lf 1071946878650089508) (lf 17114783987) (lf 17114783987))) (node (node (lf 105014032031887) (lf 1008916280780783688) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557105825) (lf 8265069181109560524844) (lf 106115557105825) (lf 106115557105825)) (node (lf 1013431976714764496) (lf 6051198665889813790732) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3195139) (lf 1044931877552980016) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3440975) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044931881915957384) (lf 918833285130780700) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 59928551710733) (lf 9298167929425630068808) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449976939) (lf 10738630676) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476787339) (lf 86863767650332) (lf 11476787339) (lf 11476787339)) (node (lf 7449600039) (lf 7527082316872943042590) (lf 7449600039) (lf 7449600039)) (node (lf 696403) (lf 1004407180038225934) (lf 696403) (lf 696403)) (node (lf 16443662515) (lf 134151156957240) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013756563) (lf 864785697394393132) (lf 12013756563) (lf 12013756563)) (node (lf 66524279119913) (lf 7600959370658021179432) (lf 66524279119913) (lf 66524279119913)) (node (lf 104576584825608356753915930) (lf 1827004) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905708339416) (lf 846770199574429734) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 319523) (lf 954876383787122766) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 7600923348458071916596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 6493992581253686394892) (lf 1892547) (lf 1892547)) (node (lf 3293453) (lf 127555160834096) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964965) (lf 927851479636181020) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306960629901) (lf 9372062994310682837068) (lf 130306960629901) (lf 130306960629901)) (node (lf 68726792233005) (lf 801722101290909716) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11610988677) (lf 116559171977244) (lf 11610988677) (lf 11610988677)) (node (lf 12953460905) (lf 8265042151815214858270) (lf 12953460905) (lf 12953460905)) (node (lf 9002984002601856041108) (lf 1310803) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104933028083) (lf 1099008062188847212) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 2080563219) (lf 927848737702264884) (lf 2080563219) (lf 2080563219)) (node (lf 1135012671898681516) (lf 9371900844932887904296) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1810525) (lf 15839518828) (lf 1810525) (lf 1810525)) (node (lf 1711436586065756252) (lf 129753513033766) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 99517145063557) (lf 1117015865977405536) (lf 99517145063557) (lf 99517145063557)) (node (lf 4899528711) (lf 7822347327737772490804) (lf 4899528711) (lf 4899528711)) (node (lf 7852564549) (lf 8707655913298387664908) (lf 7852564549) (lf 7852564549)) (node (lf 3522847) (lf 129754989428792) (lf 3522847) (lf 3522847)))) (node (node (node (lf 891803995215036551) (lf 3244397) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 130303739125901) (lf 1144027563506122780) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644899552838074382) (lf 9372081019704308629600) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127590573) (lf 103365100175396) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 113810124955787) (lf 864780749256523806) (lf 113810124955787) (lf 113810124955787)) (node (lf 64324987412501) (lf 9298167906335885885470) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827033) (lf 14966636582) (lf 1827033) (lf 1827033)) (node (lf 9298276040563618513108) (lf 792723698129174564) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10671579275) (lf 954870336271843392) (lf 10671579275) (lf 10671579275)) (node (lf 12953575583) (lf 7527136367765052981292) (lf 12953575583) (lf 12953575583)) (node (lf 16980353229) (lf 9127264264) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 936852087995236394) (lf 2089087) (lf 2089087))) (node (node (lf 22542605918217) (lf 864777994168942620) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527523827993837576) (lf 8265042170506912530496) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7047274535) (lf 134149814779916) (lf 7047274535) (lf 7047274535)) (node (lf 3326259) (lf 1071961177536184382) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 129756331606096) (lf 1204357)) (node (lf 92919941079177) (lf 810742494416699420) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302231115) (lf 9298167925027583557696) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915977) (lf 1044913185855307790) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13490266249) (lf 3416479) (lf 13490266249) (lf 13490266249)) (node (lf 3288653839) (lf 9297915704756752678942) (lf 3288653839) (lf 3288653839)) (node (lf 15101206735) (lf 950357387305697292) (lf 15101206735) (lf 15101206735)) (node (lf 15906709681) (lf 1098971778305130538) (lf 15906709681) (lf 15906709681))) (node (node (lf 14027071625) (lf 1008898681950502947) (lf 14027071625) (lf 14027071625)) (node (lf 1098977826827436180) (lf 9150395800859894513704) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101272265) (lf 1062965522482430002) (lf 15101272265) (lf 15101272265)) (node (lf 2023655) (lf 1062952877159186468) (lf 2023655) (lf 2023655))) (node (node (lf 999903581552459918) (lf 1144024269602144328) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115624206496) (lf 8265096202707324796972) (lf 106115624206496) (lf 106115624206496)) (node (lf 1013431976446263456) (lf 9002677717688710758412) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3293443) (lf 882808892869345328) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3293521) (lf 2483101701) (lf 2483101701)) (node (lf 876587) (lf 1116991671687872540) (lf 876587) (lf 876587)) (node (lf 59928551661581) (lf 9372081006510169096264) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255299691) (lf 738671706507608084) (lf 8255299691) (lf 8255299691))) (node (node (lf 1155085) (lf 107213658325020) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 9150395795362336374814) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 14966439950) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 127555966599272) (lf 2007157) (lf 2007157))) (node (node (lf 46731190509573) (lf 1008900885470511148) (lf 46731190509573) (lf 46731190509573)) (node (lf 4228276267) (lf 7600977385056530694184) (lf 4228276267) (lf 4228276267)) (node (lf 2056413) (lf 1062972120357503038) (lf 2056413) (lf 2056413)) (node (lf 1024123) (lf 7674638259462424887334) (lf 1024123) (lf 1024123))) (node (node (lf 1368227) (lf 1135020368882270286) (lf 1368227) (lf 1368227)) (node (lf 125908377215173) (lf 9298023803242437673012) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 9002749775282748817420) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 134152230699056) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416781) (lf 1135017065582231580) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898132620) (lf 9150593980134220103758) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484331) (lf 1098959680723943444) (lf 16980484331) (lf 16980484331))) (node (node (lf 918828891447050372) (lf 136350381572124) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466419) (lf 7822338308443889827870) (lf 1466419) (lf 1466419)) (node (lf 974937) (lf 1004399484933111844) (lf 974937) (lf 974937)) (node (lf 139104664576181) (lf 747687701855387684) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14563844233) (lf 1008913530995081268) (lf 14563844233) (lf 14563844233)) (node (lf 1135012671898681516) (lf 9298275998224501112872) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6510321693) (lf 720652915320127496) (lf 6510321693) (lf 6510321693)) (node (lf 139105067245757) (lf 7674638261661448142890) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6641602578041397330052) (lf 1144037463741677664) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503843527) (lf 8265096207105371308084) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 97865930522636) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 1062953972912341048) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205152082650513412) (lf 3482023) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103915728511117) (lf 1144030862041055260) (lf 103915728511117) (lf 103915728511117)) (node (lf 8191291231262545068174) (lf 1004380791356112904) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735147) (lf 765703206855852070) (lf 8523735147) (lf 8523735147))) (node (node (lf 10805698701) (lf 927848736225869854) (lf 10805698701) (lf 10805698701)) (node (lf 64324987297813) (lf 9372080983420424912926) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023635) (lf 1071979318270083114) (lf 2023635) (lf 2023635)) (node (lf 9298262528114529304756) (lf 8707655926492527198244) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1279072873654468628) (lf 1116998271643877440) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 139650863194270) (lf 9150449846254446313516) (lf 139650863194270) (lf 139650863194270)) (node (lf 778271) (lf 1098981672299167752) (lf 778271) (lf 778271)) (node (lf 14093884494345342271550) (lf 12617859114) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 57727649128487) (lf 954849988058529820) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595147973) (lf 7600977398250670227520) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 7010501416418004992014) (lf 15638257831) (lf 15638257831)) (node (lf 3309881) (lf 1044942878306795588) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1204359) (lf 3424585) (lf 134156257230956) (lf 1204359)) (node (lf 128104447402121) (lf 927836086473162780) (lf 128104447402121) (lf 128104447402121)) (node (lf 13758980235) (lf 9372081002112122585152) (lf 13758980235) (lf 13758980235)) (node (lf 15638241449) (lf 1071960074937548814) (lf 15638241449) (lf 15638241449))) (node (node (lf 5033271307) (lf 3539325) (lf 5033271307) (lf 5033271307)) (node (lf 7449485327) (lf 7379472335485979164702) (lf 7449485327) (lf 7449485327)) (node (lf 14027432137) (lf 1098994316951322636) (lf 14027432137) (lf 14027432137)) (node (lf 130857723297968) (lf 1062946279820984368) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 936836692953890952) (lf 1116985077504344104) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 16577454247) (lf 7527136365566029725736) (lf 16577454247) (lf 16577454247)) (node (lf 1777865) (lf 122608297689144) (lf 1777865) (lf 1777865)) (node (lf 13872496543863466164280) (lf 104464611000356) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12953329823) (lf 1008918479804039244) (lf 12953329823) (lf 12953329823)) (node (lf 1614019) (lf 9150593961442522431532) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 765699906978791436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 1071960077219250224) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3490133) (lf 4630618117) (lf 4630618117)) (node (lf 1053936882281627786) (lf 918839882200645660) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130305886871693) (lf 8265096220299510841420) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726059) (lf 6494019607249497178132) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887797112474035109892) (lf 107214463729692) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 35737416605737) (lf 7527136360068471586846) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762089264516544363790356) (lf 1062965520469164052) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727597867093) (lf 1540256) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12147925139) (lf 1135001672419401772) (lf 12147925139) (lf 12147925139)) (node (lf 1414197357364723738) (lf 9371864816135868874792) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 1826971) (lf 1098994320709419076) (lf 1826971) (lf 1826971)) (node (lf 17114833147) (lf 1044926379994841126) (lf 17114833147) (lf 17114833147))) (node (node (lf 29140078370853) (lf 1008922871206674499) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172896167502018) (lf 8265042163909842763828) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 6567806579146423091212) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 1071960077353467954) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1006706695) (lf 3342691) (lf 1006706695) (lf 1006706695)) (node (lf 103915728511147) (lf 1008918473160097820) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535523139599) (lf 9150593983432754987092) (lf 44535523139599) (lf 44535523139599)) (node (lf 130307900154029) (lf 12617678868) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2080497671) (lf 139646432731164) (lf 2080497671) (lf 2080497671)) (node (lf 133602810945683) (lf 9371864810638310735902) (lf 133602810945683) (lf 133602810945683)) (node (lf 679959) (lf 1071979317867429924) (lf 679959) (lf 679959)) (node (lf 139104933028021) (lf 6494019616045590200356) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14496825492) (lf 1144021519816441908) (lf 14496825492) (lf 14496825492)) (node (lf 8523358271) (lf 7379508371979579588652) (lf 8523358271) (lf 8523358271)) (node (lf 8389369933) (lf 103364831543304) (lf 8389369933) (lf 8389369933)) (node (lf 139104664395965) (lf 96768432144426) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8412526040113556504708) (lf 1144050653250650179) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 9298167918430513791028) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 1062952875548573708) (lf 15906676933) (lf 15906676933)) (node (lf 3457321) (lf 13153894456) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11342520455) (lf 3342709) (lf 11342520455) (lf 11342520455)) (node (lf 130303739076749) (lf 1135043453861691420) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 1004399483054063624) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 1044926383753330726) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879440521) (lf 1008913529518686238) (lf 11879440521) (lf 11879440521)) (node (lf 103915996995733) (lf 7527046293573482151976) (lf 103915996995733) (lf 103915996995733)) (node (lf 1108007568621060294) (lf 122607358115888) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 8523817079) (lf 801730897383931940) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302559) (lf 1135012670153392192) (lf 1302559) (lf 1302559)) (node (lf 1441187619047669808) (lf 7822320301741961707564) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1826975) (lf 114358336749576) (lf 1826975) (lf 1826975)) (node (lf 140204578824383) (lf 130853293113386) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 31339370061861) (lf 1144001175226662940) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107132035269) (lf 9298077853035035983936) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 90169483231246) (lf 15503777959) (lf 15503777959)) (node (lf 3506491) (lf 13960183888) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335435) (lf 3391821) (lf 1335435) (lf 1335435)) (node (lf 792726454291169416) (lf 1135001672419213340) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1679437) (lf 8265069196502723313736) (lf 1679437) (lf 1679437)) (node (lf 15638012073) (lf 130851414065166) (lf 15638012073) (lf 15638012073))) (node (node (lf 10403029131) (lf 3441023) (lf 10403029131) (lf 10403029131)) (node (lf 4228210703) (lf 9297933719155262193694) (lf 4228210703) (lf 4228210703)) (node (lf 15101206729) (lf 1004393985898496014) (lf 15101206729) (lf 15101206729)) (node (lf 129757943038128) (lf 12617777208) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 936845490254872712) (lf 1135014319756378152) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 16510337190) (lf 9150449844055423057960) (lf 16510337190) (lf 16510337190)) (node (lf 761883) (lf 130856850522222) (lf 761883) (lf 761883)) (node (lf 1121531563521933528) (lf 9003074047650059616292) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1843361) (lf 1144026463994478627) (lf 1843361) (lf 1843361)) (node (lf 46734412161093) (lf 9372062976718496792620) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 1044923083876270092) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 107763951239216) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3490139) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 1116998268757737500) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323533) (lf 9150593979034708475980) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846250155) (lf 846773496901402644) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887797121271134789636) (lf 109964249595932) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 11879686313) (lf 9150449838557864919070) (lf 11879686313) (lf 11879686313)) (node (lf 134704470204565) (lf 14966816928) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329300565) (lf 13154648132) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14295408773) (lf 864790095440904244) (lf 14295408773) (lf 14295408773)) (node (lf 139101174472885) (lf 9371873823335123632168) (lf 139101174472885) (lf 139101174472885)) (node (lf 2056395) (lf 13959323728) (lf 2056395) (lf 2056395)) (node (lf 17114816747) (lf 12617826342) (lf 17114816747) (lf 17114816747))) (node (node (lf 88255274414894044026257412) (lf 1144030866671910996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172895966150788) (lf 8265060178308352278580) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 93467883945996) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 129754318340146) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355786375) (lf 3309929) (lf 13355786375) (lf 13355786375)) (node (lf 95119232770189) (lf 954876376337989660) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465414) (lf 9372062998708729348180) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484301) (lf 134150351650836) (lf 16980484301) (lf 16980484301))) (node (node (lf 13892706443) (lf 756691601501478942) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579221) (lf 9150539910550412492830) (lf 31339638579221) (lf 31339638579221)) (node (lf 974919) (lf 122606687027238) (lf 974919) (lf 974919)) (node (lf 139104664461525) (lf 8707628904894762926116) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 2080612379) (lf 918841539252813888) (lf 2080612379) (lf 2080612379)) (node (lf 516127) (lf 9150395803058917769260) (lf 516127) (lf 516127)) (node (lf 15101305037) (lf 90169080578056) (lf 15101305037) (lf 15101305037)) (node (lf 1139548161054572732) (lf 103365501976618) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1035920284480454790) (lf 1144052856904466556) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729259970569) (lf 9372080995515052818484) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 107761535320076) (lf 15369543845) (lf 15369543845)) (node (lf 3244337) (lf 15838576696) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122437) (lf 3424633) (lf 1122437) (lf 1122437)) (node (lf 8707709976289488486540) (lf 6641584558137745408030) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750395977) (lf 1062972116733624328) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144045712696983758) (lf 801734202898137130) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14027202703) (lf 1135014319085289502) (lf 14027202703) (lf 14027202703)) (node (lf 134702322573461) (lf 9150359772062875484200) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120901717) (lf 1004410480854859824) (lf 8120901717) (lf 8120901717)) (node (lf 16712130803) (lf 103365099323428) (lf 16712130803) (lf 16712130803))) (node (node (lf 10551960982613777367054) (lf 1144019869408149568) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 175926222979120) (lf 9371846803936382615596) (lf 175926222979120) (lf 175926222979120)) (node (lf 1585320401457348696) (lf 134149546344456) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1148555359906676926) (lf 97868346441776) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 57728185999397) (lf 900812289282998300) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035209) (lf 9150512907644345892928) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282196222757368004648) (lf 8781415869095107444750) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3408193) (lf 15973449838) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p39072 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27e40b087310ada1abc36b86dd16022bec2a9915515e6109453e849321ee2bf2249c571224910962a985190ada43e489584a70f7620dc41f8173097212ec293842509f613f457b8afd09262bd28aac6dd15f6129c36b8b010aa61b6c28c81610e62066c357890506ae4354888888b112a133c44d884d0fe220dc19a84b9059e04ac0ac83090086074a8a9d01f22a30de48a7c84b109a200a8a6c5150c361c9a8a5d10d106545264219147913622628a2c61b0d3d450e2b3865f0ec145060989118a27f210c80f510986ba442289ec16f22561eea0cdc19b15f61b5436e834ca277142c2ae858aa2731dac44c889b0ffa0de289bc54d21aa444444684cf111e21142bf51358e0a1b2428583690e4e1df43c085e90a8643c2899c571220544c61e48408a25f223c44651298ade0d540b1817aa237224441a84b8a203211480f419b8d5e445c88d910115fa14448928a7d0336440c894512d906e44ae42688950e8d44a60ab8305069944964fc91250a221554253815f21fa12e427e8af50342449e250858ea24b144409591238342055a890c3eb102b20cc4478814a20327e42aa84a70d5e13ec88084b902622bc436b8b010e5e447e3a39041203d440627d9101160627e42aa8833111e21142b6857ea1f304ac28c90f8a23b20cc447884509f615b42aa857ea23727e42aa84a70d5e15dc2b88a7d15fa057c27d911b21fd20d64408834a23715dc53e84e7222e4404581812b02ae0e0c1b18d32a2170d7488551198aaa44562539114a22f0d2c36b8344a22b13ec25c9113a09a407a888c56d0e5a43543b5910f911a4436447889ca21715b42aa84a70d5e057c8848b010dae2bc4098816f0f6a1edc44788810f8220d40bd84d1097144262b6872d220f4354446888f0f822274882c17b09c61daa880c7010aea440458086d70e9e0d141b4877ca207144487151018e820d3487dc6cb0db643ea87fc4b921fb20d444087b702dd43ee3808905121214648798726a1f3064c0ab50f789f643d63a3857f2083410444650f38e0215d430485b50e7e19cc3bd50f189521b6482985b4a1df1abc3a350ed8d8e1b4c2da47c5909a1f12875c35102f543a63828722a1cf410c0b750e5911e1ed2871c5610b15438628c8156a1bf212c4268884a1bb0de486dc7bf21b3226c3fe50d78e1a0c6a86ac72d0e8d434e3df90d191361eca834c57120d1433e2858722a19b059c0c541bb807a06ea865c5630756130a2fbc0a120d517d62fb85f509ed4326386877ca16313dc2fb90b08b5f16bc2d1805d03bd431e02380cea18b176c25f86f0a18717441fd8622847306c405082630471430631b80a104ce08e2847d08f0f9542fe3aa85d50cd542f60548544a17718dc11a50b5836642d285cc5db0dd142de2f782152121161627484eb0b0942d609282ff20dd42ce2ae84c4a16301940ef50af814e08da1d4c393085e0ea2407c841101d42b62218544a15718b432650a98bd616d2853c259047142961e68026a147025405e50a1872612cc1d3509f812602d284ec4b30269415628484f690ef013c25f81448f2b013c82a47298f2a21da390c72109d61ca242ec87910b91e8e44487a2a1371e1400447878f0e002284cc63f0a89425e43c8866877f0e5c22283bea12b0e4c2e384b3075121d60d6804d0602075a219c441086615123f1c8870fc521ce29f844e90c71e4443a47658c4e1794324859710c6221c428475d8eba14bc3b2486d872e0efa406c06509ed1eb6406886d10e51e36090880d0f1a1eb409a5093835a012413a81cea12301840ef508f91121f72836c1ad20d921ae3ca886a8fa7221c3e9508d835a01442ef81d48fab218c325478b8f161f5242bc5970f2a215a845c6a70dd1114e10681ad2116074c2cc859b08a5422e005800d03be168c11b50898c6e08da843c7e3110e1faa842c39700a2177c1dd5083872e01442ef83bc8f5f04d43c8c7910f5d001e0d581f3000d102e2b18448800f102c00382d088a7077c00a8236889b114c296844ca103105c227507f8c9a41f605e907b90d21e9e42087a6a0f31e9483bc879101541d60d680510bbe074a839c8670f9b21e43e650718c8202ac11c506f8d4e0b62836c5dd0d4e0b6400781d690a71e2c4298596a0d718f411b50698aba141c2c4506791361efa832c6a705fa1bb2831c0ab0a8941866b387131afd417e0538637047541762f986330cfd16162b885850ef614fc236505b910620664378818a0b3006c00585db077940f62b884a90a0e13da67fc57320790fee1fd83ef09ed33f667f8cfd09ed32466488c9309ed415e31f8236a04340840c78167004d102e2f381d8880b102c2748404a0ab0e5c25f85db077d414e31d86390a89414628b8158a09f145c0ad504d908a181e44788328c0b181c2c88604a097059c056504982da411e41a88810f6d41162a7816d0afa410e3da9041911e2112218c40f086140fe0a0815889bb138c26e876aa07b0f24239503b8aba158457044938ae2124c2af8586a073104c22450378d560b6281ac63d047540ce386836ea06314640ad502f8ade058c398817d205b1dac815c7c5109a228a814c70f0b69409e0b08334a04b02a411c50238c5a1922810c165031d199e19283788cab195433385b4a03f15a427d85490afd407604f80a30a89406e2d7859b009a075a80cc1a50375) (ReplayFast.packedGroup 6 0x27e40b091d90ae21e140cd8aff21c60cfc27c850715e22bec8f7c1310aaa1af487f51d382c247643c2819b15fe0d441b48367160629f437b9105205e226c06d87b315f2123c8348afb0aaa144c8e98156a3db223c43e51eb8f76213444a51e98e5e478635c8746a05b40b40bd51df8e1a47828ecc9f90f0a2bf40cd8aff0a0615a42a7857f1086211444d888f0f6a22340b091df14fa4414581870d06d247848ec51e783362bfc386836923c22c0439787470d6e2bec254816102de04ac3578575098a4796297877ca3c714340ab51e18aea46a2882c7312209477e0b0878503362bfc28185690a9e15fc422888f111a1ed4421889b1076208c48289090aee0d9c885818d0a5214f406891df16021cbc3a4874702de05c435786b702562bec26284c909d6142418f8af500c246441da8af708fe109c29380e509a6118457c51df82c2066c57f85030ad2153c2bf8845111e1ed43c28367071a0cfc0b78af1025604c40ab850d15f5474e095816ea1b7129c35b84b8920f1bdc1ab91389067436c1be47858f0a15c441991a0920743641bd47a186a60de23c2c9f915fa474c53e815f03362bfc2b48af3234a211c4408817109621344018845111e1ed4421889b0f7e153c2818903120e477c0b78171015e00cc0a9815700d2022c2868af515f604b41aa912902fa0dec270814901a2024c157800902361e1423b888707ca1e841cf80b8a3bf066c57f91dd8ad24694422888f0f6a153c8edc12b21f5474e0cd8aff13f215a48d28845111e1ed4421889b1132153c2bb90fb0256467c0c5818d219a0594482890901c2009c8e0c07f02a5467e0cd8aff06a20db458186f7233d20ce2a3819b15fe27e441991c10aba158453e8afb1602057c27f86b721fe04ac28981568a5314c4294818a9067066c57f89f915fa15a457991a5108a223c44687b50a8e474c53e815f10664766580816f0256055c2868afb23af1adc8aa4ea386b20de2419c19b15fe15a48d291d314fa057c4238881102e211444788330a06151c48485670aca2bdc57d84a723ae04ac0ab81530a2e01a403f8af5077211fc1cf8ea307d61c4c25a51d783362bfc873c56921ce46928eac08b209d474e298852903160db45818161231547462b891a0a39f181c43e51cd80fe01d401351cb859a0e428e4c325238f1af438c51c58aee144c871815b02ae0d3409e9192a387056c0ab8041232547062bb819b15fe14c42a3855d0ac2062c57d8b0106a20db435b8b03237f1bdc88850f58ad2140c2a690f4a37b223c3f951bb894e0e7c25a51b9a28e21ea8dbc7070e1616d28dac50d098946c644091b0a36715c424f850f0b0d46c6423857e900b201c40251af914220a64378828a35b197c8d5c49d089d46a639b877ca34f0cfc1c851a58a06153c2bf51a38ed645242bf51a1894a16328cfc7310ed546760a084c4a20b0d8c0b19104a33740740135199892211ca24cc55f0932161a8cbc6130b6a193c39d875aa32b174c0e850d182be1cb41b1816f21a244128c9c57706ce464402d818ca32315dc1b3910b219a0594013419b8a32066c874518f9132226c3d9816ea31b1594262518b8e62461a8c4c2cf0635458e3fe8803113621343df884b22c605ea859c4a92165461e1ab856d230d1f1e40387c6a30f210c425889b109a1fc444c8803066e1db4145837aa30b3a7c75a82eb1ccd460e2a1875ea3031c0c37f85b4a1bb43740bd517f8ffa200c44d884d0f7e212c0bd851f0afd436686c8898a2fb0b94736517b8e0245e628c8722a2ef19ec23651758aea0dac0c585430ef9449689287bea2e71cfc39e85b4a2e315a423f857ca2df0a8c7cb516d81ca11ba8b5c4a90ac613128b4c4a90989459e1d584c0a2cb200c3e2817ca2bf02bc0b851598952130289ec84d109543ee0b0816ea1e7184c87944938f7e226c212c7fd06f5066e8af8a7d0ade1094581819b0e6e2c0487d8af3227a1abc0cf89f915fa124c8ac888d111e1f04422912922c713442bf515f832244f20cdc42516061c042ba819b120a1dec8af859d0d961a9c0e88af122c33ee478a82dd1f99457e28c842516061c044828909226e45762e78726a2b71b2c36d85b4a2b31cac3a3513b8e0215d436386d30e6e44ea87dd13d21f6064c53e50fba1f627e289ac56f06be05ea87dc51921f62bec36e86d5226a2c0287dc4251606124c0b1913d0d5e068457e84fb21fe04c487d8af0a1ff129c87f5135884a2c0c3a087010aea241448483690efa14bc35291350e4e173c3775157908a223c44691558e5e1d1a89ec19b1d6d44ee3bd91378ce619dc2da51098ada4422892c89b108544162b69104a21715dc1b3818aa21315fc421889b220b1efc44c9104a16315b489b44938aaa156c57d86d5160110964fc86af0a321094578849315e60d5c8588afb094e1554098910b223229f457e8577032a438c58090d522222254267884d106e12e2858c3570a32058439886af120a12a436a8b010ab64354888888b0de6226c3f89027059e0c748838a7d0aee42c2883c55b2211124e4fc81610e6215b4357849315f61b54580855b224a29f41b19106a25715c489d51258ab614640c98157025644f288ec84d0f7605ba87cc16701ba0622249c9f9084a2bc40cd8131092629f40c990f786ce0e32249c9f90aaa129c357849315fa13ec88e84b8884b)) (q (ReplayFast.packedGroup 6 0x48f642790fb0f7b201c3de47bf89f2144c3df856924b146ce39b91e724be2dea3dfd26316f1162e87f81430b16495c93787bf2366058491e8329172d48f68d98a9b06aa1cdc2ba923c8f7f1cdc2b4854f23ce2a7491f816106aa49043df889b0f6643ec095808b02b149c632785b4a4df43fc2c5923924ad49b60c892678116055292bc14324ae46ce2b091b2a4af495c5cb8b9f0e620d5c8c384cf09f624145c8832321ba2d7a92bc32923ce241c5cd458ba4ce15d42c592670e6e15d40a190ff24ae2e5c0b0832924722a6c1aa923da47a15bc33d8b87056a459606d9164a4d7197c8a1875b068a49a636786e1226d499e0a190ff24ae499c5bd8b7f0652241e2b68906a4cf050c87f926324cb15c42c5c5610b15241e3988906a4c72e5c5cd85fd0a0a0ca437b873106ae498638d887b1133226c2b688990ed5496e2b890e2a4af15a492d873724be495c5bd525f82c21c342ba85690efa1dec1a8867b24be210c425889b109a1efc40190c91602490654e92411711497e280854f0ad246942be847d1711496e92d8b7b16fe49762819186a4b715a42809259a30e2e7c92bc329234a4956425884d10061e828c3c1610a9e15a439891870afd494e86f871aa4a3197c3ae524f8e0a443636b87228fe746a488687f2a49b153c398922f82c20d8c884d10913f3134426789f8a1ff48bc87f8b6d220715c40cf9102a497146489cc70122761c8a87fc54f245e14640b0924b16ca186c251808b248e10245aa84f522721c7c35786d516d613ec87f524b8a9e14640b085010e0a1c8c35786d70daa2d545b5913921fd49263828726a27304ac098913916d5491e36b8720a48706442bb80e5031205940b391cd20612bc62b687310dee1c6c578887aa45f48bc5b7924316da49162b885610a26162e0cf858aa48705842a78a9524762dcc2818737152a15bc91f8b6924861efc44d88430afa11ec23e8b6716ca159c32f914301161d6c1a2830520a1490e39b85750ade1c343be83512483036c0be523f8aea19ec91ec70d0ef548ee281873106c644228b6c5770792122c8b6522fa45e2dcc91cc737219148de422888f0f6a05c291ac50d21b943262bb836d219148ce4118812a3531cc42b691a8a463032401344b7894e12da917d1fb245e2db28d8d1b110fd48be5b791e58a06153c37b87310ada4792916c2b5028548ae29c84f6a45315bc1be87fd1002226c44087bf10fe05ec913c4e30e35489687287fea4470ca41be5165a2ca0dd2910c50b2271487e35786d5171e48762aa90fea4371c9c2f684f6a4331abc36a8b95242f04c487f52158e021c8a909c13102dd4846173816ea41f1f943c7c00910821e3a86ec6e321b941ae0d8906aa36b12a42b291b4a1d715bc875520da0ea1012905c08b09460472875c6f309c643ac18d5209815e0462903c4bf080948161048d5ea40702bc0b65201879245da8ffc5170116047c08e809d019e011c0aa51fd909a20da411c89b104542260d89088a3f715848d0c571032a46828fcc5250a3a05ba8fbc12b02622e3c89cc4a92271479e19491e6a3eb129c27f81310d7a155425c51678952459a865c4a9219547ce427880506fd47b62b491a5229f453c33351e78ad246948e9c84b109a200c58143ad875a11328e2c5670cbe1d6a8cec7030c121c7a8c6c5670eb513061d784c0a05b1b5c3ae902d0e4544e636a918ca1bb12a42b2919c99ff15dc0c8818902b6055c06e8cfea05b1964327918099ff04dc8e64b03856a0dfa580c32915f92bfe2448cfe95fb0ad41be47db90de1f6a57dc56f21b92be6254919c8f0b47b444641438286067c3c24af78cce47a457ad12f0ffd29f61b189f98ada40b2484d1cf0e3124162b69138833705048e941438f0a066c57f890512122bf42b4850314fa050c1c191c5160615d438691df0f021df4580866d0a5e14ec395854d21ea15fc35786b71086211457d889b111e208c41d87b5111a27e48f3874902c214240b78171063e2bd409585f3099245cc1d98af7084e11fc293867b09a6117c57c51e58afe210c578c89b113246a2368c72d23b1050e4fc8a7d03362bfc57e91c516060da48ef8b010a9a140c2b4857f108a223c44691e915e21cbc3da870d0aea05848f3816f09ca43d409586af0d6e0c4457d907523ca132209dc13b061a1b4437285b48277050c09d8026a3b31ae487a51c595fa066c57f85030ad227e42a7857f1086226c44c86f70e6246a61b0876aa33f13d418d4af38826151253ed1a90696066c57f8afd0ad227e48d28af316061c342ba873702c21df439b8843113622643df870d0aea0d448cf8a7d02fa036c57c867b0ef52bce0cd8aff15fa15a48e28af2a353066c57f8afd0ad227e42a791a5108a223c3da888d21f604ac8d48b0123d2455435b8af10d5e2bec8e9c4a90a1a0c4483a84c6a3534764386857523a646a28f8c6cd0b6947660cd8aff15fa2bcc2b48b03238b1bdc39883572389474e8e98b0306da29f40b1857506a2066c57f8afd15e615a448289f90a9e46948b1884306f6226c3df817d01a2036c144829715f219ec248847120e23daa8e9c35103362bfc57e85690dee1cc48e2c76b1132226c42191a513f1468e2b4854d0e5a468a3c2d1f1160247644fc8eb70a26156c1a691d30f0a241448491c502ae29f409582f721a2435c58151f19d6e) (q (ReplayFast.packedGroup 6 0x15a48d24855835e42ea428c1b1217521360d890a68753170c1d448078a1a40fa0bec56f02f9160e2b4858285a306ac16843a587260e921d3c393074d06fe0d281be88c315ac23044b9894e12e225ac4a7096912ee25384ba8b0315a42c0476b8ada1daa0c0c56f030105e62b7817882ff15bc0bf476d8ada1db23b4c56d0ed11dc62b6877088cf15ac23344658ad6119222fc56b08bd118e2b58462837b06940de41b9834a06e23fcc8070ff11fa640387e88a4f213429347bb909a1eea3c4c8790f111e6e43c879a8f0f22243c34809911220223e5c8890f9521064448864904321bc41047d990de1f623ebc86f0fad20fe440887e9037223c40d481f911e207a40ec89b10391fc644d87f08ff71fec43048118ff62042208c841082120be420882e8f3b21043ce4597910e165a41ec8872135165e4288596907721542cb4527907e149a40ec83b0a4d206e41e852688232074208479390361042004c79300111e263c4800894fb1bdc398816314f907660d381d882f715bc0bd457d8ad215f2938c2350b5608cc937c01d05b1459e284856322cd1dbe2b6876e8983159426052498a324922936c51724d943362bb90cca1c715d4871509580764252857c1b1215d42460d790908bef06c42fb505f8362417a832c5dd20c941be0d9906ea0db0bf483650578362415a81bc1b3206d40d60d8903483af06b40eb41d5835a07521dbc397076d0ef61cb83bc8d5b12b4356502583624092094c4af025107460d681d083a706b40e941cf835a073a119c1b1046516362b8858c8b1315c42c445878ae2161a0efc1af03bd132625484c8898712a426144c78952131a20ec39b08390ee61cb83b887770e5c1dd446f8ae611ba2c7c5710b1d0f561cc83d4847706c411d4235836208d211bc1b1046d11c62b9847088db15cc23644738ae611ca23ac57308e91e0e2ba87828ef715d43bd477f8aea1dfa16cc1b305b106362bb818c831315dc0c4418b8aee062a3bec5750ef91e062ba8780a3bf0da48ef50c18362430285bc1af216d41c60d8907088a70954229526b8e461c848ce86ff232d499639f873d0cee43cc8ad8720831f15dc0c75263879613da245c3c90916102292fc5152373186c38f5127a3721c6277fc36d0a51130625486df0981249e36f86cd226d15fe32791b68337066c3f689270afd2dde2b983c909ed24ae3578724924f142c5bb457f8afe2db2446c2ed05de3bfa2bfcb650a0215a42c58b710ab615fc422888f111a066c3f6850b0b162dc42ad892712561c1492487230d5e1b243a390f30e5a2dca88dc15702b604e48e650f98aee43e284bc6c122351fb60cd87ed212e067c2b88515224d425e2c58b6b0fda425c92cc12b2485495e422924b911e2234920524381164142920c55b22a948ce0458152a12f2db427d8b710f6b156c2b487b50afd202e84b880a8fdb066c28c87ec8f6b211444787b52433156c87d51f78d8248623f6cb6b23ee1fb288dc4a70ab6446a90fd1fd112947de0cf9176893315c424c51778ae247da3f6cb6d0ad22d9427e84a703361c442c58b710ab615fc42188451136223c41d87b5111a0d2c0b0872f0a4e05bc3a3874902e204ac09884b30d5e1afc315842716aa192c4328311111241d43f6832b1f89446e3a3813122351b2e38087230e4e1b2c879457b902a0f8a262c0dd01c2009a0cdc4c516de162c0cd84e909f2144c286851716da2dac5b28b710d6e129c2b485750ab605843978747111a222c447889b108a20ec2bd852708ee11f4206917716d1066e0cd84c50aea067c8fb52198ab6485a8fbc4a50b1d066e5b7858b16e2156c5b68503222e2dac8d88845111e22341a5872f23d2066c3a351b18ad215fa0cdc6af03362d5288bc6b7220b1cbc87a483786c2468a262cb6f16e61bdc2c58b710ada156c0a184c509f2144c286851716da2dac5b286b70bfa46c438a44c58b162dc45b78b730e5a156c88b8b6d106e2dac254855d2366065454a910521a2226c095888b21de13128d9c571094a162241bc6f70e5a15b42ad84a709fe1adc3a3888d112a223c426889d106e1dac25c836302562a540ca8156a32b1bdc396855b0d721c6443e9187911e22343a3516590fa1c5288bc58b16de2dc45b9872d0696476487a8b550d5e1adc0cd8b6aa1ff05048f150dd835a4652425c84b109a200c689c35306f52e060958156924743641bb492189f6461a3dfc73b0e7216d22c5c58b0a321efa40bc881102d1efe2c58b77028643fc2c587bf17021cdc38085750ef60c8c39186d70d8e1b4c4908923226d2e0638085751702437468984f6a1bb1cdc38085750ef619ec33b839907aa00649254b81a22e1c8a5bfc65924e11efe3df858b16ef186c92447bf8b1643fc0a187bf02c249945bc8705249e1c8c5ae86d523ee2e3c27e921e8f7f1efc1918b77230e493c5b14b7789f614045bb90dd16ad1efe5bf87bf06de493c1a28fc296ff05842a7835716fe1404382924f0e4648645b147bf86a61efc5bf8731230e133c48247bf8a9e15a42809187127a24ec15a837510062134425857d08fa490c5c6458b8b16145c0a190ff0b161efc8d98b80970f15ac8b24b818e6e13ac273877b0cf619b427c85130a1a2de45cb892f12622e3c5c385fd0ad60f0c9208b8108f2103c1cf845f24660f8a920c7370ace49aa3dfc5170f7d) (ReplayFast.packedGroup 6 0x214e05380268f27214c3c9535b8e5a425a9acc6a70dd94d5e16f8334a6ab12142385353873615129a8c6b721e94d3e2a4857ca69b19ec236534b8dee21fa9a4c6c122a91b6e382921506d21c9c3be87810db64d1e2f49172a68b17a42e785b4a68745cc3bd534182c60d7c0be533f82c60d8c3989108a67b01240eb46198dee1c62308c6110c3216d299dd07907494ce60e9800b03bd4cde0fc8f8aa66b20443e85333a2d245643ad813f2663175c1dd53298ef61df4336835126521192073c16701ce0622997c15f02f54c661ea84f681ab035498c91778a2645da996c4b5239e1c52995c72f10394ca641587c702f94c9636081311ca94c660cf80d4a5ef4bdc0bc4b738bb60eda5b8c3350ff31fe444b419b9122490206ac0d50a1a066c983931896df4a8c5b6d04323612d964428a95a27a46c2508c6a50dd1066e54a8a1116da153c0cd8b650a024c925aac65f0cb20eea3eac5650daa2d9a0cdca950296035409f819b1422162c91a850d0982187c0eb87d4952b066c06a850d02b22844044858a833703545b68b710a9a2a545b28501236221148728b7316de28440cd812b02822d548fc91d8a1df14349544b7396da153454a8b650a0246c4422912f26320354286861d01b22dcc39690ef0e412a5698c8b6d0a9a0354286808f152a2dbc28191b1108a4394508880716aa47648fc812b02b12a5698c808f0c3e2db42a680d50a1a284497f812b152a43944228581229a11dc993c4f508114c8e99183e8a64b46c442290e502562a52991c06902b54c86047904e952b06449518a94a63f0f24236531d8322056a98dd0f921754c3e3df875aa5374394897929a833703542868a1103364aa60448158a547057c0b7457f8cb215fa93fc40f103940e632f849d0d3d3a9602583b896d715042274b698c3a491a5b3c51924d524a602589258bb60ef2444c3c324ed1fb628c861d0e4d1f5616582288df3152427d847f073e4a8a317c0e3004d0f1e1de85d7089d035606a812b16da2dac2a484fb203e21148728607096e0f1c25c40d581aa4c6c0a943d98e263a9206ad2a901aa2db21e3cb6d0a9212cc87d8a108747121481c43a18b2e1f5206cc7010e4d03565b58b650322284454a87ed01124c745b8930f16de4c0c06a847708fa11fc5b48b670826197c2b3844f01de11ba06acb6b203e211430391f516aa2dc43f681e102be211c40b884320ce2d942a484fb125224941ec80d516ce0e7c25b83eb07c604bc09684e1078e05e4035879701a620f206ac15f203e211c40b883f1086208c833854909f6129c2b48929124a197c24e856724fe0f8c1ce83a30742113422480af081a104c444881d16d212cc096845f08c2035406c87150c5e002437c86f510ad49fe27083c302f22da46bbc0d124e50f665b882cb01122114303884310462d945b585f90452071c0e483bd07b22d9c1cf84b50e263f5a1ecc5f90596022432f849d0ace112434c8d77081a104c33683d924fd4c76044901f108a44bc97f8b6f0d6e490298dc0892633066c5085317a24a15f298ac08902a54c4e39b93118e021dea987c7ed261b022497f530b80d2054a984c12b24314c1e044815aa60b15dc27a84ed0f06060c2a2530389d20562980d0ed0e494bfe28c8158a55328443f6808f16da2dac979812b25524bf630f84a305961014114804f25f7177c43652a98c3e023c2a484fb092a10141ce92a8a5f3128c20448499052212297bc4e108c14bd623d9276a5e7023c82852f18bf21c52977c39d096d466628391988a1f143c24f858ea5db0db40c55121873e154489084b6a5d7012c1dd52e986c21db2973c45f235e1da295fc489257d4b9630e8720a5c71c341b6831aa5c31c341b68782a5bf1df43bd83510cda05fc23192dd90521f0a96dc7bf0a894b663968768a5af138c38c52d58ac2161a484d1f50d7a2422969c70905aa1ab2968c5210ed14b3e292876aa59b16d420c867508d9492e925889ca5971cb437b8768a5930fac40ac81509694b1e053906aa58b1cc4961c6f70ed54b06338876ea57f0f24237519da33a1efc3af52bd873e4aba95dc41708954ae637b91a2a56f0f0c23052b5808a0ee2959c09d019d4ac6833884323614abe2a486b7203e4ab682684b4a55745248d852a9896e181c953c84523614a968d7845ea54712dc30392a1908a15f22bdc551073e15ec25b529f8dee4a76396876aa53747e43a3529985a604a2378c5db07751bae378859d0dd54a5e288858ea11f406484782b8a52b103c230529381a205e2948c5490d6e15f482684b8a51f1cdc3bf528d8e1a1df2945c5d107754a260ed831ea50f028406752858aba141c2c35283907a1eaa940c0510bbe075a93fc45f16d149f633d927b8e6e1dea93cc9270ef549de207845ea4eb013c1dd5217a42e02e2939c41308dd48ee0e481c710d9485e3c487a4a4031f3c3d380bea3671c1439247878f0e1e628d2c3c9080146662ae91b2a32f04ac8b5517f8cda11ca8b1c041008a130a88fc05f09ed446e1d99158a22b013426350f18c12465a868c6c921e142ee286911aa14f1464365509b8aaa485a822c54d223d40be2ad90d0a04315a48bf489b8ad2458a3c6c2e10f19223e2bb9020911315a4822488782c648ea440c549222921fe1b1902e90f31224900486f8ae646620ddc5cb037521962ad90d490c3)))) (q (q (ReplayFast.packedGroup 6 0x15cc2bb8d1f18f62cd4670828f194a51d602d80ea998b2cfc662947505220a5c65280ef28de32e2a3acb3f28ea3312a3cc5e50c0151d62b9857705160a4414b8cf999b63284679c061013a03aa662cb3f055e2a1c13c8caf85220a5c644946f1905326667982a3195d321e2ba857706dd0aae1538cdd28de0aac6514b3f858a342259dca8719b12cd62b98575164f18f46624a87950e097c64c416d82be153c0b64a87993209ac543827519f12a1e64381c128ea51e45438b3f2696070459380cb16692cbe2a5933e964f15cc2798b3b0212032c0778b2f195611fc5934b3589e2139c080810901de32ac23e847b164a2cd430d8408967f15cc2ba8b3f0212032c077947b166d2a1e2b98577150e042406580ef150a51ee23d8caaa8f351d464381c10ae613c42ba857109ce2d3459c81010212032c0778b33195611e459484090c362d2437b85770ae22a2c2ba887f169951de39387230c12456a593d14d164d50ce36e9432a69f13ec9a75475851233ca662c5f30cfd326e1478cda990f0704643825f04d632ec65e828b198a32f41448285193632e4a39c5f3212151c601a81b8a8df15cc2bb8d19814e01840754cd599aa346467b81fb19a13c4e28c87269a070ba47894cd599aa340c0ff8cce99ab07dc1028cd4a8db00dc1d29079016d51ae0179018a8d318dc12d90aea8cf1714a319465a0e6192a9edc5e50b7e4f6ca31c0352031164e2c885930c955186408879ea8bf163c0888390a8bb144c24c545b8ce21db2a2cc3c308fa1182891c5132245515e7138e6d05d23aa2a2ac50b0aca1b548ac54538cf20f3c23654518ac6104c242865b289f0ecc22452db8ace4b6aa26c3fd0ba201141de54338a3205048b59433098d512e2e685d50e3d5126280847d0af9029609180a5004d511e14b82a91e5d4fbe28093eea88b14042c147658b721d92a21c491058a1a62a20c4cd09c215f4892817aa87f0d9c0cb818ca87b212422f543b9142228c414913d08be13342be54398a1a01fc09f8154a86f153c8a891b0a86b371477482511f294ee69dc8234a8671c143928159286301142e883fd077550be12f8049019d50b61309408a85715942b3886c9cef175c2ed875c9cd33e6c78a824b1bb535666ac8e7703ce39a2a10d4211e29506ea15941b1b76091c6d5541b8492506aa15cdd71e1e09147b45429828a0562a13c0210026033aa02c5d9280a074aa12c5d903a5508e0c9818aa6e313ec9b854219bb609147b7541f8342496aa0ec5dd03a10bce35e82f2a837094476e54198c7a08e2a0bd31702f150567bf8f8b05c20b7c16e8faf1c8a4e6c77a5413a1ca05aaa08c16121351fa60d681b11dc50bce8fa813110721fa41794f1f9dc23c7c1218ef2a81f36bc78f824f1de5503677a8db1049e3c82929c2dd1cd9437e7b182dd1dc53ec681285449df7437c38d4ef98c7a08d277bd25323613b9610c81ce9c8f391c7728f7d047e3be2772c243048e3b9276cc01d0289391e7ad8f49049a3b62716ce471dee3bec1768e2c9def0bac1748e489c8f3ec472382ef1ded3ef67d98fc10e263ef2a05c4ff23dd50262ec81d0a80f011c0a254058022004c8db41758ab202cc0b9416b82d6147c0ba54038a0646c2a00c22d1edd4ffe2b286590dbe1d6a9fec46327f7146c2be53f98efe1e043859172a7ef152c2be53f586d613129f9c04d00a2130a9f8c67b09221a729eec48527b94f863b093e10ebd2f0e2a6854b17854fbe2a6857ca7db128c30f8408a7d7063c447854107a211ba9f4c41b004d432e28490caa7cf142420453e5846e18f431b869aa7c7011c02584c2a54b19c41e1840f254a1dc2262d3cb09894f8639b857f24f1426611b907121311316262818ca7bf46dc3c04081810201dc013538d80924e327b6c22d1ed94f7633d84130d3a11b4306861709ea4d0a9edc6010ff61f429ecc73126e94f5e29f8448a7ab029c81a53d3892e10129e8c4490a7e47129e7c3d101c611ba9e6c5ab0dd94e9e04693a6a79705940c553c98d82220299ad335074904a60b28128a78f159c3348760a78b18049e1c06d0f3a217a9e0c1650a894efe23d93bd881e118a9ddc27b27730a0c050823a921313fc48453b7907e1c6a9dac6b922094ece2a986b7225b44b425c53b18e7e1e0a9d7c7cd0f494eb641a889122a94eae3238748a75309e482f8282a74f187c2518404a74b1ae435b8bcea7471984141539da73a4e949d18f4ca74b08fc1258dbaa74709146e2539d9dd24e7476e53a1847e09347b4539f848e3e529cec2411b554e6e02693998bba075a9cbc22b272b198413d53938a3a46c22f6d1490af917ae2f685eb09ed4e46800938f9f720b9478a5375a6ea15f29c6c5d904ee075a9c5c0e503114e261cf84b6a70f487c86a51278d721cb4893876aa1bf437c2be5385801a08da2c6c48d0b194e0e15d8282a7030f7c75f537f82c2156c0b852a38a9e4a8a9b0c54f26c221829bec6e10eb91f9e3f3886b0c954dee0b08170a6f3197c1d1510f8e5a0d8c920910f0ed54dde382914ca6eb226442153738f761fda826d04d23e94dc6892934ea2034394880536f8ace197c224536d8aaa48f480f42f1897220e43f482f0a6d7212423253698dee407c9b3c84326cb451c8d452658e021df49328780a6c7155480f9361908a4394951535f893a04629aec51121d1) (q (ReplayFast.packedGroup 6 0x125c6764d31872e16c42cf850d098645640a086e89a5f38b472782dd1c6534b610c81d29a57128c6764d29872e0e6428b84069a3f058c683c3631a0b1dac680c4e302f533f624e8cee99f733e47b0824d1e9533e611f82471f1133de27e909a99eb15d4255839919e71c3427b4cef872e0e6c9b74ced872e0e640458517080533a62488ce899d7370c6e982431b7133a61cd83992699339e33083430eb933962a49237269d338e28c924e99c3086c6524cdf8a3212ac1cc8cdd8e0a13da66dd37102f5335e36b917a99a73edc7e482dd1e2133464af839f12cd2136050884c999f037c20d846e999b12248d24ccb8aba130a199c4bf07790cc6199852506611d2e2f486390b691d163a2851d0e95331628990e29987140c9484cc18b0244940be4cbd8f8e229496043bf8096175c1df4cbb8bde08342e99338997330543388bfe995308cc11a800d195132be159814298eb0dc42ba857706de31d2656c011019d32ae02494249953166c0e94ca7814208ca652c5d3194701240e941bf806a06fa650c9151222473264ec5d3043a326e02181d299271e743e741bf98e606fa63ec5750aee260c1b188e898e30c4c18741b5836a078427985750aee349c19e836f1926345c638826919a631f418f4c7189e631c417a831a98fb07fc0fe8d2d192231f264acc170ce23002649c5750aee320a63cc137253131de313864a98e333546388c7919ee07940fe8c7698e333540f08ccf19a207ac1018ccb192231c263cc1e103c607dc0fc8cdf192231e263bc1e119aa33746488c7680bb01740ef4c9180ba32362f781de9917036c59c4c89a8761db2640c50117c906d60da8d2698ff153499f4c7586a634ca639d3af016931b63d380b4966b1cb48844a87a49a27f2155c549267d0a3680f82639086419c118c0db02f906d62ba8577067a0d0c13181b503820c041558c9b0aea15dc273836f198203d40ac41b5836a0cf42ba857704620cf41a181b5150e333c1438295051a333466b8b3519952a1e6438cd3057a0d4c1554263836a0cf45438c9d04c6095c66685750aee0dbc14f8cd284c7098c543c33d05ea2a1a59fc3550e6215348844a8789e615d42bb87c986de0c6a155c5750ae215dc5908a8116462c744fe82658ab61cbc9174263836a0cf464e8ccf0aea15dc149823186de334a0dac2c504ca08c413181b5067a02bc13e82ab167e31b2155c06909ce33a45438c7302b1099611882db047a098ca3887c90fa60cf412b8265055531be02b806a855715cc2ba857706de33ec1558d070c7a19fc59a85e303b23372132c2db047a098ca3887cb0fba0cf42ba857706de0ae41a982651a6240d459a80a719c60a3c6534265852e0a44653946f19c508c613181b5067a02bc132864518fe31d4644827d18de08c404880930aea15dc1b78ca5206a329c14a8cac98df31bc6438c7d052a40d46404c6f8aea15dc0538c6f06de0a4c63e423184c602bc0da82650c8a0cf401a82db047a51c43e787a718fe31d413e8c890aea15dc645836f0172107c216842f191a0a4c6958d2907f215dc2ba833d06de0a4c6949431046132360538cab195250c41fc823099170b6ca3887cf0f4e00d405c82db28e21f2c3ee841f085a10bc6458d352862011469d8c8d07ae0eec2cd823a991b4f6c81a8d3c991715d42bb80f906de40d415c8353194e0a5c6984c8984c60cf401a82db047a51c43e787a704ca31fc63a8c77191202e42168d01021e32f2118c5730aea003411883bb0b3219fc34b4c898122024c6528ca298eb095c63a810d197531fe32281b5015e15d42bb822b04fa0dbc63f8c8386a60d7c1b08ac298ff31f407b8ca705360a8c6718d3118f7084c59dc05d04e317cc0ef4265967609946828c7f021a330a132c2631676099404a82db047a51c43e787a7006a13c427984e704e231dc05c841f197a01fc045810f1a0210ac9988cfc98e70bdc1978cf484cb31cc132827119d131ce682825719d92cee13181b5067a02bc1578b3f18da09f459d8d430aea15dc1b78b351a5e0a346724b3b8aea15dc14a8b3a98db15d42bb826518da33bc14a836f19d531b62b985750aee0dbc82e8ceb051a336a59fc263167e0a1c05781b5055e08ac13e828b0ae615d4698828520ba338a59fc33d190d2cee1b78d2e950f321c67d4263950e0cf427884f30aea15dc2738263167e098c5438b3b191a095c645829f19060a641508c89192a0af4a39426396762a1c19e85730aee09bc1318ce9190e33ec14f8299194633cc66e4b3b950e0cf459d8c6d0ae615d42bb836f18e60a1c149828d19f131ce2b9857719d60a241428ca719e6338a636c4f109e615d42bb84e719160a1c59fc36f19212cee1318b3b195e325259dc5750aee2cd41b78c89051a324a543c23d167e331463682db167600bc0dc87c90fa62a1c63985730aea31ec31e8b350cfe178c67381d980b2076264fc3e10c01326e1ad8359152131ee6628d4898e70abc13d82790ae615dc63d809d01d601840778cb9050a32ea636ccc5167e0abc54385730aee31b413d827918f6027407680eb18ea01841428c7298f715cc2ba8c7b20ba326c6508285193d326e1448c9a98f733bc1448cac98db331459f8c7b04ce325463685730aea15dc82e8c89051e320c053947498f7331459f82af150e0a0c0508c7a994b15cc2bb947498f7) (ReplayFast.packedGroup 6 0x544c76555938bfa1c5a9e9c3ab01164f4aac8c55322a9563e2099520ab1b0a5c0be55898a9a5624abe558b82564d82ac4c8431136419c3f89566ab0f55940be54a38e5e528c3a35585960e143498354d98a465362ac1c12b2439560604e811e942314fc2979167075628442ea8448aaff156c0b7557d8a9a46c2a1ec521078611f4a1e557b86b2478635c832506f2200441f92d723c2147c57d52d789a24b5aab5c843109e419c3f888052ad555e6421884521ca44bc0b895778aae2074abac4270e914ede27193b6a173130c85c9168aae70d640be5571a3d605c2ab7c4a30d3d55b61ac91ecaad7058cab4c3550e5e559e0be837b2acb0a2419b556386e255861a48eb6aabf0d640bd555d89fe1af40af909aaab70d54333529588f64a52588c329064a2c42aaccba3064e2c52aaac39f2aa9555e2fe9228aaab13fc2a884b4aa87187c11453a5aa864e945eb52638e1e498aaa9cc5b246a2f62aa8c70909ed553e8b18158aa9b15d4386905507e24142aa5c5d7076d552606d8bc8aa8f036c23055458aae4552aa1c2db274a1af462c55418dc21b3c2da553f8a0a15441cf84b50e260f8aa9bc32502c60d54a9b84d115f554de1aa8163064a199c57d9537100154f62469284aa0b1bdc0b183630e625414961889d113e46f441f871505c20cd2a9dc0db265154e61928906906720cc0be4af586aa455457a8378aa6f20fc96b553584560cdaa99c4e3225142ce35b94e68a0f141c85950a587324292a98c2b306f9544e35c9512999704ac66555278f7e549a2c6c7a30f31161633d848d0b1a16142c3552f8e1a1deaa96c61f0d3154ae0e082bd29f120562078814a97b155ca5e552983824e8a3fcc6b70e8d038e071802687a31cbc2ab87f881c7076c03b80e307a2019aa93c7610ebe1b3432a5525881e208c40e84d324ed548e1aa83631821548633d94d0aa3f0d54602551d8b661ba2a8dc59b0cba546611d827caa2f0124a694b7196e24552a8ac5f3044d544e35b8bd2aa2301740ad44238ade058c3978422aa1f0c7c18c870905b1543615d8390a5f7014497d550b87720edc84280450ba208a2a84c5fd2a09541e73b83b6aa0b1bdc398836324c1540e02681d4835306a40d5833aaa03013431754ff83820c42a7ec12505b102ae055823aa9f741c42a254f980ee076c10f54f7835a06c413c528b87ee4a2aa7ac4ff21b553ce2ec81d4a9e318dc11d54ef89d60c6aa64c4eb063a5234a6454ed8fe20cd2a73c72d29cd53ae2cd85ab0dcd328e2ee826b194553a63868780a9cf350c94f54e58d4e52ba995c56f2655538e27f850518415386a4691cca9bf103c23d867128761dbaa6ec47b27ed4bf604692fc8c5f17640eb407980f2047206fc0df0c5d536e166838ea9b3138423354d78c8a09faa6ac6470e89534e2ee81d4a24f1bdc89354d1892211c2a67c6af059e0c32a66c22d1ec5532e2b983c920a953260ed8026a98f140c2a586bd255953163848b76a98706dc78a47438e86222aa60c36907151fe6a5e822d0ff152fe1b09374a97b1cbc9d554bb8ca616d2a5cc4eb063d1fe63fc8336a96f0d8c96254b586d20e32a59c67b0e6e1dec2bf8760a9631cb49ba4423a25e181c2ab84ff0d6e12d42118814a55b11fc1cf92ad0af952be2ee86e88e87451c94f442388461d0aa56c5fd07d552ae23f9374a79b166c9e654a9835a0c22a53c22d066d4f661b193d8a94b458c0aa47858f0a1c5a8f0c37915f61ffc292912f23c1528e57a837aa5bb4b74230492386ae248ca3a54a1a0ce451c0be85252585527e0b1835527d14cb62828551073e1af4996549d8c1a185c8b9549ba9361ae435b8ba8a9372ebc35e8c08a933070410f5497846e166c0eb5495873212ac27b4f559eaa11ec523523b8182031c0134fa98a1a04e40aa4f73a47608a27aac47908fe298278fcf1f1eaa093411f8f729eab3ea41238f54a927166c2d18622a92313940ab548f89d6055a803c39f0bfa401aa46c1b3035e0c72a45c4ef095a0b6418e512da25a056a884c4e902a934a604591091a5152262e8886ca38f13fc8e34815894e154440d4073918e23240134071902a0f8a000c071000201ca38bc717099e1c72a43c87b290b451ca3a532b82c64caaa41c6f706ba4442a40c48f0b1213a4237947f8a820622a33c55127114e7e1289466a57b140495e512189fa44822bdc4fd0af5411636090449a070bb468152af847e4e7a208c4fb255d0e561ca8410a20f057c8834fc58aea3f12199c5db066550be050942e9dcb010c772547d814e08ca43cc57510f106ee0d281ba90ab096c42a547b84b621421d4c0370751332e2838ccaa83f144ca0f539b860e4e6a260c509098151d63988357258551be1678339045609fc17a827ca84b13fc948536382624d8a68fc3350fee46f43e2889d1a3d4fa6249817ca76711cc23883d127d11c2e0d091988e0f1c2c383917326e344dc3bf50558952415222fc47d0786117a9b7d0670ade1cbc894816309ae207299cc08f100d4b0618883090d4e1b9a948d1f70a4a425a917c19102b643e48e64fc7881e51627e2c4ab0732146438084f69ba33f1c6e8842f1f89469636b875ca25b13ac18e51098b4e167c6958622a1c712742254fb78d8244b26e9c4fb2765350e44e912f0e8534f6283855d22b134ee160833d072134d63808f1299db))) (q (ReplayFast.packedGroup 6 0x13a403485fd0e2a137c87583e905a611f4a708ccf1801196e24e91d517d6057c27f92a30256196c98a85fd1641196e09584b302ae054c274806907d60f9c23e84e1180235dc0bc45d589fe1be423f839f02564c540a98b2100d252b2208d19901c6066c607819b01c629042a785032362211c41f884521ca210c833815f0a1a43fc9838baf16420c9c5088beb0bfa1c6c27191348337038c0cd871d19861044a2e84ff0baa4a445d545d583365174071871d198610444b5849d09fe1adc2a984b1094e1c44920888b112a4cac8fe840d21b612d4095839d262a054c03f85d5089a198c32d834b03a64b022eac15300fe4c5406580c30696538494c82d30a620c3418484490baa074a208c49d02be1adc2a98411203d330e0cd945d24e61c7435b84b101c61c4424e9267146a4a4c37591870bfa27f404482cb262a047c09580cb19860d3c1f08d6ea5274eb48c3c4ff0d6e154c8c387c110fa211438a94491472104c94953ad893a22ec2fc85fd13fa02241658085262a4c1c08f8229026e030c17d94c8a527138c94986f72a42290a949c1632525461e3978553230d499e38e84ff0d6e154c045851702aa04ac9d690da88231044422839d21ca44bc8af844d0c8a1d1238ec71d01c6066ca2e8c051476140cabe884521ca499c5f28847107e56c4a4d8ba92b264a8c7118b1aab631c74071819b28ba301451d85032afa057c9338be528ba3014281957d108a44bc87288430fe228ec90c812b262a441458d86af0bfa127451d945d180a15348af872f24321d24095864502a6113403f83bd289a177c757830f06965696162946ea4cf21148728517142356ec933471d83361274388850d28ba038c87f9307287256942ad8a110e3a1414ae895d5175656c458e55d58e22066c24e90ff2872284438e85052b4a55f442290e52612478aae8c6af0d7245ac5d5812b2ba154763319195858a0a0a508d16727a628442e7951c8e3b5694286930721fe066ca2e80e317ce5564281871d23295696a1c850d260e43fc0cd849d0e22517407192731172288c4fe854d0d722844ad88a34942314342b184a921960eac0458a110272100c27890a5203a105cad255d386ca05f2ae8d57d2b9f211487292a2833745dc0cd55cd878611e41f25561999e514c27a81df198f0dbc18f419baac2038c6638c0517e6038c0cd95cba3aa2f9a0cdc4ff0d6e49cc2ad839f096a20d40cd55b98256054a663d56101c6331c88b8bf0998f038c8ea8cc72b71558687f9560ab93175c2ea9158ab8f4c1c58e55bb82564a8a8cacbed232a2e8a38ec50d260e12a407185750e1a13dc1e0850d0a0655f44238817107e211489790e50ab64864095926702aa571c034871d0bfa47a4582471d8e3a56ec1f355c7a3d22e8aae2c491199d570e0e082bd050557063368888ab7b156cade55bf882e104c07555bd8c8e1edc8f58748a4e7038c51e4487890e49caabbc47b01b64ef2663c5032afa331cabb55bb873a1abc2635577908a43940af856f0e5e55dc9bf55b994764af451a55b7857a0352adac89f107e1c52ad5c0892b5556ce162811f022a12440688fc717f5564e1939592ab6347a42fe83270f0953860a9948f29c156be23f8be4ab5b4a7c8a59596ab570b2c08f55a9a27a5122ad3c64519d609241278f4aab4b125c1d5844a9ee7023430f93a705963dcaab5c49d023d55a61bd922502e14e269c992c2878f0f1c22540e3a2ee038a57ac28b066d0216042813d02a521c62cb88708f6f1564059817081c72bd4071956302c60d54754832916964c8487f8c2729c631645398555262a0224095816f0f661edc8729067106a1ffc0be938906f6034406d8c41055e3144242811caacf0ad450540e386e205dc07194f586aa0dbc75c40e38a062bd4071815f0a9e21844218845109e419c872880506aa4a0c87d817d06f605c4194812b015e4c54a7a551f8f1e0cdc19887e50e660b42a7ac2af01a2036c08d84911679038eab1870d291a43fc2818af51d520ca40b1835529ea04ac09e813711aa29b45058549203e4c844218845149e419c303938902fa296c06880db14ca038c04484870186045aa7acaf51d520ca498a8a0aa5070d54a1b4af595ea1d9c1ae8eb906e205dc1b74ea782c6347a750c49d08992bd6ab591772ac643fc57a8c5b1d5213fc35b8329169a29d40af921d1c4704ac98a4af5aac655ac8bb8af52ad2388c19495672b49388e2ad815f21fe0b6c1b88e231d3e3a841a88afb06f2051c0a487fd0ffe200483390e5107e05f40b892d7012600cc35b8135136e26cc9414ea1a1fe435c75082f91d4e547a57ad56321fe55ac8bb8af5025629a42a986b729e92bd6ab5917715ea0ca498a8a06ab4b43fc98a8b4095eb558c87f956b22ee29a42a986b715e9568e83d864a8f5f04843d755a185f21f22753c6b71d4d1b9637284c987661322acfc49d0235567629387f6aad7140cab5957caaff104c243844eaaef210c422912f2aed53d69d694f4aad304acabf90e50ffe1ecc3f8906702be55a2751c3291d451ebe3d787e4ab37154c8eb53e3855e046a1d8c08d023d014e1d8916327c64fcc02955678d6e057c1aa872f2482222c44b90670fe22014ab34493892605ea2c2c5850cf61234296852f08da13d43bd488988f22222accc5032af955fe0af957eab2f154ca7a55958dd6) (q (ReplayFast.packedGroup 6 0x204c8a3909c999f25a44b5847708f22ff466791cd26170b4c3e4509d9822548c9624ebb851a069c4138c110dee57545f9819b246a301428281530256519c9b28830904f069caea828d104e2fe49268a36904f066c91a83d7104e01fc1dc808900d21414146847f0a9615f442388171d760e7c84e4ebb8a0a0facae68ebb0bfa124458c509d8a0a302c37b93d8904f066c91a828d104e2fe40a9924d2bad209e282854b08fe15f442290e51086208c0cd9235051a209cadc86f8904f054c09595d702da02bc05995b301a9069eaea819b051a069c4134cd189d6056a413cbf3246a30141cf85050e1a33440a980692ab633245fe8827102e5732668c70d17e648d460285050256519c418882319931cdcaad877b2b822ff2457c5fd26160faa0d3c8af0a9e575428291b11086419c0af819b051a576491a83d700fe0ee404480750e1a523439b857505b6556c3be877b19923afc1a88677072633440bd83d503be05240a384f7063a39ec0a782d505a6069c71394e1226e00ec04886e1107a3b2c3d5909cabb3153c28291b1108a4394add8152915f57540cd828d246a575c0a98069291e4c5439b85052ab61dec3368a3908fa0f0c45783e90bfa27f2457c47d1026205c4118847111222baaebc12b146e1be451d55d5a3aa575caea828d17ce49345f655d7a3aa0a345f3819b2baa057c91a8be5203e210c833955b17c60d7c11855d5851a475451a55d18e361c54176816eab631cdc8a152698e6e1754934877aab0b02bc0b550db815e436aabfc66901960d0cae1555f81b62ff2a7fc34329fd556e39b923ea9eb407406754ad8e6e4ffc383c7070ef9461e8de83369abb19b4a97486d8bae21b2457d34f17e110461238e82851b357414688af0822057c983931509d6144c286812b26c252b48c34c19920a30641bc54ad86ba05dc1b7831b059e1cc468f54a1a25a087ca4fc12524cf01340a24d5d8336331439b828d0822057c4579307262a1434095936106b23aa491f832517922f3c06d855521f6434c0be428da4ce066c457931502560224208828d06b235740af837b27d21ffc06890e502d602bc16581149abb0abc6ae8eb68667013c1994b0984a23a5a38ec89b06f510464578ea9262a04ac04483250596066c6b7828d16121c745168a33260e0d742868a2b203e1be44218a2729421274208471d83360a344578ea9064a2c241658177293e1c741b78eaaa93f4c1c275931505ee1f22584d31501120b2c6b787371d6e3574516870d247e28a40b18b089abb357439b83d7246a02141808305045247141dc815b1d7e13ac1ee877b0d0e3b02a42c089059656ac08a847701a25114a508842a26b21ec89a8884a7c7177c1de53b7a90a210a949c2b31441499e0bb94f49987476c8f14c8b89861bc48b448af833635bc457815f25260a34661835519160c945869235168215549338b4d0dee51d453e887f113a227c45284e101a243943038817100a4edc23b849d2a7e2cca933cd6f0e6e48fc75b8b390686036c2c582b3293d322e1aa815f120e0de45a687fd0e6e419c91f8c8b02f9330e457815f25260a340cd854f10c2210c4228847109e419c8728607102e2014933832519860d54926912902fa2c4c27080d1246a4edc5a3849d275a2cda9dbc17106f602bc9f153ad88fe54fa661c19b0e6e22bc430884f100a2114872884320ce153c0af870d06aa43ec3bd817d06f604ac33b815300ea077c6614b09878611f4a9d48af833635bc94988af16120c945068a0713f64cfc91a854914092c266b78a0706b228348be8378915f066c6b79293051a1cdc386923f0ef619b49d68ec51d520c94389948d1d964edc760849d115e2c2c5848b0d07865114421882325e922be37086cf115e44da9dbc3d707c20f6c6ae8ebf00fe0e5c2ed892707794eb63438ec1140e11f450152279086211c833883f244e05ea400c80106f14e2654a880290032bec9db880096cb1bdc930871b0a3a2d92930c6f724c14b062b380cb0cd255fa949c3291d5149ce833955ea4cf1414941428d851a35bc0cd518797b2557462d517d8a0645f2029c517027e014a8bec7fd100644d68a3913d271144960d981af0641436e08a811f01a211dc2304c1f8cc20d1260cc7ff21ca47e2146d1d505192ed644d8378960f4494430428d851a30641928329176e2c1c98a958502562ed42a4901f108a439487d8a2498330a340cd913502c60d5486d8a4b176e5574333953718421ff43ff86af0aca14348b4906721ca04ac0be816f01a2036c2ac8c1f2b1e306286dc35502c6140c9418a252a6e556c35786bd0ffa226c52487f10a8e14742869159066a4c1c846917c851b066c91a8ea90652461c14690daa30f0d540b18a4b18422ca42aa8089262a04ac87d87b321ca419c3ff817d06f6034406d82af023a124460f428d83361cdc1aa8163246a48fc146854f11364d841bd8eb702560d0c98a82b30b150a36524828d148d44d689a85032506241c5285135920e30a286dd0db249a2cb47119360a1b729446bbc2ab149135be2b091d08a0f1abc2834cc3851e39ea38ec3731d25196e83391288bab1cdc8e2441181a204720cdd17701c6066c2088c09181e290480f8847102e211430391f5175e47545f585d517ee20fc872884320ce057c2a484ff12f6127432d84b902564c540ab81531642) (ReplayFast.packedGroup 6 0xc9c0bc8a3d05e642ec20b83c685e7301435e91f5239e1c5a0bcc08928ba2c7419385fd12d225ac03480cb018604140768a3d01aa47340db82f3180a143409c916b09861abc1ce843502f20f041e1895c82ab05541d980630746209c1eb819b034e022403f8567093a197c1e3844d0a7e105c84683bd0bb61d8c1a282c52a350ece03180890746209c282819b034e0a348f1812b0b420f5c388849d0cbe0f1c677844d0826105c85d83b30b5224fc48589610c4617f4193847d1fb1168605780c316da22ec45c90ba878f159c8d641798a0a1c5c82d83e682ab018c04488270a0a02bc1e385a080c70a340d3945d074605e45d58827033605dc0318c050d7a0554ac98be5163905560d3945d051a30141d18bab10fa181c8fa8a3c80c7069ca2e828d02f225a44b5850d0336197c24e83a3104e159c9838155163a04ac6ac94391f5212a408b844f089a14cc20b8415004e018c5084d59947a2eac28280af019622bc60886f72242504c43e4ccf8a9e573c2be417982f2069c0bb819b07462f9624e95ab0192032c9839315115e13ac2868145024a1f220bcc19b034e197c24e83a3104e14142b3828d199e057c2a791b11086211c8338823107e2f9408b844f01a21034209817928b2138c5d3912116312f96667854f104e14145f24ccf8336069c24e8cef0cbe0e8c41383d70ace0a340bb85a1022e1134227908d0a7214cc2098417082a03ac005801900c6018450883bd0ba227f42fe8d58942314341d984f70e1240a22d0c19b034e0e8c4138505051a032c4578a2313fa333c52143c782be153c91b91b08747066c0d3882707ae51741468177074616844b58969078d25762378bfc878f48d42b3849d078e284406184eb239a49a498545a18746066c413850507ae069c2d0895c878f01fc1e3839b0a82105c84e45a180fe48d42b3849d0cbe33bc77b83c7089a150420b83bd0b42427650891cd029e4a6277bc54f17cb46c442290e502be457a4aec28d033648d40d38a3b0a9222e445d83a300fe209c28283d70ace127450884e909d6053c9348a430dee25741e38541082e4a64a70495d9176030c07694e1253215049ec846f08fa28e21d1c3a302be054c095819b246a209c28283d7034e159ca2e828d02ee25745f280af019603545b68c1106ca4274398822d1993461c44e4b6d8a9e2db40b64be5893a054c09e8117078e2f94adf43a3851a066c0d3945d147a48d451d854902a604ac41385050ace197c4ae8a430dee0d8c9ec873108fa4b0c51c889d0746181c9774be599a20184663495d8baa56c41828152904f475441348af868a56c2413c827051a2f944ac81a728ba2f9c0cd849d19de159c45784eb12ba28460ad815700fe01d409b8027082e030c1e3495d9746413451a48af851a066c0d3882728ba2f9c4578ebb17d922be5f28959093a33bc9348ba326c628d2413c50d033648d41469307104e4754aac4827851a069c0cd8567093a197ca1c8177104e22bca2e895d0bf24f4c75d8be692bb0a340d3819b0ace127432f94390a1a51744ae808b22ce0eac7d486af0806112438b841710fa42948728969142222e24aec28d034e066c2b3849d0cbe50e40bb8827115e1bdca2e8be70a063bdc51a48af8a1a25fc5f6808b07563ea42018449082e4292413c49d19de1cdc386877b0baa556c4938019003e256407593d30d12482a0d3c28d033622bc91388af104e2574146819b1ade069c5d58a3d180a1af409891f502be20c441c86071046451c3de887d02ea564c06a8b1d0cc24c1c2758cc918221bdc1b2932d0ede17e4336867128862ff2913cd6f17e533161e784f692bb33140cd850d104e1414983828d115e25746b78b1d1822333e1939508998b066c286882707ae0a344578cc50e1a33d44b487370a1a159493c4827833635bc413495da46a35bc5d548af92ba15e441381a7051a22bc6678bf1146e4136826901e999f0a342bc81a7104e25744578503033611fc2a594c70afa211442390e5107e28ec6678c0b0dee448458d9315025605b41b280af2909333e28194c7199d44862fe83270e3522be2818ba5175211fc2a586f9073e15f40958847262a205c4578b0492bb14340cd8579104e069c281828d260e25748908bf9174a2c5c51b86f70bfa0c9c77bc54f1ded44862a58503051a15e4413819b0a1a4c1c0d3895d244e448437b847f27b14486281854b08fe15f4423883f108a43945218b2302be17f4ae884df2241489e146893f12822c142fe912107820f0c85d95c5174d257628684a90a0615d43868cf509ee0f04991912112ba2e9458b8a37064e057c2a791b1244e0d44a5651218a0611fc2a5857d2242211a991c7370a1a15941eb85fd121649e693c9332a243205c2869322904f0a34ae5882723aa44829b2c54b29bd44861468bed051a3aee9268a34904f0a34ae581a7051a209c044808b2ab23aa2413c827051a140c0a9812b146e2dbe2a78b6e904f066c2818737051a33443bd866d0cf647542a5882717c5333e2a587370e1a1decaad866d17f6209e06d847b277a204e424857c87d70c9c75441a7851a57540d3882717e63aec1468089163a17f403a8069033648d4602896912d605dc1f5812b026e44848e6847708f22ff420d956087d70a340cd9235180a0e7c0448b1d0bfa01a4282817702ae523c2748ccf07d6))))) (q (q (q (ReplayFast.packedGroup 6 0x6f22ddc02d0b760f7c25983a72cfb2574301567b84d23b92b3cc5c504a2518ab3bc823228e49dc26f8768aceb1c1418d5673a1c240c40208144ace3085464647f386c21fccb34560f86d6064ca11960f03194fde280847f297a41049fb48378a061bdc41b560dac1a063268fc73102c60d8c68f566f802e41bab36c52f25b959ae0b094a6acd31cbca5356678e5e409ab32cfd307023e2a644c671081e3222816c5192059469633091a4a573140c95c5389a7120deab31c4cf152921c643886c2acc30d5c1bc565f903620a42698466acbb490409582cf0d5e0c3ab2dd0670fe25594aaa565584fe0c0413e55cf832a144cb2a95ceacb301940ef5657a1e61cf4988565580b6062ab29c22b04f959461a48fcc96e31cbc5b852cfabd6210a955c503255651d2810c7fd2042226c8a384cf259d593e7fe8f15048e3dba4fcc9f92c9b341c421564b81b60ab2b24c6f70e624a928b1c4e502b103368b18c8a818b03140668026ac8f11ec9fb927f10851e063808780ac8b17bc84856439c4a3ad41768e9eac8317441de563f88520f741d2458f8a26163a3d6c4b321421eb4361448188b21202b1ec23d046558ee331844cac730ff4b17563784c23272b1ac121026906f635082d08073172417780390379324e0188c9300d958ce3bf8543031d58c633d91b7268558be2e88622ac5b067c8e850a58a2e4294013807b080558ae027844aac530344a90562781ca1244afd562582ca0622b11c5a505b14b760d091d0a577036c1ac817d28824b72855c19101c20622029c08b0a2e158c1d590cb092e014c2018139214a030c95d4863848e42aa362c12109661a8409a88630d89392e72582e905c63eca725ce5105ba392ab10c1e703f23ccab0fcf151cae0b8c7dc561d9ae20f7c7f8561b824605a2b0cc5490a96153c52a5617835a06bc10f4c93992606eab0ac5590ab6310277dc5031df5505e0af85030a9e505ab09c08b033a413a667c503199d33060af8cc0a46706749194caf856a32ba099c1350266155425a45958fa61f8c0ec859505a151862de83df000251841d25611912a44f49a7517583261c048ba560fa2ea13ac02d560d8a32016e0ad815700b60104052560b808658262e981d4ac0f4c540448875043d581625784a90289580e7d387131f5d580698a808910ea08a2affc38f058e077aafec5b100260b640a2948f06355296286813f294957ee87c8189023a05948e651f18aca4ffc8f8875aaa070c1ca8155f980ae57de015806cabeb16e42f38c9eabe7029c11d5435a3ea04c441c87bd02d54f4ea1a93d28a1f06642874af98a1a2be2af8d3b72bd957be42187f123120cd244cc72d06ba057c249837b09c62262af6c5030b0557ae411914708c5141e3d9888b243249040958506a4af495c80f52ef8e061bfc2da90ed25dd57a633d9312abcf00540ef55e585ea0974ae582d9003a525aaf1c25d046557860fd9462abbf024c05c4f039dce3c0c0f78ece9c5f38bc1738f08a86b577ca1a824b1bad577e128824d1b894f4e78793d3286957762fa9318abb718fc11a51a58686469293fc56b0a9649faaecc90328e9397e72f8fe105d23c92aebc4a9095a1bbaaeac353286d116e269845b1035118e232846309be4b42ae8c70d047618fc3bd548181ca52040cc91af8a620622291c17f02fa138427185230a4a119c8d78770ab9f06540c655cb801e003412e82370b560b62ae2c02b0b7210bcae0c3df07494a5e252929699ff33fc0b2922eab7f1c043f655b9899e4442ad9c637215d55ce0ce9306aac3064c8278087232555662a791b0aaab058cab9548586ba5212a8dc7052919538e89d85d493f3058c39889f90b0552168a39067290916860bf817d09a2168288dc54d0b011b6636c850b223552060cc94809ab313ec6ac54678a06538a320c4fd28cd02ae32080aaa66715949994ca181123282a0ac2db2829517e0d1945ea54b11e495252c989fa4b22a84c69d08761a5a321c4150c85455e2a691572af952b628594aca9c30bf4a6fc6a70ddd52b636a90e89a0f058c8a390670e62341aa54d44d008a0ef42ed8724a90b05f40bf852509b9504e06d83a2913322643fe53fda0ce451c3b6876f0a4a34029c9c5dd0ddd40861ae87fd100640848a3913d272613729fdc27f29e609e29e9c24f1b554ef62a684fb1f6d4d56421858089934e6426481d6a6a71cb43a443ad892e0eb29a6c0db17954cb64248460a647036c58c530b8a1645aa41dc6b50d7e20ea97bc36528b54bbe3098720a26b140c89a52798c2a49e294cc54d23d149e630585b4815b105c056523789564d4a913c2b306f533be67788a2a39f052c11351ad9dc63c841248db0a30f167c2d886eca13b197c24a8448a0b706cca544fd9882611c27d4c72f0a9a55f477bd0410e9135662a484b499df44f42c14be588264d52579c57315e5284641190670a4a148497b43b5876a130a4aec80910b5120e2098483263d209e35e95548fb71f0c833882910864fec23042ad82fa0ab43ed87c287471dec3be866d06a20e8c0be851f0a4615f442484628b43147c2be43b38e1a0da43c043a38f86419c414884327f90bce209848526990a3630f9074834f19ec9d9419b89224d320bcc109020e1a7a0aac3cf10dd018e0cd828d034e51742b388270746018c044815512d625a45d58b1d0bfa) (ReplayFast.packedGroup 6 0x268c4d080491d062b5c74785c107523554710802d0d8a3a1c84293e3088612c426482db05ea39fc74081210d4204d43d587b10b2a1ca473786c3042240da362c02d03c208f46a78e630c8a268c4d080491d062b5c74784b30d8a20443cf8e810f1a000473f83df05ea3a2c2e9933c8d8b00b411e8d4f1cc619144d189a100923a0c56b8e8f0b82428484a83df0c8e3a2c2e981d705b60bd43628e7e8753353c7318645047a327474585b90752268c73e89a11d061eb41078e6f051e03b46f447ad847a010c56b8e8f1346268464e8e8b20ea073c74382db05ea0c0473f8e211d021a8401d87130f5a0f6c0828e888753353c731823d0c8a3b9469685dd0bbe3a3c74381031b36365c17a83010751353e1238e90805308f4a0e85dd27324cf40f0802900a2010c6a789a31ab65a241068d9d1d7a3b0c73c85e700b201bc3cb8d9f8fa607626cec2491d0e3a2c73783df2b8a01646cac8110f3e01ba6a7c1e1047a26846d08d9d1a9e5a2410685c31b3e36541ef93c58bce01649e2556d8f3e1fec3004d9baada366ab72c4b31d7d10462088eb08753388473f8e81096600dc3c683a89ab7356c1248d549a5b010c69653c3808a4cc21ecc23d273621d418085b70bb208f4b44802b009a0f640e781e1041a59f41248ec31d7a39e42f380592786180ab3ece8d1d163a1c73795c507be179cb3e4ebd9d860f7c75e52178a1a45621ecc23d009a485c1ec956d0bb2074c10d8e9f1d5e1c4c75a43d990ea174c2ec83d8a42f08f412492171d1e21d42e98e8b1d8f1c4c74043d99d8e0f64761556d9d62485e1248e82a06f1c4c7454c1d983a365c11f8d92983b092c1208e62970b368c74c82411d212cde17a903695af0c0c9cc49a39346093c1248e7c93473a341208e96934336646d082431b2d267e04490308c532974058c9a115ae057c4cf89a30c5230f42aa955d166e310c4308843108a213c83387f121ca20149b08171025a04bc60e8b850162057c1aa912906f60524120951e983b268456b899f134608f4aaa91290126052490b46298c522cde1b889a115ae26960cf80628c53268456b8629189248d45e2956d1885268652e8c1d1886218442290e50a9e26944d096e5178a5b8c8f38b36adcb064460e8c4310c221143038629189226944d091ed23ea0d4461e84c50aca5292b71c19121f2021498a812b026e05bc013815d2155307631491fb189118a652e8629178a0c9435c8c1c8c5318a4b718c4321fe445c61e56e38c52144c87f8157187a04ac90f56e182be153c38e56df8f4e02e2939d075098d49563579178a0c34954acc4c1da482225c40287a08c53067c314819115ad18a63149273188518a63a084d10c5230749418c42983b1d040cf80e28c53038c0cf8329166e0c945e284e309a231240af855b188621849b08089108a211c0959051100e4394303912f107e307461e81710d6e12d409790f50e8a1c541ce94610c524e7c830961d0606357a939c15f10c249cc42156dd86ba4ff226ec89d0f821cc426e9128abdf0584af756db86ae50dab67d6cf0c814bb6976854325c15b66386831e884b0d746838424a1b70f0c20790db08615b5e163808902295b56398876ca59f4b3c9a754598a0611f4b6a9459104620a442188a10afa147496156d58a061bdc290851b26e947e637b92d08927057c249837b09c61ff43ff914721ca47e43b556d38e724b4a9d5c55b27554b46a2486711086208c8a392d108bd4d9e9b39402ada30d84b3556cf9062208c444530b8dba4c2ab66c16110395b2e2b28544ad930644ab1530f82be2cfa91ec19f233147ae8f588648b0f407c098923c8ac3144c2b085870daa5154910813f22f21c84381928b0ba210ec98756c7a0ce4cbab62c16f2d871ecc8729147108a1dac26791b0ad831b5c8bc56bf8a3233fa2c7c19f0b1d5af60af835d02e21ecc8339147265e138c94e4b6d825602bc5b656bb8e6246a41b0889d237a59aa8f9c861065247cab5cc19102a5564639784a70d6e149c44a9590ad6f211487295baad6b057c430884320ce05f4069932f0292051c2708847102e211430390e50a9e226c9b0837906f605c409793ad0566485a8a8d1512b315ace8aa888b112a419c89e91292d631344abe4c898a9611ec64455c186c2449aa81c5150811404e2ee9502863306cc0d78318a01716f4ae04d7d9afa404c1ef900aad5f158c1d58448ad5b595c34a56ab9ffe3dbcb54c29d1e7d421e1709086ad4f154c35b91bead4b1c1428c92490e46173ca6f56a39f8a260ab50c353244d3ec683886371f615a7e552839f15555a7625682d89f6f04ac7db569b8d8230e2b4cc3df28d933ce2ba8cf2ad2f5a5c7324ed784923b5ab4bce7d048a3662b4ad49b1826301c3608bac80bf0fd402f83d4a38f1bdc8e34afb86ba057c396890509c62beab49c513033e4c1a8bed17d06f54e86aed8ef90ef54abe08380f103113c3e78793a1255e3d32787cee91e1e090c76e56918a1615948ce543f81ca50fa90fc6b72482487cacb568f9f9a3c540f28f3ead1b1a24b2b568b82ce0622adac6f72b6a52da726d0010e263fea446ce4d111a3f2ab44c21b21b95a1e1b4870d21ae40dc3be537d8cb24df2b42c675263d45ee78985cf22f55a0e0af91f72426196e268865b0f65484e2aa9212ad0314e45bb567f832a163a843c32d210e)) (q (ReplayFast.packedGroup 6 0x23bc63f8cf3136145d62bb9494a27f14ec29a84f6a1ef0324041c083023d41ce31385c50c9241cca3550db8aca4562850c65d297542560268301039d40de2ee94e0a0531a9c837831f004a40a26e1c25d05ea525a6dcc2551a591e4e2a6961126910f161e183c50f2536a66e18da9047e36e2805d29f0d6e492a7c3c73125864524a0143d987b20e5ca2a4f85aafa133c94e43d98a160f6279bc0af078d3c06331869a9b3b07dc7994b99858e0e223d8c3670f611d2ea2483c326d51c667808b99068e286c87c88b111661c6485d8a188e3322c4459849d1e6e283c6ce8a1d1442197c258871901aa0b34afd869f0e96471434d80e50b9e17a437685ab0cfd1c6635e86f70a060c94a4387189e6f28846ce8a1d0dee140c32f88b11166159c3a5875b0ec21abc371833f143203542a4835728ea1cc49ba889d113e181c41f91d5096a1c541ed8a128e97127432f85670a7e150c39c83c708924abc34f869b0ba21d2a6cec49d0cbe159c79a88b111661c1428c90e1206235546ce926a9e6b0b2c30e869e9e033c0450e8f2b8a321c1498390e1206235546ce87229e032e6450d8a21142a140c37b854b0e620d846449375142e11fc0728a13031215048b64eeb914220a44444ee583ca3e1a763c6cf2da52e863988ea6973b1bdc1928c18973349141a34b93867e43da5c5d0530cfd2df6398890296c30d4c7f54a9f8a82112250fc00d03ad24e61928fcc926b0504263436b82562dba1a3c34701aa3b0c5cc836b153e287c9268ba10b2b0da4350436b8b2a2df42ca834701aa3b1c5d0836b031a03945c58ec31732287c2a78939126a4fd4a1c8b9301a2508c2a19175173a11f41e1944910862114411860708ca47d43368b610f0604f4a474ec7868e0354a1f8ec31732287c2a783610e6216545c5945b114644f4a248b7da3aa2df2499d6dd227d16560ce80d5068f287c1a38ba10b2a2e74763890717320ca4b498142868f0d1c7638ec3173116567618b990a9e16544278805108a439442187f112662d840b090fb06ae1cc49ab966097070a5c9fe45958a323b0c5cc8935203e46c42c08b930a022df40458053170611ec2ca8b8a926724e449a96bf153e3b0c4998b989da305049854ec7973a3b1c0c88933153d3b1e430884521ca153c87d812b23ce4c540a14933943e058c1aa854f249a24cc44d8ba102860de41948347173924ce4998b930a1a3b1c98387b321ca06448338845153e24de8d884d1225124ce49b8939126624d480f8845109e43944028ec70a32145c5ce8b7d06a6199c5b08a1f2d6a5b8c54f4ec78112056409590fb143d0d1e49c89352b7e429c0a18b6106460dc41a38fcc9d87067c8bb4ebd86ae5762747c3512b9d240e481876c9d1711e4ae6806921b53a260cc92969d0f0db4a74404f809e4ad40a94e818abe4b7273fc48f0b1d39e69f993989cdf13d437f92cc901b2034aee407189fa0e7c23c83c300e1398e0af92a321a605ea710c4af278137a606496409b3b01746ad4d9b842e32426cbc56726f1356e85a831c9aab1c0c30487269a9f353c7c28f3503c63c026a7cd4f1dd607ac7684d4f83ca07dc79749a18b4a1c3c3f1c2d906351ec61668197071d1eb60ce91ca8f1b00c4805472986d20c7a362c50b0e4d1b0e79b81fb1e551a860ce94da8c0b1034b1446038e021e049a3877c87731c04b2b8f12809f013c1dc45bb833e4a5a2cac61b09150f66a2a86d50aca39dc8ce43a98cd61a5a0b4c021004a05a491b43a789124c7a037c5650e6e4f8201dc43d251500b62e892ea80531c4c1f082090c09001e1168e81000e3a1c2e183a907ae353c731823d00523a0c01681cf0086413a014ce8303c2001c74385c307520f5c6a78e630c8a08f4016803b00525a24b3d820d1d1e3a2c6aa8e6f0e26179cb3e86030b76365c42d8e2100921e3201dcd4f1cc6001c74385c307520f5c01681e10c8a08f44d189a100922b5c747933d0ba63a2c389860510b6202401d8e21074e023c6aa403b80764282016c6c5060200ec710400787520f5c6a78e63047a177c028907503ae078416d8e81005a355464e820f1d1639bc2dc85e70c023a0c42c8ad705ea1f4c3f18e8f1cfe1a84003402d9d02353c7318051047a00b47478ad71d0500b66a78e63047a41d40f083a907ae00b473782111d161c4c302885f0f3a0002016cd4f1cc6014411e85df03ae0b6c83a81e107520f5c02c83d91c4200b403787970b2a39fc17a8e828b2b04842ca43d99a9e398c11e85df0f610ea66a78e6307523554361872903c2083473783d90f5a3a1a3d8c8751d051eb6028823d0bbe075c3d683bd210a158c57c47ad85b601442ef83bd09620ccc17e8e211cfe00b409096350b2a1eaa1ecc6c31a9e398c394821b1d16083473785e7075216e40f086451d0635541ef8031073a3a0411e86c500523a3c0a98713009a0f643018d9710b61e3640483a68d8b0c041818e211d1e1b1485047299a9e398c11e8729009a073c1808e828e530ea40a946c586063a3c25982f51cfe1e3474046c38752353c7318645047a268c4d080491d061b0c0e7830102a51b0e11e8d4f1cc619144d189a100923a0c56b8e8f0b820ea46aa81e10d8621d418085d30bbe3a2c74383df074e203c42f8ec70c090e9e01883df074e402c258841f028a007486346c383c208f46a78e630c8a) (q (ReplayFast.packedGroup 6 0x45d437480b10f6223dc6958987072e16b401085a700361a841a88369139e08ec075867f0e621bdc06d8671254a37fc4cb822d1aba24c28e5c19d071d45d605890e7834245da058cd2b0161401e2a984ff0e5e3f1e35b8cec9f8b06448ea4e2f8a2e33ca4dfc55b243226763de889722a926367908de5048a3dd24a0c3572d4d23b639883571c5d102e28992d481633b0c4a089630dd202c445f898713160584430884320ce102c475823186aa08c2205c9871316153c955898f10c21c3491c836d131a1cbc1a995ee816325044b186e90786102c280847d0162103c2a594dd1086211442388230c0e205c7e3888901a219b447681611f8a2674873900712020d4ca1b91ed2a7e255c4df9165832243fa803c50129ba210c4118fc701a222243368d5b200e439e2a58161081e11f495d50078a02537423e840f0a96210c4118fc701a22224336884502c23f144ce8847102e181c1e195d52a7e31f4479499d93b226746ad88fa9f8b537442191470e620d5c3b584d52c8d26a60c8931491db102c05886e91282258c47688d0933b058c95d48ed8a96103c23e88ed13524aec45548ed8a025374421914728ea237441188890cda3f1c0688d5a81631ba4205894112c602c2230cf6f1f36090c7fe40b188fa14042308fc513362674461854f255602c439b870d247223b27e2c5ad004208ec1cb8cfd093a35741a58fc5068d11862d6802104760e5c3a0872f0a9a4fbc42290e5225e1d1c3a4864508c2230c24e8d5d11660d2c7e2c22d1ecd11861cb937f015e3a844cd854d25561adc0588c7d1329102e4a08963072e271c230899719fa12744e588cd0e5e05846ae89310816222c716c7f11c470d4ca53440b8ab61cbc1cb839b24821d2435b8645081626e26aec49d019658ea412c5631a6111864b186e91282169c2cf84610c4624544e38329120e273c41289b918fb12ac1cc850d19e520961cb900688c311e420783c308c223dcaa3882b0f8e036caaa4461919a06442ac82cb104a11e420783c3111211842d6802104760a8c14b8e7c904b20948728e2321f525064a08ec312d525064b186e9128238b463e8d5c9c5b25cc23e847b12b6257c67e897b220a445c357916712cd35764b989831a531bdc665c7310a0652fa4a0c9631c5a1ba44b983971a52256c23e8d5d12f615349f78845225e47a48829117199625026aec3c30a0633f439b895f29ba210c4118d5d25e938b64b189730dd23b0c4b58397274e256c23e850321ce210c7e291471c5a260a873cc7d0af93f161cb93a712b611f47e288e9032212ac1cc8cf324724c5428688bb12f604ac90f89669f8b140c2c18fb79086419c762c0db268138be37b92a49c5b1cc437b86710ed1356e1b6963299db1d1c897916499971abc49a896698fb153c45d48eda82623b2635c4fb25592e761e1847d0fb50b8e1718e2d05c20b9471749b1908653724c8c47d259d258e92586e91322258c0ce85a7135a26be28c870521c254446ad90e8935b1464ab949a982c60584455496392d60e5c4d4897b28aa259c2a4896311d24cfcb5149a992d626a44af8ced12b6140423e88bb135a15342be884521ca4c2487049ad832223a413296a2935325ac2a6840f117626b44d4819129ba23a442190672656135c9978c7d19bd26b64b585011a56256a4d4c519135245d447449a9881e1534a6e8843265631ac66f49a78322267a131c35504c5261623d927f1086446a4b1c57719bd12662888498928f4e0476248ef872e26fca2a89de918b0e5c4e5945513711ba64c289a9033e3edc4d886e912c63f14477835d130a26a4289857119be26b44628b9d128e43fc0ab89a7025656b492d89ae973b1ba44b18fb713623f14477835d130a26a41cb955d173a332c4d34fc5918a26144d485710a26525438289ad1f8a269c7db89b10dd2258c0ca9475113a43942aa91db02ad3f167db89b1130a26a42b88513292a1c144d686e912c60654a3a88a5100a0d5c87f8667128d3ede4c289a90a2633d2784c6dd126926164c289ad0dd2258c4c8cc7519bd26163748963118a12ac1cc88610a06210c422884720ce451c303881728ea26c42ba8cf30a1a145c4d38985222e26bc39b923911de05a489492830ace13849d689909c9f14342614d3d8aba34c2697c6f726cd1ba669789a90dd2251c69e89af246a477c4d389b11f8a4da44d64d3d9a5e26a437489471f8a26b41cb9117220a269c35789358a1a24d2697c6e9128e3f144d681a1283e448c46290ff135e04ac90f89a68dd334bc4d386e90e1626a2374c5b11f8a167c16d8d3d0dd215944d683970a1a130c8ee88c49c9305842a790e69a7b0e5c69e8565242d34f67e289ad072e34f44d493b5135d34be7e289ad09fe00942d882db05b239244d785530e5e3edc4628fc5135a04c46e9912313510b8e7168d2f05be0b8c7844e499f8a0b6c2589187135a1af400980250b3e23140a281311c92393c72a82dd0682075c7194fc599be139c87486af2396269c3829237135213ec7e289472822231291bc5710a2252528f3c21d2c1510462088e669f8b479c4779237135e3f144d4924b8ae2337a7e2cc7f1f8a26c291bd1e711de23148e589a70aaa1b5c8ef935d13624cfc4d451e7832e169c00d870506ce57fc18f51758e0a45d28e5c70b13520e5ca2a89af0a1612ac1cc870522ea) (ReplayFast.packedGroup 6 0x246c39e873f1f1a1dd43b9831f21ae0834a7e8f0d05d2394a3bacf8d1fce384479d820d1e1a0ba416e8e5329fa3ed2362c73706e20d247e6837312361cf439f8775123e57cc36280fb1d663a0c14e8e75041a0c4c59e46c59f2e3d3414e8f2d06263dec17082df05ba3e6471f8ee9273652bc0e282110d89247e39b83490e7a1cfc48f8f971c060a8c1548f4d1e5a06c4ae88235062607740108f7b0b6a0b740e28ee8967b399c16e8e9a923f1cdc1a48b3d1c2e247c7b58f3d041a0c4c6694b3d8e6e0d2439e873f167a382c6fc829d1bfa574411a825524de37b2705c20d062637b66f682dd1c152cf615182a9123e3c9c10683131dba0b747ac491f8e7e0af411a43738e7e0dcc48f8fff05160a5ca518f6e923f1ddc7f5491ba97e531439b837106921cac48d8a8f02c20d4c19182b51f861ddc7e48f8106a63a7c1ba80fb0ffa5494706491b82be0d5439f8b3d056a246c7e187771f920a2c14b8f5f2be6383248dc7371236247c39e94e30a3243cc06c4b3d86aa54fc19193e90e6e14fc06880db2a422cf2a9fc3550e563f0c41983750eee1ff47e495258fe20a8c19b4f3d85360a8c79e551d8a0230aaa71c32316222d3aa70c7f10ff9531639b8371069252eca628a76a9b71ddc86b54c58e6e234c46a8b610eee0ee2a5fc73706a60db41b883491fd552ee192873706e25942708c2a9053a3844af98f64a94708ec0538e18a92f12bcb4e549586aa528aa45c35d1a03340494e54618e620d5c1bc89052cc6200aa2fc72f02c2567419b543b89de0c6aa11d5a3017d505e313842f0c95504e29c84a90a564bec84183f7089d4fd6006823aa7db08f477c53e78be6077c00a9034a68b12b42559344a7c708843618142a7c312a427684e510da552c0228408a78316e432553a1841e01729ccc18506dd0c0e25684a909de13942ee830327031c9c3765379901e21a442f85930c01499e25484af24cd46ee022886ca01f16fc0f485e70c012d7e5af86b716b5401602b806c9f2b1c4c5874f8984263242023c0472c093d862b1844e905b10a44164d89847a090c6dd88751b113b7e7ca8dc504923d32675d5a719d609047b04dbdab4e3e226d6cdad0496093c1208ede9b5b36946d6823f1b793696121824d1b49311e6238bf89c6313f48dd4de387b63fda3bcc4f50ef211b26efcde31bbe401421690089bc7378c807842b1bc9378e214842f1bc5311e3148c469a0754bc1b7488d911a340c71882eb1ca94dae5f5839f181120b69a483dd20ee20b424050a98e1242a28a4c3db1dd936a66d491491dce090476d5149849609147a54c1d983a5a5a2f6c54d0a0617b49655021a2924b2a26cc35d2041116e26c845aa6d3065c9fa5367806251824fcc35513f12d962818b64a4d333f49344eed807a3bb2637c02b18dd43de2ad9352892f125c87b40718aa201c29aec19d2dad4d5e38693a0a6ab33f4a7153498b8658fa8bdc70122f5218e2e28862a68f092caf04c6b8a9631aa99ac4af2915370e98f8dc2a6671064b42531f85ea572a98bc54f2c29038e3a080e299c309ac6704cab84ee32aa36cc5630db133a667480b0a61742442d190aea5eb12b4a6248afa3be22ba973c56b2a494b5628693328993158c26451218a0a4482967c1412a993d562bc8f54a5771444a2f52b58196547284ec56721394ab62a993489e6302349f646ef8e0617bc78946c58d8a1bba38ec1630a9a1c72781d4390989268e19f8a3302c20d041c0941f17b2268c5ee8519295a2f4c27d90e921c21abcac149a382c2140c2a791b1108a43940b88b63015e02cc5e2865f078e41c44d14eed8b964cd40dd4ee580960efc22293e726613b4e2e290189d9f3b349d796789d9b00d421680b8824f0be4093906e9b2709341278d92876b158c1da46c38d863b9478181eb03e63bb2361cecd0d8607dc0ff8f309d9b3b3c76682051da53b960f181e91dc94a966b381e71e154a8635c969aa5171714a35527f82ce08ca70fc291051e387a935cadd15ce1adc572523795822aec35b8abe9983153c6604b0386462c0a8eec5190326056a8edd0bb028945d63d99212930f261c4e550e38a9e057c6ffc40f08f64aea69cc47d0a9e036c1ac8cc09a57456418384c299cb0d6c95c49b18ce24b2a0d1c1a3252d266e0af817c931757ac9aa49638a02222441189b0917f152c207943b2cee1da442184cf0af91f6e06d95d28dd30d949fe40b1917e1f6c05889630dd23394a0f89c723be276446883630e62262c0b18d2b1376129c9a7884324fe266a695c54f072e159428684c302564a8c73190e509a24a82672c0b10fb6258c3d888fa933733f44cd48bf92c61f6c37488d1117e45d44e348bf93a2156c0b0872f072e262c672882513361604421884524fe132c45f4ce593a2262c0b0872f1376129c27d964713362744397855b13764d3c422912f0e9219140b0839719ca02bc750498b88fa34ac4c5498f82561abc4df49878d6e26e2480c3970736158c87148bfa25e43942a781610e5e4dfcb238749085e34e23edc0b10dd234ac4c387db117e0f0c23e859511ba1bdc3988ccb0ce2146c97347db930e34ac05886e90b2a37fc3ed84e30dee24044c7847d01b6505a3edcd2b0fb523ae23e93168fb7058428188eb1202263c1e1847d06be036c3ed817c91d7153c92692d111d537fe3d880b0930f)))) (q (q (ReplayFast.packedGroup 6 0x3752a62c043039d3d2e28c90e899f333e47a54127824e1512a5fc35f13ed52ee157940d049a092c6f252ed86d25b628c2c6af2319434609594ce9fd304ac8174fb58de621fa786c70d063e3a7e976947303193a6e2fa805c9ccf0d848054e259c4a399c8c290b51f69399e7868e259d3e3a6c16e82e105be3ad473390131c493ed674f8e6705d23892786cf0d2c8641bc00790d09e1b0134a7e859d03a9394e7e18f0d1f6a0bac1748fe9216a394a7dacfc31e1a0b747da47e38fc64a32a57c16116e1528e9e5818d2a1e2684848548b8e021cac3be51c1833a47021d0c5c107414a761ae929d0df61bf426a872d0ada156c0af91071132522cb5e87c1225e206c87b862b0b82093c21383a0a917057ca45544f832658340c553df833a34ea984c51709154a6e0ce8089058e581c10f85d3044d3d863318d5d0196127495a827f210602ac7b051b9859a55aa7a9d13b23713bbe04081529b8f36b47778f53048a371a8f7d3f3039d47661bd87fd1006475e8a3913d1f09202e406831c8c9b170c85c880b0c993c9616e82e11e49409681294fa9d9f094476744518cca11425dac16306aa2ed28dcc5150e0246e28e8c6bd11012bf61918afca2c313bc8299180a2bb156c94d50df832a4382868c2fd29a542e62e18037074940a69af811f030a03aa7f3c5bf040240627e4c567089d3eee0038da11d1a09147354f99842251ca7cbc53f0a5e513a7c0ce9907063e6a197c32f21bd3deeb328f1705ba3eea3f1c73d0e1a0c7c1d985f303be005c3f14f5982c2156cab892409e771cf439f913727bd3cb63d984d12d8d3c9e05796529dbb00f48474e559f36384670c8ded851e3cfa5e8c66316bf032c227499d86be385a48dc16128151e163c292408f033c2c16f8efc8ee706745af472b86e6067439583730e6e1dd2395c36906e70dcca8d857519be1e04a6d83b888af077418f43738e561cdc1b984570ee6246c5e8873d0a5e2d8428694fd13392f46b4a8bd1175a44145d54bd197a2504427d84ff18192f4660291d9180d267629787370e7a0dcc22b87730692246c67a870d02c2156c29d857516c204ac0b790e5108a37b4708896f133a1abc5e89158933b115c3b987370ab60584297873d16c204ac4ce816e9c23156c0b0852f0e6e1cf45b0812b02de43944228ded0f7a225c8f44bd197a217d49c885df22e537b65d6959917552f465b094fd06391dce5e8877316bf0da45af83b299a73bdc2be4bd1833a1dce1b98a230a5e115c3b98a3f276a58b451e477386e622ec45c87730f031c0439b85752d4a2f441dc4773a9b60dcc45d88b907711b168ae90e888af1cdc22b837314820da422b873706e629041d983730e6e115c5208b5f0e6e115c1b9819d1481115e22b87731d0d115e39b845706e61dcc1d9891b181d115e1b9873708ae2b041b486c508ae1dcc39b878115d6140c0b0873d0a5e1c3418d94fd16c247bc57044578ee61cf439b852f08ae0da43c0870d06360b3ca7e8b610e6e2544aac88430fe21cac669445782be153c2b487730d8a0dcc39e87370a7e1cac297897712f637b41a883b91826140c8f78c0916c204ac9518ccf1cc61ecc23b84d720ce20744cd845701a211c46004ded8e6e0dcc362873d0a5e4d8c6048ded1826562c5b04cd386be409a5e8c5430a5e142c86787270bd243423b9c7770ee606745afd6d92d0e435c1c7812512a731ec0a949518a0613ec62e47738d8a0dcc39b8951181e1ddc6f687370e7a1ddc0b087730a5e304c28191ef1812334c5b049518ee61ddc36283730e7a1cdc297966d1bda334c5b08c0902621bac1a496951ca91b1639b8373175e06743628775871a0e3c160834c8d8b1cdc1b98369175d0dce39b837106921b141b98a3102c2246c5eb854f0f5e2ac41aa87750eee226c1bd8379055e1cdc4a889530e7a0ee45ed8b11293a022411494af1c991ebe0c88eb686e752fc70886c506e20d4c3d78a2f13ca0dcc401913d2b32269451643738e6e0dc41a483728f5f0d4c70886c50e6e0dc41a487af155e2d7c3e0884522521344abe8bd51237067c48d4b5f8ab6439487d812b0e5605848de833726fe44bc2b7873d0e6e14bc5b08bd1094e206c11580af0a7e1cac29787490e8e1914124842716be2f041408451211a4bcc84147af8ab60d4c362872b1dba43948de912f2cce475c3a390fb26fe048609080330f5e06f276ec3530e6e0dc41a487ff06e70de41b9837a9c230d4c39b8371069238447f54eb386923aaa71fc2a91e7d1b1639b837106920d4c71f86c49ceb0b7c72b4e3f9c7e38463bb8e109c7f38fc7298e751fd20bb47e14e758e7a1cfc29d85750a323f0c17482df1e1a3ed40d685dd2052337c2fa85b49c7f1c0439e8cd28d8b1b1439b8371069238fc25886c11d0538fea5d83530d8a1cdc1b883490e7a14bc7e683231c7e29ac504870d16c253f418e837322c208347cd4e3f9f9a1cdc395855b1c7e1d1c44a87bb1cea3a0e37590009ceb1cf439b852f26122d8271fc2ed05c2385e90c93732ccd38462ba951b19be0ee2706c35513dd37e66fc87249c171c940ac8df9a3ce22326f6c73d0e1a334c29d85750a320c7c0ac85f501120172669d4fd06352d8628690b8967b06540c5491f809a582248dc52f23a11dd61b8873706922d82362c7750eee1b123bac73706a60dc41a48fcd06e6) (q (ReplayFast.packedGroup 6 0xd0417180230ace33f424e90390cbe36bca71838f02d2053c044929b2c2e56ac30b811d0192030c02387bf00c20d9c0528af301d505a61a080231dbe0b34171903929c6197c0ce91a71b4e38d4723816b093a36bc34d85672c2625141708f1f066611246cb841509cd008e17183412c260b340ce91a70e82008c32c8169047e38a41254751822a51f46d34659859a067401182e30682469ca71887520361a7c34b85990922139e8ef867e82d30b341b8814f03c20224114861724ea05a478c8f211dea170c15c87dd1082408c3248ee30c4a08d20b4c16905721f7c3e681bb1aea4a2c80441699f5635942e2928b20e61f447d6886b1df2408c7ab414f859a06741c7835102863c1403f814f2c0a05a432c96651a12139c6ce465982d207dc0f18d1b1e72139e72d951082d33c147858ef5040a07ac78e8d9b1da9008e3ac875102d2193c1a090bf2c264b54166819d234e0b8ca8086590256507c1c7802309ce2d5c17294fd13460c4c2d2862327c52d5e1a08ee116b22d6c37c8b5685cb0b947d98efd05d63f02273c2cd033a469c17183412a02193c85f96130ea24b547158237218e3072171c341059a06748d3941f1fc2375c32f864f217e1d643a8940923be3a141c794912382055c1b384e729ea4124171816a9baf3c946eb8fe106820b340ce91a7283e477c7428e65071e054c1b381051b4e2a4c9f183130f013c966eb8fe106820b340ce91a7283e43748ef8e8521c2478c1c78153291e0d9c0828d9b1b4e0c7454982ef0b9e4d626ebcfe10682584c166819d0d3e36bc6eb90e11e4a188c2ce85cf234e0d0486e941f071e054ca478d9b23be0d9c18e82d9135a369c824c2ef15253f860ce93149e4b159c311962f0b9e4f4273ace751f710b967928f0b05ca3f820b4c0b1195a15cc07281689de73bcc78e8d5f040e3bd27b5ce19051237f67b582971bf9411eb018f8a995b0e6c6564fb19f36336e66d8f6e9ed33da47ab8e0905363cca7b4ce191e930a247b74d9d83ca3672782cef31e163bd41018d5e9de73bcc6b381f71ac93bce0fe93369dcf0e641cd846d01613b8619f816b16b93b7e166849d0cbe41c434d85f7078d39ae9c281d28e731ce42da4dd78d364b1ca0c811a95b319b4562896315b136ee2a88e309b5f1a6c2f4869e8e73159439c86cd0ebd32b61cc845d0161007e00f8cac9b530d7c1b08ae89b1f315c62d8c371896592461048158ad6205267dc5dd03aa08440d69187279a4194854831c99f304649ea869a99b709046ed4cb18a7e514c3df4b679dbe2d9c65882411bad32c67b48b67849e090c6dd49ad803a003c06742e39b4e36a411e82e316ce525c65889ac96cf0bac6c74b6389525b2a549cb5d16c6283c9268a9288bb12442374023833a0cfc22e90e1002300440118144935f128c8ff4175826247d48238174935b36bc77949a38cb21d443aa819d0682022494d96010c1a585c66883130d5a2dfa4a2ccfb19f1250e28c9307135d132628c8d5521da4bbc8bc445d8eb21d545b3416b833a0b344d6816113461cc43d88341067e05ac22e87b30fe2472c1a8966a88bb35bc556854f0f6e05c455380af19b505ae0ce8d6f059a26b40b089a30e620d0419f836308ba250c77087b30f6e05c40b58bbf0aaa04ac24e865f19b603245e7869b0992506411f49439ade02bc0598cdb177d11764d681611346153c4a1845d02e1250e1b187311dcd11764d189ad0a9e221c1b182cd02c21cc40ce8341067e02bc0598cdb128625145e0845d0faa2ef266dc49d2072197cad590dd0495117605980af059a117408d95ab28fa39aa22ec4fb094e153c2b68477092215f466d8bbb1086138c8339147103a1dc422e899a9dcf1ecc770c7f12cd539ae7328c1c935b268c39887b1067e27940b18363135a08ac73583369d0b0b34b09947d10a23be465382350d2e4d742d189af292526b64d187b1067e27941b181630e6206741168337237a22747428e7d056227ec4d694b7145d3a160ce83811d09268e8ef89a29d73005c005814493471ec40ce833f13463b8475c4e978262155482491f49d1b0c64a1f80b1098933e667c8ee69cd71fdc8de87c5113a3412732c1cf212a47026d0d1810e4508fe0038d99047e3a5a6ccc0071d1908fe11f8e6a9b272aac5e98887179d2c26653824b9612364c735824b1b412c267328b091b313b861af8361156536b607294d09b4f36b46d34ed782c23b5a76dc23328fa02a40c44ed78dee39e6398822d06c233248d44e518a1a39062b292811cf2436a6dec24f1e9136361768dd49b17362c12082491c81362e6c582431b19287e11a82330b36287a675cceb1b79392e11f82431e41371e11f824b1b7d36d67288ef49b4f371c6d382511dad369e6d382471b6933ee67d8e4a9b5f36bc1208ee09c6b42d471a4e4b9db6090c7824e35a9fa049435594070aca1d6a3c0ce4b0f0238d276cc5190d5e43a272fc5eb0c45396e2fa85eb0d8539467ab82451b95390e7d582511b9538ee0b88d070f6538ae0068ed89c5302848634d879b623bd41208ee2824f525c09346098c1243b2658c2eb05da38ac6588d871f6209047144d8f85d2390c125824d047e363c72d90c11c750bbe72f82ef05d60bb471a42ef9ca20bbc785526fa4de08daa71c5d310e9536e2ee933ca99f50547b1823f048609047858fdf271a) (ReplayFast.packedGroup 6 0x46411493d52c821dfc09e8c70861f05845a1886126c20ca4421812b168a1fc4187872f28dd2d0e15a8b42a0b353ac9fa8924a0930b148ea9029878e4122777c1611812301c705c72f10c2210c42287f121ca44bca37812106a2435a6f4c3491873198c24e82c5019630e47b0827f01122bcc299d3d50231139e15b870d0aea175439b927d075b1df4331849d058a032c6ae8fc920721a7c29c841720520fec82c42b782c2153c2738533056e375c955886106522b8c42188451bd20d5444d906721ca0dec4cd8171055e0344057808926bd0ade1d684e718763a147778de9056e2b8c54c83571c150ade92683550e3a0adc5ca4eef8e0a146430e87c901121c94165906d045130eea8d8cfd187537a6544924d168d375e62f924d15bd14ce5da946115c5139e55d848ba49a302a1d6c663093a0b140658d5d075a40e467c827f04fa0d241808dd6875b032c24e86630ace3f2429f83ad068637a43b143ad893a032c3318fc9082a14cc29c92c105ee0b14245851701160eb4931811909ce19fc57944e7882a14cc29c8d5d072e032c162849d0cc630e484684e704fa16d49ea870921861a62245cd5d01960b143319083015609f21e3c11f0236513424542f781960b1424e8663078e0bdc04592430c360464b2a848ba7aa1a6217bc7050a32357406582c5093a420ca5492b520624bfc08c82f727320c6a1e3c3c7058a0d242454e8598c2493457043c781960b1424e866325820f1c34d8daf082a19fa2a0c5950a81254e0958eee8e531c34394836921ae53a4a5a838f05ee254a6c9d62f0d3d2b3e27c8b808a830184819854f0af2067424e8023059a3c842a08e8518c2317c9da95991b26210c4228acf0fe243948978b9524324dfc0908749025602bc1a880071fc2523c08d930b063d3a16011924d06c23a122a0c19d06ce442c74685290a824704064962a959f0cf45675049a10609f281cc49d0cc63574a26869ea06706747955023845a366280dd6df0fc91b8619e912f21ca1cbc90c874721a2058437083389f8321847d9c35f1f5b210c42287f121ca3c9689781209e431cc43978c608fcf170439781612cd2599c19b81bd045e1f9a52ac7050ace33f476386d7291a295278fc35306c2302a370c22b1779190ead883430baa1b3c37087370aea33f432f856724d21c1c89b84ef236e40cc20a864324fe151278cd66929c25a8277fc49d0cc6357406582c5228a1a7c841944d1dc333e413e4c3b8e0a45342648c3b24910bfe17f87249dbf1cac9884e8f8c2e52749b8418b8322062c2a1877c86ff0c941bf45f18a3235543f685f09d0b2b8c57092b915bd2d6e5c891ed16b5399655591ed15bd382e15b91d897331464872912f173130ee20a8c3a8c1312743044de9aafe4ad46ae90131baf490c8414c3d856645f261dc65f0ace12741e38de9089117c60ef805d001650a2245c49d0a32198c61c8d5d256a032c30e8089210609fca81848b0d3218f42f8867e9873357484692b4986f39a45f8d0c1280111d623a80b0977b439489781710e9202bca6b4b9982de435409586af1c152bce24a952c959f584c6ae9083256929568788720935b2114aac46098cbe0f1c34f91c5082a18224cac49d1e69264e0619230892f065c24b84c48c07065c5cc40e394324b0452f406181c601845f88af303222b3a071c06117e2180c61e835701c630dc3988a552c320584b61816f255604ac8708c3880c326b45678193135a2b3c0718c37132a264c52a96191bae442c1b3818d00b613aca77831f059e01848c8802318762ef471ac13d23812ef63018161187a2ef4950836116e1375e4d68acf132a264c6cec367289d26b60718c370c0630f49268a548c07367456789ad17e2375c61c8d35132a264c8bd83690c05375e6ce8acf1bae30ec0718c372b32210c422912f21ca1fc452a835f0241375e6ce8acf135a477c5f84d9d9b3a48e461d4d9d81c630dc6eb8bf11b3a30e452a8861108a44bc87288430fe238a61a981209baf26544c9960e9b3b26544c9836d18634994a4540e381c6439c5f84c1d832205a25acc3a70a2a5a025abc61b1663022c9844af394aa038c61b89ad249a30f24d6c0e3186e26b461c8af318765664422912f21ca210c3f88a5506b20482579c9ad18721c340718c370a0649f461880db2aaa419c4218658935b26544c98519135a44e461d49adab7e2cc44c98995214e2ef419180e3186e19e62a68bb481c7067c28989ad0cf2038c5674679932a264c0ca804117e247ec61d89a30cf230f24d6d25b187501060ca851302b6464c02091229347065477f91a082430584b33855b248248649bf92110241038e0719297187119e633c866d0ce205a46184679934630dc33c851303320ad49838b308cf31cb44d18c37132a264c33c49a38e5a26544c983570eda4ae44528c39100a269cb5f837916620c8c5de4903ab52228a1d0c3a126a519e67478902862f0c5c40641558cf205524a2c47f288921d66b88f1504023fea22ecddb1ffa09247b7424ba1da1d720a7c0e5195a12440c881890a82117443a824b029d21d603f9439022e501c8844759995a0b2c040811c8cb358648d844e7836206b41a28349058a198413e42e386465182125c54108ba13d4a46416981ca1244a3f8470829f0394013947f279d02964d6940680471eb4166819d234e))) (q (ReplayFast.packedGroup 6 0x205461a8c63188a30ac27d91b1176a4e2415a8c6b08fe210c8438f13198130d61aa815f0ade1554253872f186a18143fe888b06f61d24213881b28be1f0414495548c0b419c99586052aa930d6397835502be0dcc2aa8c3f09f646c45da92570e3a0ad46eb8842902b057c2aa8c1b102a318c8718c54902b129c397881509f646c44218845265644bcaba4815902a313a60dcc3f183634e461a50598aaa129c5728aeb15a615a427d91b10e5e0584abc5049968a3d367a68c4e9a7743948de8d3a984b13ac954457b86861eba1e3c3c705662e5a1e3c2af0962270c4e382b516920f1c04481c103223f14b138c3f0452054c6128c4f0bf204ac1e184790af53d36869823099970afc6654f1385121fc41984e038e1a0db418f44e79c0645bc7a644bb8aaa356425d813115590dce1b88f3b06e64c44339867b0e0215d4258914d1e2645e405885192a3613249a284e6a053005c98c4f5f84f6545c13f4f3b8aea546c66f90a69e5b19ec60e4f2597922edcb678bbe973b036c5ce82309e43057c9098f2d213534ee8978d3a9e3f14f40c4465b955a057c2aa816f0cb6487278cc1312791212e42591b09dff03945f2448781ca121a777c3e127893a0620780db2652138496f4815846220543e04e0d9116419c3f895651335375e84394ec9b3b46842988b3c81d3039c07480269a77599cb2e92189997197430b869e91930d0ca9448c78cbe4612444c191260e13a498a808921f2021409b84c52992009c18980e100cd1b864448060871346f479240e38dc223244638ccb13de367437080e3004629b2071c0e300c2155c3708a6b199627bc0c988c711920d9c020956114d2292423f93f727de286442282c3225e0e248f4833d1455332e01190331995250e6aa819d1285332e3708a6b0dc229b40ce80e300c2155c2ca8a6f06c64a7c44e912f297a47a450c8d3b14552e56163839097271c2418d4ac5ab020472164c19306ce2e4c1c782c929452a5666f944e8dc31ec401190e70dc21d9c5628161033a3cac54a4ac59d0a316254ac2cd0ece038c0308559152a4934b098dd7158a1bdc23f8cca952b1cc42ac8add18ae0d8c37b94b7221e227435793a521ca46f48979667066e52f43a482cf04562e3c322833d15291b860ce9177059a06740b080e300c215642ca8f2118c2316cade8b951e56317c430910510862114a8987f10dc11dd60c983671d1a470409e87749c17197430a869e9b2f15b4207867128b62274b2f88a09a6b0b0c3b9833d2981334e0b087b682d319ec0b44c7fa5f63fc25c8c4851b2e39dc6584b5b8bd21c9a071ce8101c61eb254ac30d04fe04ac9014729994e376a071c41f01c606743948f2b18ad1ca620f80e314d21ca462d81610dee46a473c889d171e44bc1a0833d18b24e949204a5fa96e341c44e88af8f66222c8de81208e533a0420f80e3136a26e401188af033a1ca469a968d07211ca662b87290dd64e9480048af883e038c011819d115e2e3c19e8f2b18ae1bac9d28eca915f08f4394834c8e0f3cec383404186ce0c6402043859f360e147f546cb9f9a395c73a82ed092f41bc80043b98a9a1cbc66940e380c20adc071418ba9c2529a071c0e30e1a0ee41b6818a8773038c1dc8a6b0a06125c51d870d118e27bc3658a6d0baa49a4357953714551b2e4f781631c1a1cbcac443adacb6210a17bc70d0aea1cdc2ea927d075a1b2a071c0e313de29bc24b8a3b05ee29aca3a889d237a0d5c3988191061e2864a53815d03123f1406880e51492516452f40e3892e28ec53782f714d651d40b18b3f14da228c3e2889d237a058c1ab87310fb6529c07142f7892e22bc51d819105ee15044d38a19068a3b6c5158a05045a0c8c7af48af94de125c51d89ef02c62cfc61d8a6c892f231c46488af13de125cb078a6e892f22bc4f783671192231c0118a6d289e29ac2a686f7092d22be457859514dd22be0118c7f14d9125e1b388c711920b34a1f849714be4b4452445f1a9c20cd22a0c5772a36337cb5f42b7856e150403088af16b648e432f8a950aee153c2f881911db6408c5ca92ab17212a5606a8e0b152a39961b6870d03152a5660481610a9e302c73c8f1f2cd2133c54a87f69c1715dc0b09239181617c473c86f7180d2ea626791a88be3295467e85670a32546c38284c91aaa1fb48bc873b082a450c093831d0be2005c0ef4b5b86961eba54cc861180d0f1e331849d058a35740658191078e5954331849d058a35740c8926d205122be03082b7061f198c24e8d5d0196064482442b78a82018415b830f07721b2c1a588af16b62ea456f8a9910c237a642788052d412ea60b0854f06aa226c5a28ba910c2210c42287f1225e0484b50834697532e4478c8c5c96b705842a78c09180e1cbc88288610d5e2114872912f02e205bc3a480af02561914921831121063a82457c1610a9e22bc1a98b5b1cca226cb5048af975230249da8c068d971c34457948d0c850ee638685750a32546c66f924926aa0ee490a914d0d96184c33d95d709cf5a94405430f856e3bfc273830f1bd12d163d990e520ce211449b430f8cc6058416280cb1dde0c3c56f8e0b15c10c3e06582c5093a198c0b0854f176a0d5444d837b061e022c9218119025659549ea936115e62d0a187cd5d058a127433180cb210609f4055844f0a5e41641878089043e) (q (ReplayFast.packedGroup 6 0x58940a7462b8a62460a1e3c2c52a56070491d93a2878b0f1449083c500e20f1c57284bb82be0d7439884dd084a46f419b828b0eda0a2445187c52aa911c6a2d876d189e10863368c1c878f0f1403883570e6205842b68555094e0f1c1bd8b7d0ffa19b4338881d08e2313a1e3c071078d0f16131807118ca058427d826300e2275c4e982db0aaa407c4218845109e419c872880502e205bc097812d078a2bb4aaa9129176a0d54049814927121e3c3f79048878b01c413189d513b222245a882b51a250bfe15a8b5085e30d644aa40718b760bfc03887e704c61554178933f05e20d740af83c524261ecc83387f1228e4cbc4cd873109c60cdc1518770878b0bc41e2815f0ada146425887310e0a49247a5914d0bf21abc5db865b025605640348c3b08422efa1e2c555267e0d740af85190e0a0f14790921317821abc87287250ffe18741bc832316950f160af856d0aaa129c5eb8949129a441c44c872d15f65af494e86af0d6a1afc44e889f24be1c94872912f1036205c5db85f90c3a05bc9a9862b012e13f458684b307890bc6258870511c245347a586af05e2407c88c88450262181c25d8c3b1e3d0bc67a586af0e0a45341b8863111be2f6c17848e192422ab46eb8ae691bf15545458a7f02c21cc41ab81312d8918c638285190c3a1f2439286a729fa4aa2178c555155a2b1c098832309fa0bc22f8c08b0946540a17fc5bb05fd0cb65428e3115050bfe03887e704c61c14b608c7f04c61f9c03882ff06e20dbc19645978e0a497c4c79242865b1c1418d82cf056a17c217fc7e700e20dc413182ff06b60b6c2b68555094e237c4708a8f1516058439884fb2db6407c85891a3065a210c35a86bf0dfa1fac3f8881d0c62165a4abc663093a0b1495a8d5d0d32186c84140718fce098c61f85bb2a361c1428c84b12096057c549914d1aaa3d2c92486af0d8e17e467b84fb213648744ab8bb9025613245bf90e102b204340878c3b0d362f1433a807117992a4e82c84fb06aa0dc41a4815f0aaa4d8c80f9389168a2f7c4218845055e05c439787f1177a0cdc1208a92a0b3319cb418bd8a0971c145598ae902c204c427d9255243930fe28c924f0b7630fa210c555094e0e7c71892c9106220e440e87bd084205c261fc2630fce0dc482582ff20b213ec2aa8c3f16a60d5415a9388987f407c42290e52546057c2aa8171025a04bc897884305b60d549b7872f187d4166633837105fe2d342aa82b51db2525217fc7050a3218743e482ff2619412e13187e70aaa2bbc574901f108a44bc76c915499ef2f6467b8c289e331c0c37f90a09e273a7c18f4c3f8e92109c61f49c9856a22623f3c7e719c612c4008c1910a32055c0ad801100fe05140128d3892ab0acc9c447e79d12098c2a089c90fce248425889db13be34e23f3c4fb1e3255f442287e71e3212c44aa89571a712ef60b091bd2a6a2ef24e4c4b11e26272c4e48d389e2712c4789835b1782253c4a58d389e2712c44e789cd1a710f1621383c504060f9a074c7ff225e3b6443240e78aee039c0748f13004d264633889909e4b2f243388f24a0930ad419644718922039420684708fcf0d5c0b0872d0ada155425390e5237a44bc40d937f2432455487b84270fcd406e14b96dc9a7315dc28c8191245e34e40b2938a9e9b3a7c18e45f182c21cc41ab85f0822b04f408a41cb80ea056a08ac34303960c42040c115209658940404f1fad3e2a9a249c35d09251f9e09687e69e273c7c88f4e9f89ee17d4b2c4dd786b62f0269cc5190e0a150487096731f8a12bc092880a98ff1c14398835706e23a9c5edc2cf0f912f2e76c92569783155436095b926b52dee83391471a01205687e86408ddf4e1c25c45d58dde0172131cec317b6098c1b9c13126d9098e5ed837316f6098c40a872b0aaa0dc4557815f06b248fc9a68bcb02fa37fc3e08bc10c0e1754ad886af068a35641ce8d5c97b70dcc5bd8263102a2f54572815f24261c343d99067046249f46274b898c3e55ba5bdd23904c70dcc40a872b18fe1c345bd82630cf61e0c1a88bdb26c62e247904bdb86e6205463f8b7b04c615542538bd517b6407c302884284c70dcc131815f26c63d34909426382be20541b98bd51796098c80f4c7f902a306e39590c897131b046314b7b955e2b9478c8aea8c6318c419b48159d8620522f8c5f106f5205669c8373102a1c34a46855518fe057c674927d24f6412433686730cee43ecaa0812b19ce490c60d87b7172e2e244b18b7a98ff0dcc61a855509622b4c57284fb2362058442290e521f61edc0958a9d24860d0c5648c6b073e1abc63f83109a732054258837105ed30d6386948d06da380c0c8818d1d3e03940588888902b399461a881498ab19ec57f481586e6155482c8c5518c62d1440a4c5586e6057c2aa84a7102a1ecc3029048988b08c46274c359cca107c61a815f06e61c34a4682db0aaa0d546228c5521ca05c40b7812d025e30fa62ac35502be0dcc2aa8c6313a213ec80f9389056a210c1578b4f20ce4f741188c54988b1f044229555203e0344118958f189d30fe397815f0ade155425391bd225e206cb33833722aa1d2404b81bd0492406a61ac37305b615545728aeb09f655f43978161108621143f890e5225e05bc8aa8749025a0d4c3f3481586e6057c1aa855502e205bc095812d2486) (ReplayFast.packedGroup 6 0x3a41a9850d08e205842a7807107120504954924311360dec15a854f16562d3c2808fad23610e2607483530952143423882ff0e1a15d40b0854f11362ed4405837b02564aa47a682cf07120ad4587438985da0c8c5b88b4e85ff03a40b0854f07120d4c99f889b1016344c09592a905fd11c61b8847119d22316386948d11e511c691a850d0a9e11c499f89aa88e3153c0748aaf15da1afca30812b064605640448a8c871303a40388aeb07122bb203fc0e900e20dc462b89c713860584238807f11e62312486c49d21012316632873115ca0d4c1b88ea7084a137416791bd066e1f240d3c2891f6901fe0748c630e5e156c1b8807f06922f540388c5708e22b941a981611382271448b890d18ca2e5c1628bbd0f821ffc9a088c51a26034433d9521051202ac6fe407f81d201c462b847106a6058428684a91386271c63a9235028243fc9548c6312260564632807f01ea043c3868f4d059e0b4cb3387f70f8a069c462447186a614344e189c703223c0c87f930706da2f545a48c650e622bf486c84709357057c2a780e917ba0d6444d892115fa04ac9548b50933315cc3878cc492ab103479b8170929b105c86583ab092a04e48524927881e2552489c0e915ca318c4e48b48921f1404abe418b82c2062ca98490dad425384b3543c786860f1a479c70d24f619dc339873727fe01bc493913723e24b4c60f48f18e1a0db48928e8e87eb19741fa48ef83224c6a23ac399073611d2462cc4515c91f561168b9681d316ec07446e18ab652ba171cbdb174103a607494ad05c51446a2a83970fa90b8e074801100e21c14288854f056e107c17185192a363d2c3f68d55229a1b1c5b988c50dc20d7426c892106f204ac19190e102b22434087810116fe377a370c6310e0a45343f6951b05c6144415b854f19c61d041b888ef168e308c26483230a0211fc2be96b70dc123160748071002218c417185110a9e338c99f8bd28c633d2ca8d851919ea44ea171c511056e153c3828ce3155618c457187ed05c62a22288c70519c61d041b888c5179e2b744da815f0a223d2c3f684c916820c8c37090b50f911b863278705229a492428c90e102b2043408781012952479c61d869b00c218f46e8827d06891446af48511189620ac3e382308c6323c447993132bd23d4c56c45978112089a288c9b50e82231498995e91ea64d543368c4b0dc2308218bc6af232d03a60088071062e14440748597249a2664318890f16960ad4212490f95f60c8c4878913122d18c65eb89c91619165e4a68371135618c42a7815f06b2226c1bc837b135a0c8c5a9815f0a9e226c2cb8378935b0ad458949ab929a1c140af850b09520dc45ec83590c622d3419182b51066036c62985731d3e331a2cbc54f135a0c8c2cb8fad13562cb24d6c54f0b2e3eb48d88501177117c605884911dcd03a60388011062e144407485f1129a0dc41a4836f0c6226b41ad8fc2935b0e245588323151d17c62a78705129a2acc4d68a910646474c8d885810a0211dc566808b0c3617c4903925e935b2534577854f10924c3435784bf02564e9c8ae8acd108a26ae28091b081d325345568ae715d22664545832306b603a41bc4999929a0dc4318498f893a2f424c4d08d098d261680d948492ab11e495b45f18116186c98185f0929b33a4a8d8f4b11c3492436490f2915f186c2f8480ba5464394422955906b2134473143b5827e0ed2288d433062f00440388511062e153c1b888af1016238499f8c609017146438283490aea1cac40548af86e20d245708705115e15d4395851910175a948a68d25247e202a4a4c12b12434a8c73190e509a226b218bcbcf136626dc4da89b918b22b741b88705122e316c2ba8c310e560d2491f8d250a325a942cb83170639245e2ad815f15f6441c94e82ed231d144600880710a223cec74288e1915e4c3c1aa85971f5a308c2809558915f0e24571451195ba31644dc89b506aa429c62d8d07115e13721fac1cd04f9039e8ad92e480bf06542ae94a520d2238425485110aee1c14925951b21c240c481e813901ce0fd4406805f2c460c72470c14121bd237e35789bf05be2dc244cc67b2621196e23d865b277d1afe1ab854f0e625b0c87d4011802215dc35f43898e5a153c1ab8fad2d863e141c4889c90931c148674815873a0f9a008c54100211fbe3388eeb28b51f9e3368dac8d7f064487c951b19be42ea32dc8490b01162614d8f6e89971cbc23d89850b02132c42193890fe22bd4973458788de02c2249d28122290f161168b9a84c706c4a00407180e20f140cf851324b60f140cf956280e301c42c3835d02be0f142898555033e055c095849302de1ecc833958d2db901c61e285130b0e01c41318371033e16241ab836f1d5635bc983834b151a0b1415a8e948b130f140cf945d0a2615c40389481260e02c425285890a5614c459e818902b63f1467f80f713120c5c0d689ab122e266423c8d4e8b0f0f1403882630b0e2bb4289815f0aaa0dc4a2e819f188e056c0ab808b02562054616458780e2098c1e285550b0e04c4289819521f61ef444b92ad24b631a22c3c26300e22f744ea89d9078a144c67f43c5878a24842c343c58b0e01c41e28bd50e620d5c098855521f61ecc3f8902721ca1ffc8a3876b06f2133c17094108b0f01c41e282630aaa31942c38bdc829f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b0c2bd870d291a062c157809702be0dfc15982b5068e2d2c0e080890452201c30f8911184d0dfe1bf8089100e0d640af80710e5e135c706959a89af0acc2ad815f0ade3b0c5c781c11a761f040bd899b0462135c068828909f2312a1bfcec300e2156c1ac815f056a2d1c3d0837f1682129cacd888b20ce18141188b3886ff3b0c038870d18ea12a4286814119e63d34921815907820b3c59480692cce1b8428287f50d5e1c4c40b80e9902a24d204bc2af05b60204761807101d22b9c2ad82b3056a05841a98a9b151607040448229100e17e430f8add24d6401c563959b243e1b8426d86f5112a04b409782d12b2247f47ac87e5012e36ecb6f418b9d8601c40c5815f06b20dfc38d8b4b0112201c39a8c5892230b2c4e581c104525274a97923f0d0e3144587807f18811cd62aa8ec3169602240af93e906f6034406d87ff18a243940b7812b260619ec437471b865220cc1ba80d101b61ff462890670cf605ec57f84d12aae309a320c0712b3604820c5c0811d862b9c1a9818a8af7061c0408ec300e20dc45748c6706b2057c2bd82af05660ad45cd8b4d0382022411488070c3e316ca3386b7243a04ac612836f165915ee761818b18cd061e0c38af6896f022c97c4187830e12dc0af8ec306e215ec5eb89b706b20acc15a8c59068e2d2c28692a902560d2461c931715b115ee157815f0ade3b0c03883710ab60d241ac91e105661cbc5ae8bbd0f8205ec4cd823109ae03441448bc909f3517c2069520896f3b0c038837106920dfc49c8bd686ff0d640c5cb4706f5061e0408ec315ce061c15a8a8b00e23b0c0408aad0d72509456e850d255204ac4df418780e23b0c0408aad15ce2d1c1bf408183160204042d25d00e102060c580811dae01c2040c18b1d8602041e2835b032243fc2288187032243e41e2808500322222228c0b101ca32b20c3c07106e2061c2c5814306960ca47e6418780e23b0c7e2819121f251d444e88a50c0e20145808ca116822ca40a98b4f02561904599408581120214013892f057a585a040cec306b601c437b819101022d74192890928ea2e3c452850d100a4c1c58081428103064487c8ec306b615b42bb807109f20c941948fc51296253c5db8b0d2176058439894750a0a022415e9307262a2f3c44e88a309ca04aca5084a70aaa5a9c87291bd0c0e0774293817317ae0cdc19a84b70c821034057822b059e0e745df808108a253bc0c392da89f30644761835b00e21bdc3b39475113e229441f880506ee0abc2bd8089260e4c8498a84f90a1a04ac38d85f90452070c0a281650312039439a91c7061e3c9239acec301d20c3c6c7457b80e23b0c1ad81910dee51d44528805160243e458689151222242485d8b40878b04dc1698128831715ec5be8e650af63b0c4e789cd00e2062c192832917a22f620c5c23d1d860f141a980712a62062c3ff872f21ca319c66986290322197c76d8d988af715ec39a894d108a43942a790fb025606444d48aaa92772d1403847358af6253442788050e6a2f4c49d893d1a2622249164bd38e6a253442290e50a9e01c45e98661246a0d0c9bd81911f8a0c3c7588629009e10bc7564735929a2114872854f21f604ac0c8931506a61cd25e9c94d108a4394038854f0a065b240c88fc521fe3aa418783290c52013c75f90fb26f604ac215842f13520ee45a94bcd80e2153c281884a935b0afca4c473580e2153c28189b5135a4e222bdcbcd24723b0c5cd87350af62f6239ac071064a1cd25e6cbcd186a3b0c03889cd139e0d4c6338b4716022f464448b4c979b306c57bcec300e20d4c5ec8c670ab62bda39ac1911d5108be39a822f066d2f162ad91e8977345ac8424b89893a197c34c4b7d9bd225325b9c5fd07c52d462178ffc969f0b14065956a95070ad45414b4780e21ff43ff87f121ca44bc5a2d59b1c512d0e09b82d3061112362aa855900c1102e246840a967b13fc35b86ee965b01c435b835523121b82595d59b0bf2222c80390672a652c3e331903901963b82581c6eb0692400257ed1af23412bee35e8fca80ff08c406d807f0f852b660b7922515b12b8e0c88f028e3b0d5438e48bf88f622fa56fcee727652b663338070921b030c4864acf85962e22566c5b918ed2aae1b68f0c88a3159c228482d806220b2549c24f1b491b1638286c4950b024c76744dd84a21372541d1f300e128ee0fa95f493af00bc7f349d3885e42e24e4c2fd29c9270e0189348937316fc9a349b7aaba01c24dad1ed00e126ce0718a3a876b14341da403b809600ea4d5c48926652536430807081d31c4407449178cee19cc33d80b10b69244e01295fc90171b54b4846bf8e0639ba32ccee72d5913760498ecc89970d8c26e44c5a1960c148b3447189ea1c24966407f9052249a038cec300e201fa1c4c65f05ff12544a696ae80e303a4038837105fe0d4c1c48adf032211c491c8c3506da3aca238c071056e107c0b080e918be462c35f8acf0cb10e26074807105fe05841a982b70a9e4cfc6ff8c5f189a556c62e880b2dc23eb40958b432afa13e495442ff85fe0644a1c838919d21c341b6912509890e2617f819121fe14349838b8102c2153c074816f0d7e43945ee8b510ffe2c0a17fc50d08e20bfc38680e902c2153c0388353071223e45758fad2afa140456494cb00a62b6c2658ad28713) (ReplayFast.packedGroup 6 0xafcb3a8fd3059e385c17686e0857f05842ad838322f2237c7e642bb83260d9ca5182bb071d06961b383190aee2a5202dc3190e22016c071891312a62cf202dc50d1a62016a0c5c071181e2eac4b48abd12d630441b08bc102663014606850b032243840b6c139245d025e3578848808305b404b91230082068c0958ab1034a2aba04bc07115462ebc5d88361032a3a245d6809723325a520b6c18b224604ac02081a3057e05b457586f70e620d843b5889d0c0e47d481d92dc82db0d845e0816c857f2bbc57681a5a43e05b2020c1a106ce01049258d3d1225062e289857100e20d240c58ac115860dbc1b08d1d02662afcb3a8705059e0c7c72986e11d3e0844495418b80e2065402f8e890316304c39883612586227430391f5233230220c5ce8900be062c0ca807106c22f048cc8c068317065409983510a52468202fc1950a2615c40388c170e5e061c60a870500be43846059673212e12bc09284fd1e9a4c845f6418780e2305c0ca8bc5112a47f48fa9199181505b638580e282671ae404bc55b237d021638784568103078c78a4071812e25344219067065a0d644cd80d102be05ec271884f100a489c118818b06e204cc038923502da0b2c0448cad2c2e021404082f7030e3dcca854085810a025a040c94d108a43942a78b8d092248249bd4071812e2534421832d06b2213c4029227108a44bc87287f100e219041a34071831604cc04b894d1086419c1968359133603440af817b09c6211c41f884521ca01c428181c1057e02246569617293208a42fc87150d5e0694040870d293a4b4c1bf4081865a0d6404b894d108602044c28f9c834b56ec6384081865a025c4a6884320ce0d644cd80d302be05ec0a4814700e2213c4028ea3108a44bc87287f10a9e02041b8836f1ae63c5c9bd893b005e31bc0d289dd0f0d05b60c58097129a211c41f884521ca01c428181c1057e2324057816d025653fc35787150bf206ae044822882670cb404b894d1086419c1ac899b01a6057c0bd8149028e213c4028071244e3a8c0c582db108a181c87287f10a9e140c0a1837506864dec87d8d13006604ac144833706621ccc16781ab05a20c343f286af0f221e3c1c9813286eb025c4a6884320ce0d644cd80d302be05ec0a4814700e2213c4028ea303160b6c422912f21ca1fc42a7937b21f6344c49d80330512246448e951e865b0d4c04b894d109e2014038837b055e140ca1b8329108a439489788430fe219040c5854f21f604ac9bd80af228e51d4303808106e25a8419692f321de0dd44648aa111ca238c321950b030d0dd69798aef11fe23f41a38acb15c21c340e08089293208a4a4e83750d5e4b4c638837e86eb3564635839d1aba2b52196ca9106ea050c91a83432b62490c544832d19cd0dfea4e8617122e1e0a196c6af06590dd65808a8e83170dfc0af8375031612ec04b894d108e205c422860721ca210c83380710a9e140c1ac823102f6266c27080d101124a0c9bd90fb015e04ac08c935f25e643bc24883c686ff0dd40c58097129a211489790e51086451c3f880710a9e02041b8947521f624ec559812b15621c34aad92f321de49ec5548aa505ee19b44b18aa68317025c4a6884f100a211489790e510861fc483380710a0613440af818b09ae4934941823106fe2c2caad83550c822c4226bc94d109e201475180708317062c268c09701020dd45418a7e89770abc5e68096878f2ecc5dd93ad178d0dfe7518b1286eb025c1a989b48317025c1ac89b4812f025c25d8ec3010201c404b86f706b6062c1ba8ae706fe2ab40b0873128ea39e444e8a9b237a0af41a181c1272e0cda1bfc18b012e3b0c040835b00e21bdc192890915ba143403886f7255204ac60c43758316025c761808106b601c437b855b2d4e444456e86b9155a0ab6044880683173b0c040809706b601c4545947521b22c0204bc09703160dfc156870d291a057c761837119d20b2c93e88c505ee0dd4a858187078e26dc625806100fe30820c3c7372a5e19cc33b8ec72a82245c5bf8186878f2f245df807f176d0dd697e92f2855b1c3439b8ec306e233a493e952f0cda19dc33983c705ee0ab46578375136e13447638343291a4df448b44d1856a2c321bac2b516810ab6761835902be01c41b884d1136e0dd4194948d161a2ce4aa080db19ce0ab4116858a86eb057c761837110660dd43ff90e52a925234aa08ce70b161edc06d8c3289a32d046258329170d0f1e1b888c486ff3b0c04b818b06fe273c4e684d118b626dc5ec84d705662e6c1e3834303822d0a26bcec30316134462d855506fe0b2c0448ec306b2057cab493e9015e034406d81190922314a268cec3012e062c1bf82cb06b2020403884b10a1a554c9548325025613441598b9b00e20c94761835902be0de456c87fd0ab2419c31482312582314a268c37106de3e0a1bfcec3169a01c41948ec302be0d6415a883306ea036c3fe8c5320ce05ec26892290bf217f45988c288317025c0408ec315d2062c39b8ec3010223dc47a8371059623cc17b952f15ba058433b867306fe2ab47638f732a82245c5bf950b030d0dfea05807083173b0c040807115160ca40c5873711ee23d4a9786770ce655046738a9b26ae53320c5cec301022ab40388ec3010223dc47a837111e6246c56e41878392185c2f04097830e)) (q (ReplayFast.packedGroup 6 0x5aec37b8f2b17a9094e099819d1e5604cc0ce8253172a04cc0ce825302ea017c020823d1dae2d240db8f15298a073c02681528593143478a941d0926073a129c133008208f4011834c83170e1475b41878a1a038a099c17500be0104038818717e604cc55e815f059104ce0388bab17e604cc60780b312d625a411e818b134e2c740db8d390a32064487c94391c82033c1a28daa826702cc038872d0c8e4eac44a88930f761f640998abd02be1eda099c071026630344d38b1d036e0ac4129413380e225ac4b48133286a0d445718c04830f061c16882e318750bfe1b28cbd0fb5062e038818a85c705d4038850d030e159c4b58969008208f416886d50db20d148ce42d1808205d4038805f03173b5c606418782ea01c45d5805f181e061c55e815f06fe05d40388563030e2af40af8c0f0ab6010411e834f1756017c0c5870517321f0444e83651a01062e0388c0f17560b44606418780be05d40388c0f0e5a2eac0c38c0526b6062c26784fd11162f9c8a387690cda120c3388bfc830f05d40388041047a0d3c6078bab12d625a402f850d0ac606445718351026630344cf8b1d23de530a0bad0e7008205d49228186859315640598e3a830f16ec0c341a3824a501a0c3c23d069e01c44d2945d033e12ec6098bf5233202ccb4a86eb08e23764052932482eb16ec0209245247a08f4038834f2d2a1bac75a8071032a2a8c55f8ac1284a2aea02fc04100be061c0ba81a31e55082e06190ba82eb05d40388023182105d66328bd900e230440af8041047a319c2ad86b90346082c07186eb026205d48fa8c43107220d43de889102e61d14057864504a23a841669281281d082e2868bd918ca319c35c80711822010411e82cd0416310c4d794d51852224441f82c8841701c460882cd0a1a2f646328c670d72156c4e6804100a6158c24e8c2904160b2443e90e5225e05cc3a2812b0c8a2d842618fe10b4a364a164d5932ae62d32105c49d0d7202bc8dc95ab00d22d340db83272b2617f443e8883225e1f5c3a2824f0415068e038819d182106861da82fe830f439c1f99103030e0fcc0388bb102be305c2ad8457181604c436081730f7a225ca6a849917f1061e03880b328ba2fe202fc041047a01c402f8bd917622acca0f834d030e4aec8ee418780e22ec4a0f81a080bf0104038805f15d230440d2804100be01c46088ae918ca061c0718131243e0b2463341878082017c0388c1115d227344e7850d0326470a02fc05f0346017c0c380e3283e1baca0f82bb047a0d3480041878e16017e0388ac3032a061c899805e830f01c456191fb00e2061c60a4041808240cc171404185c60f1c020834117362d745cb86f7296e227444f8607107e47d4071850d2c2655cc5bc912102850d0617183c700820d04071837517aa13446324375aaba2f641b1900b00462f5a1a0c2e3078e0104286815f06ea2f644a7894b17aa1cc41b194b7113a46f419b822b09ae0d040ce82c12ae650e485d80c127f5135e5ec836317aa52dc44e91bd225e4394258812117ad0dd626b83750a0e318c1b184f88ac3543c4d081de8a53124406f811a8a0f0dd437b850d033a584cab991e30256341c817887b184e44845a5437586ea135e1a0850d033a55cc712437598ca319c35c8c67137e04ac0ce91e285c70f1c02082e306e913460af84d085c701c460881770e0a548c171437580820f1c0388c0d18221bdc06a83751756548c43f8ba109ae15645f992c12abd0dfe1bf8c0489f340bc6838ba111160b9c432437580e22eac6078375181a30447a586af10ca341c44544db858a032cacf437580e20dd460843c7a48a0f1a26bd4b7113e20fc44e90e502be29f490890fb05be4b5a268cd0722e90f1e02090e7078d06865ee81a117be1c2caca44bb934a2eb21e3c5bb078d115e0cf912a878f115c1e38071134a304a1e3c071078e5a545814471934a301a168c55b02661ae41a8886505a22254095911c88af16ec1f9c071134a30521e3cd070a0d0dfe36091eb24250dd61b28132866336a47f5431b85123862161cf3f051e0a141488e191ede06369ea8ffe82db0d843f7404180820634161816d0636069454d431b8a320d046928d27034a23d455688f70e0a52b49248f4b0d8a13dc90d8add0d8e1efc0988655278e395c7fe8ad10f2a3fc41cf8429158e0fcc7fb416d858601040c6807112d22af44b58d3912d625a428c816d24410b0e020818d06360b2454d8ae915ca1bdc5568da902c21cc48d4889d21ca46f4813833704560d0433082c31f9a09fc16f9584863701040c6807101aa2eac55e8c0d02c20c6ca058c04863701c45d5807118221cc40b08c0d0dee0d848d4889f107e159428684a90aee01c44b589690322529418d8be70982498c1c48bf30ab20cb45fe8d9701a20b14905432d891211c4a65431b8a1a1bdc89095c6831b01c40c6941f23f62a8c4748ac311ce158455d8555026243ec7a587b30d5e451c5d49410831b507c03891fb15462b0c55f86f72352227430391f5247a2aea02dc6f72352452c8fa404180e2010406a83470ab60c6c5cd8a9b03260d9c0d2910b29464f2c294818d219a016c5cb431b808201c487380d485a314345b091690e121a9c18d42bf8bfa33b215dc6c10d7a31a20c5c6c110c90106020818b05762ab45738ae91b5204cc5728f2b0e0a) (q (ReplayFast.packedGroup 6 0x1e5472b82e91f9903ce3e7879d11ed00e66b88f9b1e2a07e40798ff70376376c734811900723fec1f089b9000a1f3a01cce691bb63e6c78a81f9005e03ac01c8a4513fe00145098f550f9e1f8407281b905724e8c30e89e9149e55ec5264039805217340fc802f01d611fc23e83dd1182230c50080bf142a294c7f887a50f4e194c33080e50c1a187493a87cd0fc258c452d89eb14b2395c01c82b914ba1534a4141bb81e63fdc6b88f9b1e2a07e401689ff045203cc7fb8d71005a3e6c01486811ffe2fc40148915142503ce6b88f9b1e2a00bc01480f31bb639a40dd8ffb0c5226e20ddc02901e639a46ed8d711f363c540fc802f0b9a18a40dd8ff1266249d4007849681e735c47cd8f1503f21c6c0798ff11c32015c3468ffb2c3a247411e8c92805313e4360879109f235c439a82e300521014165882c805335c439a82e307ae1e447fb80291bb63ff427c821b102a3fc4416c2c520e920562e188330126216a39acffd0052376c3c88ff70e6a13e23e5cf3f0f6f07cc7e647918bc213e2302c2091f990b8e27c80291bb63ff41eb82e3102a3fc227cc0291bb63ff47cd824f09f23fdc2168a150d3636bc13f82830c0a4e849ea8e108deb0a3c70c46058052376c7fe8f9b049e13e47fb842d142a0a0c34f85d30d3635c408c802b1f3202fc79f87a503da41dc50089c30386187c1dd8ff089f313e43e58d7089f311dc0148ddb1ffa3e6c12786f509f20f5c43f8ff107ee3fec10386050f22386227cc0291bb63ff43db84f88deb376c0158ffd1f36093c78a81f92cf218a63e787a7213e3864302c0fd1d6d00a67fe8605021603c40818ff71c3235c4014942f04d633847b78ffb07c20a6c79f820d20ea3fc42028429148900a66b88f15005208f41238f6f014241ac0678fff009620b47f846058c523e6c302942f0dea3dba168c31b28e60b447cd46059ae23e6c7fe8f15005e07e4126928b0f9e1e74302890907ae23da49cc2851e7d24b6319869c925707e464980570d89247678a85bf1ae2015c7cd81f9005e3fc4b0e900519261e7ca0087fb28f2246e2fb8ffe92330fcc7ff491584ce11c2489d5b31c3124460ff8fcc92133fdc01688f7a00a1b12014cf151ae223dc7f888391ae200bc94587cf0fa21e743fd89090ba2176c7fd900100523f32484cd7125d60f5c036805711ff03c470c48f79e2a35c41ee842910723bb247ac28b1ffe23ce14482851c323cfc1079472800b00ac00247918056427c2c690048bcb3c546b882450d0a3dbc7ff94690d1e38647fd88750b7e1794ab695f885c735c401583d71e2a09441718f9b03f24a2c3e780058f4e1e7405a800500d90b8e78a82511ae200ac1718ff707ee3fec4eb87cf0f4e427c07f8e1885c73c5412885c51ae200ac2168791017e3ffc3d287cd05c640622b8cf6f0ae20a3c1458f3f0f7a3ffa3c7cf9b1bb63fdc479823d1f6232747fd869d0f1e4b1c0498e1891e723242de87ef1ff523962ec826d1a59238e4dc88df8f9e1e9c84f8570919300dc215933b017d23161eb887f1ffa17640d68037073a3fdc202842b017e1e9483b83a50b8e400444b8f6f0c6e0984335860b0c3e24b4aa0942c912f0a1479f82890bde0844449d0911c3121fe01b824f085e274c83c80be90fb376c7cd80371e2a39a40fc81bb19261f3c0028c6c90cb0e74347840490b7134470c483983fa3f32419c42b28d9205678a8d71006e10bc4e982511dda204443a81e70f523cfc84f90b71c311f5e01b863f0fae1e9483b87ef1ff616f43fac3db07491fbe34096370b151f9678a81bb0fb307dc7e647d78c7e02fa3e5c10f1d6d1ef61078b3a8f6f3fdc015824f0b8610bc05f87a50f5241dc435878d282e3fec3438ffe892f395c24b8f148f5f081c1458f6f0c6e0f7c2de947910b6217c3e5879d137257e478a8e1904c242ba24bd47100720b6c24b961e8f1f0f6c3c74791817e41ec63b478f88561e1e2de946c8e7f16e421796988e6b10b439a82c505962dd4592825104923c547b784531e7e1cf60f88fcc8e6b10b401583e107ba3fec7f88689210a3ffc78a862704a21714a1144d7812a024c26b8f6e8e6717847fb471b8bae4baa016c3e107ba3fec0168ff08deb0a24362ce1901de3ada360c10d1d6d190614b8ffe8c7f10b42158ffd27863fc2314c1011d6d18160848eb68bc3044c75b458b85a23dba2bdc0af1ffa0a0c21784f88ae303e470c45078536386227cd0851fe1135ea348e1889a303ec75b44bb97e630141cf8be681d71ebc075449985223cfa249cf3f05523ffa1a7c353069d120eb0e8ffa88af3fc45a88dda87eb18fcaf942538ce23ffa075cec308ae1eb452b8253147a058c1aa8eb7119623340758a4b00fe298491f955b092214fc39e872b0e7e29cca9094530b6a57cc1e880fb01de0fd450d40eb8e1a349428b8e2f16ee0f041e68a6101b6103c1188e1927d21f0c0758829014e119c238c28b1edd115e76189f0889308b406a43f385463dba1e3c0fb1c310e161518e1886ff29741cf8a5086eb31ec79f434f86c2290a1a0ca3f0d6e26ca198c2151e7d0b8e7e68f152d1e07f463d8d7085a30a2c7ff425386de0cc211cd0710892113c02583bd0b3608e20bac6f70e5a3f1a0b9c5552b2e20e441a87bd112205cc29287f88267001c758405f83da3b52020c04100be05d40998253033a) (ReplayFast.packedGroup 6 0x17860e98e19041e37b2145c28d016a17640dc80431f360a2c7b78261053902d61468005087e39a46ed843b1fe200dc0dc80b51f35170610b9644805b0a3c01643ff81da3862146c28d07fe1a7a146cf9b051a06e42e082079ffe1ef410345c19ffa00140dc83ff020a376c7cd824f1ff6107c56688690f4e001420f80f91c32024c05d459184be17da1ffc28d035a06e400285d3193a08741ff827f0b2217a4343863d089a0e5ca2696390b6a1b242858da08b231a6c24e800487ff3e6c14681b9193a097c7b7821d192224e21f8c035240226e2146c2c3051a1a7a161cf9b074a0b0a146cffd1f363c541268005083e0a346ed8283006a0fc479f83a51ff607ec4dc939f0f9e189c31687a71ffe3dbc05e809120d50fc601a8f9b049a06e40f188df1da50e966cd81b8851b04140dc42079e7e06ee07c86f483733e6c002841f1ae206e40dd828d047a0ffc7fb83a51bb6336c31b83f11ff6081c1f080b7215e386205bc02b012657e42c680b687e335c40028f9b037206ec146823d07fe3fdc1d28cdb07e23cfc2b8c2911ffe4b1c37a43a5883e11146558ff103c20f741d293671ff50e9601881e104223cfc02c806d0f2e1e643e98809074a16440ec43ff847a001420f843b087e3fc46ed8cdb00620ffc7ff92c71c32024c05b87a520ee1e343408ffa87ff001421f8ddb08763fc43d78ffb09320fc62f782112bce4222146c1bb037235c47cd8005083e0a347fb83f11bb600ac05f87a50f360ffc7fd820707c200021ffc1bb03723e6c6b8828d07e21a047cd8fff08e20984ad9811887e335c41468ff7000a111413b8cab1fe20f741f8840514250fc61088f3f05220fc47ff428d800a107c21d843f1fe2376c01880bf0f4a41dc3c6868d1ff506ee0dc8d711f36001420f8ffd0376376c015824f017e1e943d4885d0f3621ac1ff8f6f051a3fdc2c9869b0ae23fec2dc8207193d15c66ed824f0056001420f80bf0f5221ac3d2879b07fe3dbc2b88f3f00b207b403545718c7a17a410895e704750ffe127862d112e4f047fd428d883e093c1468fff0d0e3fec10383fe89030a3c9ea8e1887ff4f546378e18851b31dc1488acd0b86170479f8ffb1fe240042f7821100a20fdcb1794d30dba24920ddcffd03723e6c0dd823d08c217dc6b885711fee001420f8fff07fe41d40f0828d1ff616e41f0947910be20bc24085c9a8fa38622b8c005087a246c1ffcff10b8635c4002841f07fe3fec1038497ac3a1e344ae947887ff3294146c211093106ee0dd828d0d361a7c0dc83ff1f3506ee7fe81b91ae23e6c002841f087a3fc42e1828d03763fec103961d26f21e320ddcf9b1ffa06ec7ff83ff994a084479f83f18bee0b8e1428f6e851b032c00241bb887a3fc42e1841f18ee219c83b82910f1a3cfc7fd85ef0422329412f8f6f0512224a0dccd711f36001420f8f15005e06e40dd8ddb1cd202fc3d287cd13723fec2e4828b1ede0a5c82f8e1883773e6c78a81f9005e107c21f84451fee3fc42e583dd1dda0e9411e940110221e7c80289128373001420f8f9b1ffa3c542e2824d1ae200bc0fc8ed30fa221ac32586250c5a4ee47b7402992723dba002c0290d820012075cffb0b7e2444a314029800a00a407585d9008606e40dd808d03a506ee075800500523e6c13088f51edd06e60dc8ddb051a3fdc0dd8ffb01d60014842863f1fe20f6c522428d800a03ac02180290bb23e6c171868303a60a347ff42e3800a03ac0148f9b04c215c214ec1d3051b083c24c41bb81d63e6c0028029193a50c411e82771fe2376c0dd8ff70f1e0f5c3eb40eb9f3600140148d251a4e3c540758ff70372376c734828d1fe20e5ca1885d723764f0c7fd850907ae0fc42df89b903f64f6c3e88fff0ff618cc80786011e7e178c0d795510b690a3678a8035085602fc3d287cd0fc906e67cd800501da386401490c11e9103ae78a8f9b000a04146ed8e69006a03ac1ff88e31ff503ae78a8005005204146ed80351cd23e6c9e18ff1016b1f943e787a7213e00b670c80f51d6d00160148d71000a00b413686851ffe03ac6ed80b51fee3b9c24b88651fe24bec83a8509043608342048f3f07960a740dc86371edd03ae342942f19563dbc078820d1e7a3862016c005005200b43478ffa805b35c405a8ff7005a376c002802909ae3c541f085e5007100b605a8005005209cc0788e19005a03ac202804b019e1a14050891881d71a3c014402d8052001405a8ff71ae200b434782cb10ea27fa05ac5e1000900e60178c7313ad00166b8802901d63e6c00280391bb60b8c7fb8497051a3fec2028207072e4bec284913108120f2c05a81b901e618dc66d40b5892e0f5c0158029016a1e94314c79b00010a3601c82e300523e6c08c8629051a56cc66d428d85c63fdc7cd86291ae2001401c8ddb092e23141468ff08c5300147cd802904c23dbc14585c98d023ffa27cc2031f99125e8428ff108560f7452242e3894635c47cd80391bb600a400290851fe206ec7fd86830f5e3ffa05ac23d04c202d404a8f6e83771a3401441b98bb206b439c866a81e7285423d8a1680733e6c002942f1ede00a413b804925660c6a002cf9b1ae23c540fc803907ae03cc6ed8e6910fa00147f887cf28c606eca3840f39ae200e47cd802917e20f5c78a81f9005e24ac7f880f328d606e40ddc5c92002)))) (q (q (ReplayFast.packedGroup 6 0x376c0ecc2512b6d06362a280a9206900c61478291031a3862016c2551e7e3e6c7fe802d0e2200c47fd869f0bce16e40f7828f0bfe386442c87d301f23e6c0f785e703b235c2018cf9b1ffa0014038837503d6050c0188d7103ce0cc4240827e86633e6c0ddc0ed0de900c630d81eb06ea0a447ff86871fee0ae43ef87dd0f9a1e2c83b88412516270c78a8ff1210a107c2c981d8805b00b434f803103763e6a018cf9b005a3fec0f78ffd0b721a7c6b883312ade12748428ff12c3a00c2035c79b00d50cc66b88ffd0b723e6c00280711e2a093405dc02f211d00b67cd8ffd000a01c419880bb005a35c20f3cf9b03761a6a05dc375028601641488fff05721f7c3e6928b1e2a02ec0f38ddb04be0b8a1bac23d049e09346ed8ca51e290cc67cd81eb83d63f32161c04329a500c601893c4853b1b3c48b428b8a622a7a139c0592bed0956139800500e202dc6ed8ffd04aa3c5416282cd01aa41d40598ea1162d0956128825484e73cfc39e86c11ae109ae2978872840f14c45b540eba28614fc7e440b7816e03ac79f8fff01e2081a05bc0f1016e3cfa12ac2c5028508d621a90ac8427084c7f783e11ad1084e1ed83dd1ad9024e049873e83d3054427b41b98d92433a05fc23d046902ee2f485d30c45000e05d8003017d03fe1218fe4816b065457e4055a5f60fdc942403d87ae0eea002c0b5007a1a1401e80b504e63fec0028055037102f6325907b042502de2c48e1880ab001413986051ff5001605e8005016a00f47fe82731ff6015405b8d7118f63cfc088844d0bbe36e47b7829b070902de00280b5007a3ff41398ffb00aa376c2dc802b016e3cfc07f8eef1fed03fe05b8f3f016a00f405e80ff1c320a6c7b782551df103fe07f80b4816f001405a803d1ffa09cc7fd80551bb602f420f820d28e6386405b83e10e6502f61398ffb007a02d478a80bd10ea07a41ba40bd800a02d401e8ffd04e63fec02a8ddb006a094420f96790f9e1e9c14e80bd1ede024481a405580aa18140dccd7118f61f2a02ac0eb1ede01546b88c7b1e7e0a6c1ff405585163c54135841f00aa06e2146c5e71476367c42c405580d217cc10681df20ea01547f8961d0f1a00c46ca428b81d63dbc3168247051635c463d81b983723cfa145c5b9083e51944eb4273807a1a2405a425984aa18f47354213812a092405e41e787ae1e6cafb41b981d63dbc268850681d718f4426403d816a3ffc0dc803d1e7e0aa470c94692d5500f60f38ffb016a06e401e88e504da001420f820d195641d46ed8ff12c3a135c3c3403d837202d40028f1501d6079c7fd82131e7e096470c94691ede09146ed843f088a00f47fb8ff1101e0f6c42f900e84b3084c249403d8b7e107c21f84451fee3fc401e87f484273ffc78a80eb016a084c7b782451bb60a8c47f42138372215405a41e7837202d40f396ab016a06e40f38f3f1ffe51a410341e79ffe42dc70c885507e503ae78a81b9000a107c0f38ffb0b7e09647b780eb1e7e07a41098ddb04b70a749d794628427107c21f8445074a3fda075c1b904b635c407580b5042624440a1425b800a107c4eb87cf0f4e203c14e878d04b5096678a81e701d609640dc425b9fe211146ed42599e2a3fec2df8005083e43048448ddb012200d405e87a50f9a244480c41e783ce3dbcb5580b504b23ffa0f3c0b503723ffca348e1903ce3e2471f41e783723c5407580b528d238647ff8d7104b6079c42a8f3e84b7050c154833081d706e47ff80b5000a107c11e827304b6376c7b7829d0f4a1f3415196ab1c3242dc07541b99ffe02d47fe81b905160b0c7b7824905190b0e11e82c31a5a114c2cd8f3f215e081a161cffd1e2a0944146c1031bb50a2e0dc823d1ffe3ff405a8005083e35c4161828b1ede09246ed8ce11ff616e41f8860505190fc683a820d2d510a2e05a845305150b0e7fe81b91e2a091c7b78251047a1ca2146cd71092e3fc20dccfff1ffa02d40dc8ffb051a0b0c6b883f11e7e5aac10c82550f6e050a1f8c4531ede0a8c1c2c0f71c310b0e1468fff000a107c56688690f4e219c83b80b50f1a3fc41618f3f05525aac70c825528f90b0e05a8005083e083422990751ede09ac6ed8095005602f2146cfff000a107c56688690f4e02d478a828d1ede0a8c70c829d01e2376a14ec03521450a36002841f159a219c3e68f1513ae35c4313828d1e7e07a4b3c82a907fe376a146cf1513ae35c405a8005083e084c2d7884d1bb624449cf41b99ffe02d40dc85d304360a346b88db91ede3244b54428d816a3ffc146821b08a6095479f873d028506e605a8fff1ffa06e46b88f891e7e03dc10341b99e2a3ffc0dc8ddb05860a7479f42c3816a0aa442d429d9e2a00bc05a90b71c32427c3d287cd107259e20dccfff016a06e4146cf6f2d56096685b8384837302d412c81b905173cfc15485c8837302d412c82151072050a05acf9b016a0a2c14681b9053a17640218261258e178214ec8f31edd02d61468c371e2a3e6c1618ffb03f602d47fb828d000a107c1f8428b851a06e47cd8fff051608f461b80430bb20a72145c0b505161a7414681b90fde3e6a145c0b51fee0a347cd8005083e3c541458ffb03f60fc61f88ddb088a0e968a48ff085173e6c1458e19074a37b2145cf9b1ffe12642e081b8840f0aa470c40b5816a06e47cd828b040d) (q (ReplayFast.packedGroup 6 0x296a09ac3290b1100ce03885030116490c0a0830114da15248a9938906520abcaa18a0a8013165416d857101d2290461a83a106be05842a7897512f2140c8d8892110862114423812b20ce1fc48728817268205ec117817101a6035c27081470066490c3c4883d00122fac3d287970f56577c09a8c6b073e11fc35886bb07ca0f8c42b85fb18dd03a661a83410a9a5664422912f22aa1abcacd872f109e2014423881710861fc483380710a061e841a983290e264e2407489ef02c6561a074c141126a0ab407492cf13fd0d0638885950aea30d42e089e70e5e058c1af90f52b320d0442184a90a1a05043f88335059e1c348778f4c8b8316542b880d50a9a566442188450fe243943978161222e4dfc7d684d1015e0d4432295a521ad03a638685750952143467981591e9a0f0403482f901d1164ea398e868b17303c0388a728b1317f44004587893a3c022bfc51f0a3a38b22bdc4a70aa6206a2b8c23d0b2a0d2a283c12b02824a8c88080e289f304ac0a08dd301c5139e1af966889af566488b8fb289a33bdcacc449985260a7c7ab44978ac61b92249c36906321b6a240c23d069511e6681928e88e31af44d940f99b9603e47d5445982c601fa21fce7b050a3a621ffc72f2d990fce18e82170ba90fc614b837a82eb35d46a8842f1af503e62178f9e816b59fc05a80f902e90f3e71396e51d9503360a580cc878f3d2c38295a087771c1418e43af94ee01c460943a594ca01c460043a1958201c44fa438586960b146ae9083161d0dd639883368663257c03888c2865b2aec03889ee86372ad403889e885c7058c73c42d1932611320b6c73102d90b1e3988cc885730ebc1964175832a05d214cd1bd15e90a361d090d484ab13fc35b85530ddd05d6289815a8177154c3fc406d94f219c4531405980e229445268a4f1282292202bc4ff02e900161668d711f3613e4002402987ae188a002c0bb00b2001470c839128e6591407e869c800b02ec7cd8d710c82015c002807100521a0c3408ff71ff60f84036879d0fc20ae4144823d1df23dba05dc2551ffe0a3405d4255817607847cd8d71000a01c401486830d023fdc7fd83e104520e4412a80ef19b60ae431487de81773e6c6b88e190c8238647cd80bb1ff60784002807100521a0c7fb83e105323dbc8608ddb2bf21e743f093ed05710a6670c82891f3502ee014868101750a367cd802920be11c205dc0bb1ffd01b601495f700da376c0178cab1e2901661468299005251a402c8f6e85330a3479f8f9b00520a1482f8f6e851b3cfc72a8e19005251ec2c442139fc63fd41508f6683d7084c0f5425584c256ca111c63704c21764735406b80d611fc23d8be283f313a427a944a83cf079c46541ef981a01c4538418d8aea1ddc0c641eb9fe635ac1ef8fec83cf01c44b441d987320e6c2c341bb88da1de41e7934280d72f9c23c8bfc807715fc93d4029805200147fe807100d600ec2298f9b037607841078d7103b216446ed824f05721f7c3ee879b0f464f5470c8ef900563e6c7fe824f2bf2577c1eb81e683b300ec01481bb042201ac2298696837700a403593e7005200ec0358fff0376386484885a32be506ee22980bb852e3e6a01dc06b017600ec31e93b8807706ec01d80bb1f363ffc0ec9383052e3864077950c83b302ec0358f9b1ffe0a5c2e441bb9e2a3ff405d8f9b049a01ac002807101aa0a0c0509035017600140388f151ffa3e6c12680d505063ffc14b86c480773c547fe80bb1f360934035802927ce3ffc01d81bb02860a0c14b8e1901de0e420ddcf150fb23e6a01dcf151ffa3e6c12693e7000a01c406a82831ffa3e6c12685c5000a01c40dd86970d3600ec76e8ff083773e6c0fc81fb03d502ee165802900d64f9c16680ba821709446ed40bb80523c5405d8ffd000a01c40dd869502160b1406a410b84a2042c6ed41bb9ffe001403890b7191a1a4c70c80651fee11cc22c8b1881773c540ec802880d73dbc00280711ffa00a40dd81ef03c202ec106820f1f3611846b8839100d638640778ddb012a00ac15c87dd0f4602e421680fd1fed02ee0148ffd1ede06ec0f78f15048e0b1c7cd85c501761a7c114810f072102ee0f0800500e2085c05d8d7083df07bc7b7802905a23e6a0f7c2cd037507667e681fd03fe07aa0ddc00500e200a40ec81bb041a118406a806b0d8a09fa0eccf6f005207647cd81ef28e60c6a0f7c1d90b163e6a0f5cffb192235c20ecc1bb0052076463d8fcd1ae2001403886890d163fec7fb820907c22c54162920c83b33dbc7ff8eb705460f1a0ddc00500e23dbc7fe8f15048e0354162827a8317097c65340319ed6139a016c361182100a679f802d1f3600c401440b7847a08da014c02d00523e6a02ccf3f055e0a640c5402d80b20b1c0164059800a01c479f8ffd016e3e6c02c8ddb049e0354018827e80b302dc7cd8f3f0376016405b8f9b1e7e00b411181eb04be15c205bcffd000a01c401680b71bb607bc10c81d883df3cfc02c8ffb1ffa00b46b881e1051a1cca0ecc1d91e29079e20f857a80d73d247cd4059800a01c47fe802d03c2079c7cd81ef1bb6093c02c87df05710166002807103ce3e6c79f8ffd03de376c127802d03c20354141821d1ae200ac02c806a83df079c7cd8f3f051e1b120f5c2e31f35079e00280711ffa00b410d8f15016e) (ReplayFast.packedGroup 6 0x5a4632813515d229d419e8b9b090e08fc62d87f10d6e222c920416981323b0c004800700ae304209ac09900123b0c00385fb1821026609a872d000e3b0c04c8169040629c44f88a3d0dee0d74b538905040f29a419485e484073b0c0038099026a01c40b48abd1d86178a0b4c1691d86001c09a8a71013228f41ab96a722ca29a20c0c6630196127410341698132001c09a8ec300e20d848b283f281330cf409a80071d8606742fd80991536286c5cb836320160bd204cc007026a17ec19e80091d8636a424380e3013229c44f886f702c61fca04cc1610ab61cb42b68ec3094e402c4e289c10faa2b94a2f83752d760f443fb91bd0fe2138c37e87c5113a222c0c0876d28b6490404c866f02d106f629c9452826b002402b8ec3000e04d41e341a9919a01c44b541358a3211440f38cfe81d313ec178409ba2f21c8430986be80af15c4795404f93ee01c456140078a9a0024003804f00ae01c404d89f714f203a45da850d02820ca49548a0c81d301c44fb813514dd026e8b28057009e001c397800900e229e49a88a6e80af002402b804f000e0b6c4c0897d182a140c52180e915860d7c04d40e980ae0024003804f22ca305488b8c0a809f001c004804f01d201c44fb8135286629ba09ac3550e3a058c39781bc81d350cc003800900ae290c5e58c0a809f001c00483ad0a32001c02b800912fe260c67f40078a9a013c0388357267e03a400392b913e5001ea19870501d21534027933f06ae01c402b80070e5e229c454832d09f651848ec860121620f8c80f91a326a6453435a85f90c3a210c42384df0dfa27a44f09147102e080c3b683e707d2189c214828c81d315040278057001206447e290ff08a20d5c038872f0a9a0d2c09a8059058a140407486f72d4e4dd423f806081d306444678a592c4e05b4531404f80ae153402780e902934cfc4f340e980ae013c004814900ae013c45d88b92d7d013e02b8265009e03a441b8abe81d3013c132805728660e14196404f80ae001c06a8fc50322058439782db21fe0c3c1f2804f2afa455c3da8ebf10860e4c2e384b30fe2451c0744149947e0d3c95c40e986c246a411792c503521bec37e887081070b14063808280af0674003833d0012139c02b80e91e562e7a074d11705e9015e19e872f0a9a3cac0a484f91fc248cc0a180e90bfa015c17ad0ff01c503a65098265152d001e11e834b033a0b341c784e721fe038c7958007047a1cbc00485071fc2523c0a9807507520c7417c82f50602329c07483bf079d141e27c8a790a0e2bb2180c23d0b5e214404ed4bb1c865032003c0070a9a067416686a106a23cac04e933f1f024ae41588a8c813b067479582cd1c6a08f43979315253602240ed84f9060204dc0d782290c4a009c56286870d1a1d4411e8ca7013a08b47bb8f57052e3802312c8fb04ca234217ac30105ea523c18e45af9b6a371c6c343a9859a366c2d781df0c4a16642f9849d075118966cd81df0be61a72003c54d032643fc071901f108a44bc00393528c0b08f473e88511611180644591d7112917fe6df82511dc5020e2518082800f08f400345fb833a139a2f3c07114e917961568a068bc70d8c03883f3181a12c452f45e1957a01c44f843f3947a30148058c0c860b3d2c9248705060a0be41f992fe8a3b0dec26cc7fd09b2419c8a3851f0a3a34122eac3a1249a29022e4cc170b8301c453d42e393ea1bdc1714589a67e27d22bdc6f706c239e428f8f86800f3b6c003457187063d2c17c9674870b13ec1c244e786ce38d47464487833a43fa1c2c3851e950eb603888d911ba5afa1cac12b0f6905a61ca883a82932a749268a1c801300240b4814900e23b0c46588cd214d00260b4814900e2002419bcec314e105a679d814906e200241d780710ae22874397835302d227cc38e8163056a28241568a6b037b0eb480f41698a9a01c40c88fc522ca29345358501037a210c42288471046207c40b830f058a05a452c8a63073e3a2a0dec5010afa11fc1878a58829316540048ec3029230344b4896b214d052679d8009186a2afc1af8a3f12923cec0048c35157e0d7c51f8971182625b416d924317d2140404dc1610e5e15a4490955922ae210c4228fad20ce1fc42bd812f025a4cbc19b9667013606f40a4920e87cb13ec64043e38a321c941c2c6af22ad0dde0d88853111d0d06ad782b6857f12a42858e9e847f058c273417b8dba142c8d940e987060e0411f4033890e28e2004c70d02f61c440198071001215d47618a73140e0ca415a835306ee1ffc897959b01d229a20bdc571006601c40048ec31436002401980711d8629cc03881c1186a0af404489f1055a08a45958a68828f4f5413e403380121654761857101aa00cc6074135893a0e12074c0e921fd00ce7618a3d02c21cbc2ad87110aea30d455e835f00c61c340198b1d01d2301435b84ff243e02ec370812b11160b3c921906721d60afc5f340e9895214340a08e9f1e9a490c0ac82f905ea043449a8e5b2c5e1b0a019cec3157a0d7c51e81610e5e156c0e082bd01120ab469d8229180a1f042fc86b709fe05ec2718cec8013002407480710ae20d1c1a985030b2a30d41d081630066293c5ce8a65026a282c0e082bd011208a415685f914da200480f8843108a211c8338607102e19ec248934102f603442708fd9275a))) (q (ReplayFast.packedGroup 6 0x15e0c8830f1db61ec41a2807101aa107c15b849d001202640b0834100ae3a5c05795ab071d015e04c87110f6201c402b8bb0871f197c928941d28350d06388949b1d0500260c88008827b153c03883411a52302a04ccfc5032243e43d88071013245940a780b1002225bc85d40998f6201c41f2801117d2301c09e8bad02624a4437c83af17ea48e41878099182904f63d8807100222fa44b9896f032243e461a83c5182a0e3c095813d0df2009c5fa90ab030202621c7c19121f20f142288153071e473227cd51b12dd080e9b9820289e7494c74e44e7a22e2f7a271c2bf063d13461e484d1257d136633082c5093a032c135860889ab186cab7414f81ca43e40a744d18a2a48aa262c2c5000e198c0658d5d093a1a7c6d7827f098a58e467c40eb8cc2032c075428d8a1612a40c083e90db2158c146905328ed131600395c2872b14041ca42d585aa2e4a0e6c0070b36073425dc65d277512de7268fcc89671abc25944b58d5e04ac259c2cf0619125e357812b06210ffe2ad83fe88f3153426840cd8a1a033219eccfd06790be617c91428473093c11c4431800e40b21f9c1d927d50fa6162858687c7001c02043d18b7251e202ac05521090f3e28b84b6878f001c301432d81c60cb21d6d2351ca106e637f81b8861b001c1864311800e0c42185c00706150c260038308869b001c1a64345800e0d121a4c00706910ea6222871a808f001c0234393800e59ea1c7c00720b50e260039092870b001c693434b847a533a09dc00702750d0e16d86ca867f0b6c6fc433d876a0e22182c54b1bfd0be667e8b9085eb12bc81442f183ea4f12093c2f9024d0b8e1628f60851b13cc8b042399b122a4a119c3690fc505be0c896268293152c32d40e9858a40e2019c42f0c99002675b8007800e0cfc1a1803301d200240a48ec3147a27c41aa8163143604d4159822d0cda19ecb258a608293002491c8006801303a47618033000e052452b923514d21544253800913e2058c53a87310ada0d0c50d833f147a079c0d4822d02de1fdc8de8527113a103ca3a8a6114e2124436b809a8013001c0748ec3006629d40a48a570686286c19f81e7035206447e296bf149629c437b816d1cf2002453041499d86001c019833f03ce190c003833f1d8600cc0748a3d0686286c1598a7514aa3af453840e9800e0cfc1a1807101aa00cc761814917e6334c3dc88210f661fc483380b3246a30142aa8161045a05bc608955b17fa03a47e28ec5157903a65fe8bf3097603a20b7c36106e9052600385670cbe24341a18233000e197c19f807100663b0c91a8c050aaa129c1a180d503ce08b48118191157a15bc1af81490c8630420a4c1610e620dd43fb87bb12aa149a074c06b086100ce0a4800719ae48d439b803300e20d0c19f92390e1a54bc93e866d291a190cb0c80e90a0646c4421882302de28544f19577142d05be003923502920cfc386948d0c8658641a1803319ae48e407485031bd246c2074c071143a29ac07489f282930c140198071000e0d0c91a814906a605bc94980710e624b14955889d0a3e15248de8e23143105be038816e8293001c91a8305006601c40a4837b100644f480f8a6f22fa29aa0b7c2b3143905261a9803280770d7428e4033800e0cfc0199235029200ec4f381632ab628e439b870d05ee28dc0aec47b1d0100ee003833f00660524aad8a39117222ec1a180d51f8a06443218edb146a408c51b89630cda00ea0a4c007006648d44d98549067e290c0a48007067e00cc52188b911760d0c06a96bf0af628fa019c033000e0cfc1a180d502de48d411c924d02ba556c66b828d19a64394422901f15310a365fa8bef1f6e21820aecc0b02ba2fe211ccab702ba0cb20b7c1610a9e001c20f865f093a48d415b84fb203e2114872860702e202bc750826b073a231c25a415da202334a019c007067e48d47e283e5032205842a7834301aa46c442290e519a605c40b780af0256438498a815d186a001c19f895f00662fe20aec5670cbe1274750823920ea3eea09ac73708f100ce7e283c5000e48d419f8135117226cc51f8a35245e152469484e908fe11f40198a36826b3f14003833f0686026606a80578a9e15a4116873106c20584b5d837509aa1bdc3fb91bd17d244f4293889d289210343b687e717fd00260ae938a800f3b0c02b80070b16001c761800900ae319c398833d068e29ccb6891bd113a1fdc3e2822d06c20b3404c8ae726824cbc27182e3052e1dc204cc007067a02641a340578012001c09a85c1001204d40038c17001204d4003805718d20b341468aef14f60cf41a389df13b608b471a819d05c60ac45a98fe125360224095813703b6333c013847715890b8e0ce8e7d0c0a51f4653935d19510a3609a8007001217ec2e4416986ba136209ac13518ea01c41b88007069605a41d089f9267e109423b85490a960abc5368a5b095250cc286814121de125c26286631cbe1a7a0b4c13500e2001c1b8834b11aa234c00481910a823f148b282c5061e589c1d7805914b623b41d24135826a001c2ea8007067a0d1c81982e3028248cc0b4854f051a140ca8e42e392a2038c2a4828d82d246c4421822f8fe2080e39896d082d30b8c53b41358a82001c2fd8a4123ca0eba04cc23d0f620d2a003c0991d86002400385e7001202640038ec31822) (q (ReplayFast.packedGroup 6 0x159415885350ec10ac633085a3277612a428685f50bd648d42b285970af5061e2b28186851b0c8c1928a08845b008c11641cba3c6143409c81cb0ac108b61168057069a06745ca422d8eea165417e809914f60e3c53b86f70e620a3416480e30a9213ec2538a0b00ae0d1c2b489f502c60d8ca5b93d9033a584c44e8477149e46f440d85fd08fa103411682b12b6a299419d86af059a4f3ca2982cf03be0c2c8968ca9193a3d421c7c2c9071d0a3616480e301320bf45058057069a0ee4146838f14f50ee65188a770dd60c9c57d438f81c6152417e8099034a1622164c2fd0132121c02b83471462282c0db834d05910d9e1b289e286c30bac76541878a1a061a1a0c19706ce1dcc1e38aaa85fb1d0402b834d0f590b0639688be8577029c84c4255a5021274750869f0c2e4cf2119c2491ead078e17e8340830f04fcaa74057a7be078c02b8ec3004634d41f5405783c6015c761819d011234d466887ed04660ee402b8fe1025609540c342339a6a078c761804114e9061e0c3957283c7067402b8089169e008c0f18bc319a21fb4b0982c12c2e3f840958d3501320aec5128a31116e289c11986f906a20d8c0718ae313c908ce5178a251466289c28186f70e5a52aa0f1c0230132015c0ce808919a21fb4b0982c12c2e2d3c69a82bb03c629dc5278a5b11aa140c37b854b298e11fc07193d9263627d20f1c02300ae06740448cd10fda2d3cb0980991a6a0aec7f0812b0e5a55cc28693bd01c5015e81981e30466010402b41e380ae008c04c40579d86015c0118a73140e28b453883271a6a29d4ae08a710a0a584c5254147850a3ce202bc02305820674b098d3503c614348f194390396056c09c856106a2051c15d873100ae233c4688a59071e32242948a6283c734d43d89613033a008c16080e3028e078c1b094be80af4b0c451913d07ca28c45128057144d0f9639883e50a82282a1f2c503064e139c93085fd149d0aee53d8a3314f2294452e854d23d2410402b41e38962078c15d856d144a28bc95e8a2685770aec2f183e5149a11fc52c45e389f6139c35e8a4f18d6296a15dca5114ba0aec63545d5895e0b4c7a645c78e062d6a2e0c5652a4d162e29d85350bd61efa125c6610eba469434d81d91b5e1a7c125861d0c7a3d7a2c3ca3300122f622bdc50d211a4fcca6992168af34f3411d4315862a3a7a24bcdbb092e1be22b8cf391ac207f476a456f8852539a1f5c3eb14e515b6518805b17ad154635786e08a831d0c94c4527a0ce0d945c195d28a3f07946af451d9e3a3f740fe8d788a0f0f8c75b44e7864e449a271c4e902b5136e7b88fa3050a3d0a269c54b1f0d12ee2cd81c509750ffe282926087d7026402043e9801201021f2c79314ed078e4fd8a0714122804a6389fe80bf078c1f2962100bd078e1f28d5f03c635821f2cd652c423bd21ead02110c10ee60208a70876b2d240048a08872b1c14271420b8622082c186438f81da04140ec923a86830bec5dc84c684170bec939409980b614341c7833900120d04558831715d6082c56a854f0ee62bbc37b96132ae62b2c547847f064e02621c7c33904160d043b9854f072a221c6248503062e016c1f2961321ca0e3c4229170872b0ce418b805b09524934634850d07690ce61ea872f072a082c00485690672140c9da84792b321ed45538843108a211c09590e5102e4dfc2178427085a0ffc26996131fc22a945b98a7e86730f541ca83170416016c2868009155e2b4c39781612b7a2a74b0982cd1592140402b847f0f6a455c4218845077204ac35782e70fe243943228fe1098e0ce49bf908d1e4d0f56105805b07aa140c88287b50d5e04ac49a8311246642121eac72f02c20e5418b820b00122b4cade93df15390e561ea831700b612c47e0826500b61dccb09819d185a0e548f143c582560d7c490431780b6142c4a141478196198c24e8d5d07d2136cad5908d028d0a361b4948a836b127400380cb036a53dc95a86631aba240414681c10d3e36bc1d5962e8417082c18b83c487cb067466143178a06016c2868317249a12a41ea819d2ae60ed45a983eb17bd0f560ce90ff00b50f1602d820b0a0600241e28341156223f40298acb0a1a1654ab98aef151e17f41938af0878b016c286820b0a060c5a105c20b00b6143425483b58aea4bb438695731d3d082e02d90330a1a082c63489d500a630b42808317a2ae0c5c3da420b80b640cc41283b50ac600249268aeb11f2014c24e82cd033a2b2428091e3041642ec09c811b121a037c3228adb08fa0ee21c7cc2b110e30ba1b9d0b51e95016e011805b068240cc0718773249a0dcc2738bdc80b7008c1a0903301c61dcc27d8009071e002427d83c51562016c57743c5a522399c559438f955e4a445754157826e055a1a0c0070f5904f609886f8813317f477d405788fe4fba00cc1410dba3c247689085062100267e2819100ae053c004850d095202643d885770a9e01c409e80190b5224fc4ac896107aa512427b88470de620fc8909307121504f60c88057029e02c498d800880af064487f80099f8a015c0048c1b001202643d8813d0322053c04c87b10a9e01c41a08be117de47e45fc43418a06153c2bc807100d615f4422860723ea2e8c5d3816d1761015e0c8800901321c443d88071061e03541a28edb00ae56c4a4d86eb1ed9) (ReplayFast.packedGroup 6 0x31ac4ad887906c5004e038836911aa01cc00d80e30026445c030401380e601c40b9801301c600842818ee708ee15f4422912f2a8905ce058867b06d20d1c336807300e2038c01085b10b3e1b9c1cb801311ba40342f6835b0add01ce071834713760d1c05885f1195a0394674866d11f624cc4ec4025868e2344038897280430da42a4854d1379006e20f81730026038c02d8369068e01c415b897b0d6e25ca009c369068e004c01280210036235446886b700e505ce1a3805b06d216c42cf86e706924002071c1a900b7016c11688cc80b7015c002836900b6272c1a389c7130e038c2d8859f0dce004c0128383000e05144a781d723ea04c441a8e3302e62244128874487070da402d8347138e261c2d8859f0dce40021b4c34706d20e0c0388387138e016c4b94387870601c41b4845119d2008c0d488e9130621840af884320ce574c0688cac87070da42288ce900260094010801b11ba01cc45588cd045a0d1c46888bb00c624cc3368ee701fa11d21bcc8e900e222aa1b4c40b01610d9e1a8928c83b3042407781d886c7260c45d897b001209944744347816215cc66f4341a34a0012191c3871f750c5e02b834c85031cac44c427f96ce09fc00242679ce639c416e8e60834b099c94341938502506c00240d58a9a5aca04dc16906ba0de204cc6f7239100167618363013601c406a8323013224bc0c983e3008200141a381a51536156c1b38b9a800b491c18b944d0009069604d832300e2069406a4317872e39dc40540998646026c03880d501320c5c0c9c09b00e203541918ec31262064c003800506d20ecc249838b18f652e20c9c38d0135026604d807101aa026402d80411d86026c03880d50132016c5cd83830aaa0d040c98a9b06cf0c8c28c809b0e0a44341a38d07205e222c0958d1f096645521a0c09b00e2035404c805b0a0d026676183230a16515404c834117360d9c36e84c722b204ac1a38ec301360e3c8178a9a871f14c404d8071221603521a0c32328aa0d0404d40998646026ca2a807101aa026404d807101aa065c1919455068e142c7618b9b15360d9c36e8fe9098d0c8e04d832306c6010404d8323071b01c43b980d486cf010404d4363813601c411680d4868301c404c80d486473b0c19142c79a0e40bc68f888b058d0c8e04d807101aa067404d807101aa08b45cb90ff07060c8c1a883691736402c01183468647026c0038071071a035217cd2192cce0b1e25a924081e70d8c16392c48137026c0798a2105f203543d8836685f303cc5108357013503ce07989e306be026a079c09b06a60d0406a409b81e6026c0a1c2cd00460d341c840f3833a026e04d8a1b01e602d44f140f38b76269450e409b81aa0c8c0a18a1d068a0f3c4f1838f08ee22cc45883c701e60d1c8ab86af013503ce45880f307b2288417c9619267d0f3e1c788b3116203940aa83cf068e0be450a847f1426145430d89ab0e0a4c021e7c3c7116622c42a69389055e05ba1c7ca1708fa284c30d8477071e022c4578383080a13d480f839d108a181c6ac86af24bd0f1e2808b57142503ceaad95b101e5050e06a8323068a0f1c4f18fcd064a0ca450781430112201c1c18549203e4aac42188451442419c89795552b36036c1e98346878f22cc45883c7064a0ca4507888902850f1e23b83c722a20d1a1e3c503116622c491c8a21226a4b147c3892316ca186445085470a36152c2a482af0bf21abc4148a150706197c5c491670ec619b45098f9708be32c450b4323878e288406a83cf141e0c8c1a383e50c6228721f2d14f2bd90c8e06a83c714420f3c507911b109e20141bc832506462874adf8142879f0f3c50e88b11166429a1e7d5ed108a44bc1e783470a9a566c8aa83830d5e082a1e7cc3513c657b44219067079e55521e9d55b142d0f3e38680db24fa285a1e3c0d5078e27e44f143c7878e1bdc1e943c7879e0f1c28183d3802228721e7c76703221c621e3c54d29610ee63969044875b4bdc8158522871f285c458847d01e6014c509420b8282143449a916b0622082c99c90848707038c06a807114310cee386948c80df1c34a46806e85fb2fcc0388a5685930d7c55e41dd97560c9c58e406f98fa007439b91df247204d40378673068a19848f841cb92d2061e00488b8824f24fc03888b48207242c03888ac803b00741e585a50b4e168c2d49279079d007600e870f0a1a48d42548103057a07740449307075a0c7407d822524e217ac2f48c991a91040e011850d003a0b2408181870aca322c26181cb0e1e2d543b0913f024e09aa081c1070206054a164d2350952143409c85a529fa0bf20e5c01d03960b2217ec70f1e9a321c4d041cba46a06741c081ca85930074162834485632a0403889e0824f04440899108803b0ac4387850d246a1594254801d0bea17cc0ee85ef0af6335409387251a36353466c8d4105d63e52093c7550d2d0076158870f0b4a48d418f831d29fa478c1c18c8705621c3c2d29235063a53f48da87550e9e0b6400e850d0aca130c25485a3030e498c2f58127191610d416482fd255215ea17ec5a32a310b262b284a9075a40942d793e285631c3c2d285a3030e143491a84a905620eb4164831d1a4e498c2f584f727c60f4c93785a90b4e14342b284a9273a3c3c1d4921709861d3409c919a8593349c2fa42b18cc2))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc09b419d947e29040ce8a42826f04dc98a430781ba001c27c85ed0ca904a618389c9025119561658fb08ca70c1c81b81288c9b047c0cb84811f61191e2bb8e21089706b401383eb0895190e29f852f0092112e028844a8c83373c6c882e71bcd18feae484e68c5f022408c4629a226356225ac3450bed0c8e37f870306c60c8c3b1423d847a12d215dc23d0575082e11e820a800b2d7c00244ab8956001212ac23d04a9092e1258004897712ec0024627a7520012062c0c5000918964c78004836b06d40024619935a001202bc0570009020e0418004839b073400240eb81d600120c0c1810009124e2498004898b13140024617847a326a224c23d089118465a780048817102c0024115822a0012304c9570009181670580048c07332c00240a5847a029200fc23d003d180661c800481d303a4002430f861e00122ffc23d29b517ee11e8a1e8bef4b0400242e385c600122f8c23d194d17b611e9088878f0f1c00245eb847a56ca2f3cd5d0009179611e8ad68bc708f469645c1847a4a022ddc23d267916e611e95da8b6b4ad400245b1847a18ba2d6c23d10a116a6a3780048b4f339c00245a3847a32ea2cfc23d1939165e11e8ca48b2b08f4963458ba88600122c4c23d282915c611e94048adf08f4a04456d847a4f922b4c23d28f9158611e939a8a834e8c0024529847a17da291c23d20e9147e11e90708a3b08f4836450b847a415a191c3230009141e32b800484ef09dc002426d84da00120e1c1c30009075e11e81d684d309a4002427584ea001212fc25f000909be137800484c30984002425d84ba001212bc257000907060e0800483a308f40e841d3847a074a0e7c23d039d0b16162800489f3198c00244e7847a19aa067c23d019d0a0e141800484fb09f400241c5838a001226cc65d000909e613c8004869b08f41a64345847a0d1215ec2bd000903060608004818f031c00244c98cd2001206fc0df15bd032e0658004898f5a2c01344b5a736177464d8152896713a427a8f4c81e7058c07944b18c7a0c82009c0130b1512ae00985c0894f004c98d40c5802603121bbc01306ed124e00984d88573004c15c41bb802606ea243c01327f1039e00980e68343004c0d04475802623c2228c01311c110c600988ee8817004c78c43eb8026264a1f2c01309910f8e009918087b3004c7a943d380261c1a1e7c01323b50f1e00990a082df004c0b740df8026037a1d9c0132d190e6e00984308733004c9b44397802642921c8c01323e10e3e0099630871b004c93c438b802652ca1c3c01329390e0e00992da8703004c3084379802649921b4c013214d0d8e00987be86c3004c8ad434b802647321a3c01321d904ee009813a8677004c8db4339802645ca198c01319fd0cbe009888e8647004c32a4321802616d2013c013004d091e4c691ad048e17fa100ca2700122a9a0cec5532165050e0ce8057028507fe28e832103fe08046b34321a40a3c2a168c01305a108de0c99195046d0c6616d8040862f2adc03889ea85e70c5c1a4426384c6346a13dcef51f160b747bf42679a36336416e8d1084c733641758d4c84933aa41b08e6c84731464392422587c216e417841f18ae24a940f8851e82173c540858ffc835f06bc11282df047238da112cdbd1b6d06be6c5824304920b7c6e0416b99d606bc16f816a835f3df46e682411eb505ae6c58e38824f015c002816b0699038e02b80050646369a039c073024e038c27c41878cc20012071c073024e038c0c3812700e6239c131897701c624fc45c904d10c2259442290e5044a1abc19d81ae844b56ec8da41af824e01cc47380e312fe1bdc45c8861108e20fc4219067127e41344b28503035a06bc0d986190e2a0c9c2fc831912160d44877822513364ff40a582a904cd098e0398127127e038c19d86d112fd09467488e6d048a368a0ecd3950009049e039812703b201c4116d51b119d076619d80712a7223620d4c071119d038e76180e282e71c340d781b306da0c82071c07303cd02ce0d881ad29ee4e7400240b184f63c3c002407380e602c402b800502d606c40d681b305ca1d5405982af07023dec0718efd1eba091c7df40e3836206b419740b3816201cc02b800502d606b40d982e50eaa06c41a594151c8e0b7472587e881630c5c039c05704c6001202dd6b102fd009629793d680473e2c7b182431fbd00860ce801b975601c451640138026008400d80b10ae60e6c25583992a7a008c0cd85f1035219b428180250a96016c8d8850d1086451c27b86f300e614940af876911b901ce0588021002654f401181a90036140c012854b00b646c44219067195a03441cc839b0336574c0be83591305016e228802100460de2012c021004633f419840218042009403888d480430094038839901620e6c0cd84510042006c009834711ba22ac1ae92b91a7a06a2012ccad01a217c4336839901620e6c0cd84510042006c4bd898311d24b2c1b288a30f8a266c45d4021804208b402b80050b5a167c33594271d86272c46689970c8e02cc6f24021845a004c05883990042076438588cd05e6141a010c9010025006e1a3801b13a2234401280210672271a010c0250e16004a00dc3470036271ca0f8024803708b40124013802639fc058401386d20d1c058839b00b6038c00d801312f625cc4b3895f0d6e) (ReplayFast.packedGroup 6 0x1fc1aa8007056a2834042818701da29e407483252a6e03fc2a3854b1a2a3f3c68b86b30eca29747e884b503022e2a08dc37102ee0dbc03f816306aa00ec2658d1f237a0b3c8cf8375287653bc69981a709ed045e0b183552d421ff42bf889a81db1c1407640ff80fe058c1aa801b064a140c40040f180e20a32074c07f00e2006c99f8bb5064a29e206ac07f02c60d5400d872f0a9a03545da82e1066a1fdc89e87c5126d01fe074817706e2001c382807f06de03b6b3a831f0e0a3d2c92487ed2cde323203fc371069203a40b18071000e01cc76193552bd20f6417e8a6100fe292a074c01b01d23b0c03883712a6e1af41a480ed00de29a2076c0e900e2006c761953914e903a6038833681cf1d041a440e18272009a02cc0711499006e0038ec300b2049c00d40dd8aea1464aeb94df096633ca033c55321a90166093806700b102b60048a2280cf019c003835f144602b45d680dd160e266a06ec067000e0d2406e8bb101b6556c5d340dd80ce001c07040ad80ce049c00380ad01ba2ec4070d24d144503760338127000e0d2405bc70100e64c4c93e935507b219b45d38ba512c62e8a02cc0590012019c0038a22815b01640048067000e049c511406780ce001c0388a2f00220164003807102c60dc41a4834500ce28bc05680b7084a28ca05bc07100e657a49aa8a29060a289a056c18700e201cc15a89fb09263cd45138491060a28a2033c071000e019c0569061146102b603380071d8602b405b89070b0d03261ad8c3c816f001c39590c9015b019c038800700b2026c519835522a601bc515408da03e28aa03bcc1b1465019e1948071000e27ec033817706e201cc0c88fc513520d142538a25025628ac37c830f0401019e1948071000e27ec1a98067146645f41598071000e01648be82af1f0e57c49a5854b08ee034451380cb0c5d019e1b8834906e2001c386805900e201bc515901f1086208c09a82f724fa19b45139577145101660938007154601c44f24049857a4232012c49d01ba009416284f9019604640248025058a179c8468059036a420a02cc02501960b142f380dd093a04641d580e88093087434f402580b200940c88048804b159c32f849d0596148c226802519460e243b14059893a0164165852300ce4abc655828a80cf016406e82cb0a46127475088e50322045a02cc059032e012624e80dd009206b404681890a4604dc145405980b20024038849d01ba120405b806727da01dc9f6800900e23da42f993a1023a04640cc80af1822080c9bf4077981e3da40cc85f32742047202cc0dd019202dc9f680ad093a06b42f984810092019c1a793a10232038418980770ca204dc2d8868120ba10dc22281db0906039c7b7916d027601642244077816e4fb403b40e187e63d947c6905d01fd032606e8481016e4fb47b440ad8186059c056408d893a046c061808c816f037405b80c3069a58f401840b7893a037408c859f0d390126024804302310236b12875880cf06b406e808d018603241cc80672c7a12040184067811a019c0d680c90732030c33980b700ef120423040678192030c06e849d035a15dc2ec8447026e10dc0338677122e0f4c19c84ad0c8e151400b81830eb1019e0d68137093a038403383870d39019e06e849d035a191c00b807700ce4c143ac40e1893a084434e408d81ba127408c80e101da16b47508523011a420a076c51f0ac616b422740e1893a037408d819709020464021827f026e083c2408f6881bb037407084f90bda03b42b380f1032e120407d84471f6103c606e80e109f217b407684470bb2127407882cb023e010c0eb80071f6103c607680e10882111c32884f90bb2157c29780e5093a074430b8007023e46e4347868502c90386076856301c2159c1a680f101de03ec750827f0a46420c2ca8af281e303840768563093a03c4221852321060b2c1d840f1893a03b42b380e1069a1134078869b0b2a04ca094c0710012303a070c0ed0ac6179c8418acf01ba03840d685e700a2009c07685632106177c06582c50ace4234003865304fe131492f86090c7a0f8a076c0ed0252003c09b81c5058a18942f380cb082a423400395f304fd07160768129001e04dc24e852303a611342e980f10d3d04de2ec81d309f104a607680e501ba038424e81ad004e0fac22580510086190c20a85e7089a17b42b78007026e04a4166868f01f646840b2c1650ae21dea0b2c40502ca01c42418a4704a629420b2c40502ca28e451a8a430ce235f20b2c0091fe23abc6f18be68253127407681ad01c20fac06e802700a2179c094844c826f1a147d841298ade001c06e85ed1f6103b606e80e1093a06b409b80ed004e014416840ed826e0b2c24e80ed0d32174c094821d001e075c0c886108253038406e81370382071c0d6802702ca15dc25782bb05960704003827f01de04ca076c63b026e0b2c07280dd01c212740d68639038a001c0e081c9038e1654013827f01da095433f832106760ce4ad882d702521ab212ac60d2a29071624e8137059636bc09b849d0c7209540e282cb01ca06b433f869f07a6479c0c286108c9b015c1a442558596095231dc137132918e606e80e10c7618e43234307936628f451a8a391322290a09bc0dd09f217b432f82cb093a04dc9c685b10086193209bc0dd01c206b40e38027060e)) (q (ReplayFast.packedGroup 6 0xb846ea43558036013498f8640869b2fd40388a58869302a483143478dbe1b3400e8320867b4d8c606433b9a8e34241268cd886730bbc00d4337963a01c4503433586a21dfa188c06519b90c2e0d681b101610a1e1b2828686131abc2d34303ac3e0c2405642e78a7e514c19c42d9861602b20d7c1af163903ce58f8b2301e62a02139cfbf05ce3972113c3df10be1e7413940a18142033a0e7c1cf058108664148466839f18f431980b0818b234c03889768133521c04c407d8c7a1a5a019c03300fa0cdc846407d806612a497d84ed09ca01f410d8219092a102203ec1cf095200cc97d81ad1a4a001c2e08275023a01f4a09822680fb14e4257852b07f201f4062844e839f00cc107805122c60cdcb024033866e0cf40218033011e073a019c311067a479c16c825d19e20c0c93383d700650b6619e91e7095a12a427784e505b217749c042d9867a010c16c808f29e50b6629d852b0ec6499c02b84e5067a479c25484ef0e3e0cec25784ad05b20cd219ed26720a100ce08e8057003612b4257834905b21d0419e8347069a18b4019434d990a325c1738c8e868f32dc6a282e71a1d0cf669b8cb505ce343219ac33500410ceeb4a8d4a862313b4272833b080e174c2dd8310867713b427291e7020a100219bc0071a490cd66598d2105ce342a188c2751a490c3e53c800918c90c1600685ec859b050472742b98622223405641f9821617c4b2741d38c6e176427341bb8a3e16e485e963c830b008451140b78d261a3414140ad804206140568ec3175502b60108185015a2a8c1af8a23249a2ec405b8bad10c2210c833934101b62e9caad8baf01bb445c7d640b7804201cc05b95bf24923d2c309845101b902b60c28021015906160c282cd00ae006c0dd85fb08c24e347d841bb859a015c00d8c37059a015c00d80b105060424050856c830b006c75b4149913214fc33d865908da07e40dd4077881e11ec1ac80db02ca05fc2d084e12659008601080710292289403b89e5030601cc00d80d101b628a42c295212b1e28b4296840d144e0e2c2a5894514624dbc421414980e2060c03b89e50042034406d8c5514510086038807713ca0614517837100c600840c1872b003654bc336867b1452045c0a48601144d0616038818300ee1c041408a2913ca036c0c29377144906160c1872b00e201dc4f28ec3145a11f428083a2830701c4519807713ca01cc0b18ec3145a27e499f8b3f0a9615245188a2714560cf4512847d1452053e08b85f6811b4c4c90a85c70cfa0d1a03bc07100ee023400d81d2826b26ac0c1408d80e601c41a8836d1466053c5128ec3145a023451489ab026a228c89e901f1456060e25485092996266438482b9071a333209ac73100e21dac3b694750de619b45ac8a2e811b01c41a8836d1d8628b4519873128b6228c89e808d00e20db4519873106a2053c5128ec3145a516c44e912f0ce222fc5138073095214248b381350d5e060c518854d0e8d060e1d59167213a130436684150641053e038836d029e060ca408a28830701c4519816d28ba289a0a7c07106da28cc3988351145a060c0a78a290ce2516c45088a3105244f422f851b2891060e0388a2d0a020db4519873106a215dc0398183030a0bdc51483052afa407c4a28a311456289c0aa84a928a2104c1c1430580e20d441b68a330e6228b428082f714520614421884f228e20143b696a10cda006c6d682c5015600c217bc47d19de516a0dac2c50369096e122825a85af13c425942d1857a12ea161c57309a103ae24e80ea85834ee405840e381c6064a010c19f004107160d881c48577369c13e41b383661a9c190428d80e60f3a0ddc1bb090d0a2eaa592fb1d4a0a0a13ccfb104f10a1e06d8671075908deaa592fb1d4a0edc2cd823685074f4c141425580e20dc41d783291415094e5f18071148d080e12a867e80b301645f4420180e2559a0e1c1c30505074e1ad8fea838f2e04ad6419d833a26ca0d7c00913f905ae1a681af0bca003400385ff003615843aa851d2bc605aa0d7c1d30c8a071c00385ff003615842ee851d035d076e51f80091819074e2f2800d1b86071c00385ff0ac2006c0ed824f03a5076e2c4801a83a7373c16f8d9083a336fc1218de48393368c764824f1d31071e0e387550699071e2f2800d2c7a001c2ff8cea838b17a425841a78e0a146478941998bd60462052c75b231a159405241978b9e397a0c6c7410c99059683388430f8620a4a6e84cd2529035600d80ff01aa01c48a08b1a80eb14640b2800700ae06241a486c70daa1d5c3a7819924921c1428c800700ea065c0ac4075823a001c02b818100ea02ac646831f266a0dbc0c68d0283334924382800721c2065ea7e8eb9191a0c720c4d013058605620c0c10d020209f20b3c4f31d51059630e92488277126470082871c1104d62bb926282670f6c2de88c8824f1e0400d411f9486290451b8a3d058228e208ec1870c99046e639901881ff278403f89fc81db01c415b8c0481d301fc51e40d59d862a2c58e807f81aa01fc1b8834900de03a45da82f72c3103a61b8834901aa058c03f801b064a1c34038837100de18c493e8a63060a0bdc52c40d586e20d241a2807f02c60d54038811b01aa0dec9f4889b01b6152c53385f714b90356038811b0036236c46b837106920d140bb836f01aa) (q (ReplayFast.packedGroup 6 0xdc05480af0c8a0aec1238111030200d42168ec0806b025401b80a9015e191415d80f701c600d43d4886b0172039c43140b99bee0a8c14d8f2318f63b5201ac037015202bc3228247030202e401a8e6c806f01d40e880bd0c5a00dc04a8043000e05ac0ea85b7211a02bc1c980f300ae03540a340bd815e0e4c02180f3006e052c003816b29a6047400d90170356397201bc1d10726001c057804301e604740b5908d03aa16dc0f88ec91d7e18b401b842f017907c60e883930086001c0b581d503e2166402e843e83e305ac0578393008603cc02b801b000e052c002814683a302a4003804302d6534c7bc8393015e006c748814b1c7a06ae176814682d70e4c054820f02d63d5c794828f1c0203d4748416b8726083c0b58f330536382407a8e9881e7001c2d880f282d70a1410782891bf603d473d40d58086001ca6980d5029605ac01b842f20fa192a0b5c01b201a0bb472c41478152001c7c58f630482047413e8043028e07542cc828500ba3ce20a3c20f028d03fe00d8d8d1b2103ce054816b1f5608cc6e540a981fe03cc0548075038a097412b80170d862cec0f840ff81e602a40e2825d04ae3c12079c075038a097400b81aa815302a403a81c500ae08ac0e880f300e203fa0e8c1c500ae3b0c03a80a90036001c0e840a9841207f481a8015015206ac13840a9843e001c17981fd206a02ac39b857501522d8c1048c1b0356085210fc1c50412097412b86c2842b01d40e2805700360ac407f807f02be2c7ca058b1a8357071412e82570355082603a81c504ba005a0fec2f30e6e54ba0f8c1c5023a095c34b411b806a046a0e2c1430689062651b8a3f104e26ca04ec69f0d36180c0e2400583fa01d40fe81f101aa14340c48781000a130c3ab82f2800b14340ac91e300e6176c25e908b0eaa0d1c921821f0202043c066809d082a001206ac1fd03e2143400d80d513120bba0f8c01b00e2093c10483270429035603881fd00363b0c09580d505ca098c10484a903ba2c7c124814b062a07c20eec071064e077428181af16de2a02104c01b1d8601c4127832703ba474458d40d583fa006c038908d123e0bcc86d81a3049e0e247de832705c203520fec0711f9a0b7405681fd05d640041768e57123e3fec25b8b1f041235c40a58eb685d70624809850d20ca39d20fec2dd1f9a02b478a82e903fa395a16ec0ad0a323f347a581891e2a0b741748fb906e6395a0fecf151a4a349c7e6807103fa0104386833320020bac5828bab2d1e144c74f43339f9a3494693870d216a3d347dc851305ba07745ea41fd80e2002475b814b1ae207f458f936115010c76275932680fb01f413f42fb8b5a508215cc06b00e23d52133c16b1f35096e19c82b8843f04340ac40758286004403a421582622c6a03acf4b068a01d20d1c2fb293d065e11d9035276103a676180e90bc1013602682ba82df01c47618abd1c922afa09fc0071d8626cc60283e906a9018603880608273006c238824e80c301840eb402d86a600b2070c31b00fe28d2023c51903110076162869e802f001c039801b003a068c85a826701c205bc023814d002e12a425f8139027e065c2518396802f015c00e81a3002e011c0a580e10d5e03541628f04808f006c00e8047034505be17981a30e9e047400d801d216a099c3ab8007001a5814162834881c3006c00e82f3034642d4133874f0eae047400382bd01c20034b02834881c3007415e800700e605bca7c80e082df007400b82f32c36006c0d190b502de0af40a682670e9e1d5c2e7811d000e1bb49e684ad0d46151427b8215015609f210ac2bd0196042420e84690d3505be00d8047a16a059a00bc01b003a0bcc0d190b5002e011c13387570e9e4074003807302de0854070416f84b6005c137816f0112087a0b7c01d002e011c17981a30eae006c85a82670e9e001ca0381230a8a096c137901d042e4f34039831d029a18440b7841c863b085c98e425b800e01cc00e84311d72323400e81a3216a173c00386ed0d460c7200bc0170036007417981a3216a095c00382670e9e1d5c08e8073042a096c715857884b712a41a480e0842b001c00e807308623ae200bc1a30b9e007408e800704fa096c2f782150c4659c402e86930a2e005c1e688770805096e76180070036015c179801d034642d41c48741023a0e1c12d838301e20c9c0ed425b9e163f7c7b18dd50b8a025431683711fae1e5419983fd083e07c412d4389a5c60fa21c3c11d057a09f21c1c01b1d8603c40d741a3803a0bcc00d82e5000e0474a7e86ab0eb615940d18e2b0b5608ec162827c824f05840b189e681c304fc070401d80360bbc09385cf000e422c35386ed0eae0074727850d02b243bcb1c424f947e093c603437b94ea29c4525873107fd0d2680e834904f90dd652c86f900b10dc601b85c3085e41fa1aac01b02c20d5455d901f2086484a1aac01b26c6122a19ec18d148109ce0c683ae849f01c400d8ec303b60cf455f406180c24edc53741d794d601c460340619d862924534894500c20d142f341d187d206bc1da95391419070e06381c282d752ec0e882af049e09047fe8f75003605ac80b81d7009a4c7c13941d7849e3ff400382af02d6405c00d82411eea075c2ce95e51f7e0b847ef41d1a9760abc0e88ddb000e006c0b58de706aa075c2ce95e51b9e) (ReplayFast.packedGroup 6 0xabc0e081870b4e0b840ec86cf0212027204dc07104e6026c53a418380e209cc53a835d14e647840c1835d253e22748978071120e566c1034273828601c417582730b925664422912f0cf24ed4acd8329030629bc1568a0c84e703ac0c380750d5e09ca175c2fb013509ce0389537030648d4b0c92ab14de2204314812b24860dfa12ac2b300e20d7404d808905f654e40c181c1014a17e430f837a81371bdc1ae807101360c1c19283290306281c28192b9226a095418487148137050c162807100c60d742fc83032572026c192832904aa09cc0c180eb030e1b8c500956f02f2099c175409b81360c0a185c14306dd0c0e0a18302860f050c1ae8b6506070ad419b42fb86ba44d437b850302ee0bec0a1836f1fa50bee044832502d6060c0e08619014a17e438a86af06260182179c14300c50bbe192819285db04fc0d1c0ff034603c20f5c5ad050505360a685f5239d001600281ea85d7001422b407d800a01f20e1c00503850ba6002830a85cb001418140b7800a02da11bc005046d0a2e002828a85c7001424142e1800a150216ec00506450b6600282e285a300142da41d9800a0762059c00501650b0600284aa8497001412542bb800a0b4214dc0050c4d0a3600284b681d700140754213800a084a144c0050c550a0e0028fb084ff00141a1427d800a394a13dc00504fd09e6002833e84eb00149c74273800a3932137c005050509a600295b084cf0014a834263800a0b0212ec00504f1095e002875e84a30014709424f800a3fc2126c0051f1d09260028fec848f00143b14245800a1d82121c0051fe909060028ff88467001478840b1800a02c2115c0051fc5087e0028eaa842b00146914209800a32fa101c0051f2507f60028fca83f3001477441f1800a3e420f2c0051d2507760028dc483a3001470a41cf800a360a0e2c0051bb506ce0028ffa8357001480041a9800a38620d1c24d01cd064e0028fcc831b001472a4031800a00c20c4cbe7001228d20c0c0051a4d052e054814a82df0014a10416b800a3faa0b3c0052d55054e0028ffe8297001426480cb0325051e0d4896e827f001461b4139800a0bea092c0051ed1047600282670b221182085c0ff000a008c0f68f3e81ff00147cd4081800a02047cd40f7800a3cfa079c005039d03c60028f1481db01c452540e98b9e06ca073c0051ff9038e333818481c3165431740d5800a349205ec0051fed02a60029400813300146ab4095a88254ea03fc00508c101d6002875c80c300149c882d880af001475b404d800a07e201cc0052c9d00de0028410804700146b8401b800a042a00bc00508b9001e13380058046001c09596b90009001e03a8017055e001400381c5023a008c039801b032210c40a9804d024a059c0028fc5038a015c761800700e610c40c8811d002e0abc0118153009a5894068803718360394183801b004a420c0308ea9064a0dd45384017800a001c60d8037038a047402b802300e6006c76181911f8a10c400b81530072013400781252c4a3dfc13d80d101ca0b841838faf01e24f3467d82030d2d00e60e282c4802f071401180a91ace3d8c7c5826f04d2375400b8f0b012a00e47ee404d8152001ca03804d028900de0028007003b306c1f4400580ea001400e81c505e601fc02b80370036279c192890700de013a03fc007003a071402b801b000a00dc0748503065a279c04c804f0e560c941b39152803b071402b800501d2008c00d807f067a00744d98139203e220442188450256419c303934101b6056451c85170bee0624070401d838a015c03f8005006e006c19e80e90a0604740378a432a0a341c2fc88432bda11dc00e4005838a015c00d80071d8601c405e800500822af40af940b180a01bc1794005817a001403881c500ae006c003818d10c2211430391f501c62aec1d0856502de04ac06a40e382be02f400d8861108a181c8fa800500e2071402b80071d860bcc07180ed027e556c3958bfb08f61c3474040e385e6140c5b7812b000e159406ad0ef0af502f60e2807100ae3b0c1278abf181a09cc926806f1829001600281c5002d001600281c5023a008c0548fdf1ace3d8c78581ff0c5a171494587d1031a21ac324400580e2071402b80230036001c761801703fe02940028b1f02560772052c2bd045100de4f9807f147d00d60899022804700d401b814b038a008c01f801b000e0304146812502cd00de011803500360404a2b4023806a02a4003827507264e34011803504ea001c9c683930bfe00dc00d82ed01aa02f40038035271a0e4c13a85ff0286006c72280a50b11035600d803504ea001c9c683930bfe00dc17682e1028639747df80a58902049459b80a4817b006c01a8275000e4e341c985ff006e0bb417085bb0b3616640a180a900e6090c71e8f5d0902049459b8391034500d601a80a9000e36fc06a83930086372c1428db3041e534c6f380bd01fd035601a8dd5003636c41748d91017b052c6d140b98202408a01bc0a91ef2405c1218fae806b02e401b80af015200d42d78245021a39b201ac0b9006a00dc05780a9023a09f407b8e1d0546405463d829b1e8d02e601a8037015e02a47ba811d0b5e04341284035806e02bc05486450576091c07b8111006a3b8c7008f710b8a2a1421684dd0f5221ac63b8f7718f63ca40f28f62806b)))) (q (q (ReplayFast.packedGroup 6 0x35e14385250259016622a80d300e227cc06b806d0042143c0c4845501a601c44f980d700da0084097805902e611ec336836d25c2356c1fa8212825f034c03880d713e6115403684a30041035e069807113e6035c09e84a3025d04f6069807113e6035c0c4812f00b205cc23d80bc80b3050c0a380530286075c0c4901f109e201406996a100b104be0c480d30032008423e8501061e0d6c17b943d0b05035e069807113e659fc069807113e6128424d8019004205cc0b68a7881a7050c06b80d3157e12940ed40d38286034c0c780db01ae11dc51f84a5094612740c4801902e6153c2808813124d035e0a180d3031e28fc06b8c151972163c0ed8abf02be04b606d82870fb60bfc29087c309be086206bcec30286076c55f8189025a035c1348172825b050c1d780d3031e28fc761818903b62afc06d835f26821f0483390e5237a44bc421901f0241035e069818f01b605949a040d381a6123c0e180bc81a7050c0e1818903de4d3c42286071086419c0cb8abf147e13ec4b68971092206540e3801902e61be409e839f025e04b45d69341092e034c06b9085107a3f543f5832a83df050c0cb8abf03de065400c421f8e1a532a0f7c14303ae070c0cb8abf147e54f40c4854f0a0215f40f7806f1f660eba0f7c1432a7a062428081c3147e153c2be8843032e2afc6838c148387070c23b858e8387070c00c8477031211fc2808173038f050c51f8197157e55644219067038e078e0689340838f050c2098fd92a4219b43748c148387050c0cb8195157d065e0a1948103b506560ca8e7f031106560a189ab028e065459886150c160e3a0cac143182a050c9268a3e831f050c531807117fd06260a181ee82e7050c1a640e38d86004204bc47d0031021602981d68043268c0104059804a0b42010d23902e60db404b8021183602140718058810b1c341b6877d0a86063c2c98e0280b30b2c0b992e3012e01644e4828c80b305cc1b682d5010a1c3494492e305a6016417680ed857a07041e380b08043050c01081da81c70b5423a40b59dfe17dc01293ed0295023605580308043006401080b500e229c42a685011096050c03882b500220acc1578019004202d45388501028e0b641a98fa914b2191423f81c306da1c34944821f045603f4197402180e2008491c8a7680b30ddc0068196804301c411681ae803306240388019117a06bc0a18059028600640c48021063601c404681430032008491c831a812f011c1b683788043050c01081891d8603b400c8071117a293c0d786790e5e0164192832921ea02b400886b70112201c524402183123b0c076801900e209a4aad802100ee291200cc019032a0622046ca4f1e5a023200cc057028606240cf80e300b203b403888bd0032061404b81910a2235dc18d40978286062403880e300b203b41ab8a4f077242c404b8a488033050c0c4819f01c601640768071003229241558191063506267618143038e01640768a3503120c6c1af81e301ba2faa0f1c14301da28d42a781c700b2062418d888717da1c340af82690e6e49f45f0802105723a020e3c143038e2fb40a180ed03123aec18d41c7828625640d740e38286071c0388a4f06ae51d4452880501c603b40389475114644f491a901f1491071e67280ec832b01c452840ed828603b45f34103859e59d2064c0bd038a10ac127408d8286023418d80711496153406492ab14a1032603880c91492143425485770e1a203470140c98d6e01c48828a4a811b050c038808d063629244d181950a2601c452881c706a23672046c1430aba468418d40218286094a008c08d00e200440108a048023050c046807100220ac476181e3141a0aac19b402182860234038801105623b0c0f18a0d066e00845978a008043050c046807100220ac40f18a0d2c9a050c7618337011a01c4081805313fe14040f18a0d288a55f423e8a0b140614442fb80c9141100460468071050200445048143011a01c40f18a0d1d860cdc69795390a920082140c143011a01c40f18a0d06b63b0c19b8a0b257200445044021940a48d401041e383c6050c046807104d2280476183370e1a48e493e82b100ee280a0f1c1431d860cdc0468071020606bc504850314160a048ab86af0d6e28142868141126a0c3412d92cf03c50a060a1808d00e2040c0d789fb0502306c4f04281811a01c4505957b141106be1b48046811b050c1408ec3066e27f40d78a810e1a023458f88611086419c1af93412646037493e8b2081bb0374430408d82863b0c0d78a8106be050c76181af066e0b2458d901f108a44bc87288430fe2419c27d8519050227f4540815f0206266c991808d164247dc17c8b048593050c28c82810e1a15d44fe8ec3035e2a040af83370a9e12a4a19806f072a3d345828b2106a20b3c70b8b7104f304ac357827902b10a060a18ec3035e2a0419b8a871645099e1cf8267049d09ce34680d88253050c0948a408313050c0c440e99e8a0f7c7a040d9849e008c1ee80bc808f09cc03985190e0215d405682811dbe19dc339914d01b21c8c30e868108a21c8c07482f5008e1e04a03826e808f011c391427380e6146438083b30e4d09560a18a3700120bf2104c1431929081e08382088307041c02b409b82860d4c16440638566050c038806304e629d40c1809b040e06141928254840f) (q (ReplayFast.packedGroup 6 0x162028004819b128c00c4097ac4a131a04ac3c90031020604080f680ef063c03889ec80d701ac7618077027208ac0b381290cf6124407081c70566107c00c847f128a21148728cd3058a025404b872b066a3304121829703e1025e08680970a1a0504842815904b612f4066410d85e6038204bc50d02820b340ac852d01ea548204ac167003211fc20f821f0516092203bc06b1d861c3491c826900de49f40e38197031206dc1588267003101ae761870d041649ec33692390e6e0d9c093806f04d20254035823103b60434196850329ba258c4228077003101ae105923904d21cdc037812706ce025403581470a06152c14e406b841609a403792390e6e049c1b380950e1a036c035815d03ce05cc9a080770f8101ae22a806b1d01025638681c3027a06ec246815d012e0252105c20b134604a2105c13902c20384105814f28ba059c281854f04323b1447580188417038476181390ab2059c281829c838f1c3410581c724fa053a105d45d04d2059c11582190cf62f9416c8569015105c6acc8845225e439442187f10a9e140c0b891551f52445c39793b501ba02bc3578645056e02b41a8820b21ae0b142d442b9a76a02b20aec2b302ee05742a785030572071c06d92b126810ae6159815f0a9e140c14e82b0856719ec1d383c90a7238ba158c54f0a06081c115806f032e4a9c03bc4a321ca181c66991f5058a181403b80ac853b537414cc843108a0a1e411847b01b655dc94a8a1108b50576386813d050e04e439b927d024e05740db428783de1c342ba9599108621144118287026a41540db83c101b64a52143c42313650866134821903de04e4acc884500a6181c4d992592b2d086610c85170116140c1b58158843309a407081db0e22014c10c910480ef061c03b869a8503032c13d41d580864e8474d8599070a075213fca6700e20652135ccf904f5001600280188287050c641402d828600b20cec1430339049e0a18126818b050c062418582860612129c1430b91047e0a1811e846f050c18b4231828617820f3c14303cd08b60a182fc809f050c027422b82860e92112c1430741087e0a1936a80d7050c035421d82860d3a10cc143246d084e0a187c8841b050c6234207828625820f7c1431171076e0a188e683af050c4b441cb82862fe20e3c14317dd070e0a18ab68377050c5f941b7828628e20cbc14317f506560a18c02831f050c55c418982862ff20bfc143181505ce0a18c0482cf050c6074163828630220a7c14317ed051e0a18a3c827b050c51b413982862902097c143148504b60a18baa823b050c4bf410d8286279a083c143157903860a18ac0817f050c55140b182863042053c5ad030d013637b86b70aa61cb46a192d8806f00dc3288445005602fc14140378056001c0158037016210f4294869a806f10f4015811d0d3500ae0c18037005614dc29e8531025900de22286510d0a02fc01b8523041a059a01bc0bf02dd00ae015804d006e17040198385086500de0268037020d01360158037027200ac21d804d006e0b2c0709509043a0a0c08c80a70a15038616580e1050500ae08685c1005600dc21c8033070a04b60dd8016805700dc08685df009a001c106821b0bc6071407b80230366039c05e802b0449043601b801a809b1274026410783020432026c04d0a4600dc0088107070a043600d80d50865041e05681b701e10136291803702de00dc2d6826a806f110c222804d121a0434291812d020e142c01b412d8a1602c2086c4450886243402682cb0a1601fa03ec28d00410136222807d009a00ce2548033210501f62228435088615141c285c1040e0cea007c07d030e01d43698341015a0b14137901303aa003c13f407d868201cc0c3861d07ca0af403e40d39206516a05ac1430395023e0a18a4300123042046c08b003102161b091b280ef0a742d34059880a0062010c02100b239fc0c7406d811e006202dc10d00ad0086069807100b627cc02c818f01ca0084187835b03123f1400c806d1086213c8a388052daa5a8433682c5011a36b2036c50100b2063c06980712afa251453b80b502e5008662a802080b7050c0c480d300b601dc0eb806d00de0ebc2a68085003214048d8884320ce4d0414b871c810b016410f818e80db0624069807114f24cfc02c818f01a601c42a6854b00d901de0c4901f109e2014421906700b6034c1ac83f12681016e0a180d300e2062402c818f00ee29e40428c5501a24d048338843203e016c0eb408581a601c40c4807714f202140a180d300e2062403b8a7903ae407c42190672682050c0eb801900b2063c33d80d12b1e05cc248952108fe0e7c20d8237200502160a181890032140403783af2afa210c833934101a2050c02c818f01a60064280806f075e55f4421854d2a4210349b740778286034c0388059031e24ccb6e81d71086016c00c8501128a55f4036c173029e29da02dc14300b2063c2868147166226ac97a838c80b3034c038845500b201b40a180d3025a062402c807702e6036c13483af00b60d649a0871d02c61cbc14c87c080b7034c02c80db06b204b40c4805b0a9a04bc00c80851086419c0bf94d9046102160a180d3025a062402c807702e6051c80f808480b720ac41187c71086016a097c47d0e9504b606980590b1e127ca2e801908b205ca036c06d14f2) (ReplayFast.packedGroup 6 0x1c49d5874904aa191401281a280eb19c406b405b8a260cc2022c6af00e9005e01f82c08027011497d9085002614240ac4013a5f648d402885df285615ec8428033035a1e5402d8013055e095c29a873b002e022a03fc03f030d004e97d879500a2177ca1590850a1206b403f801304ad01fe3ca80510bbe50ac0d6803f00fe0b7411c408b829a0d8a03fc03f00fe09b403a407fa08e008202dd085209e0116022805b01161bc202dc07501164f0a01fc03f00b601f6080800480b702cc015800700b600ac03f405b80b601f4061809e807f02a4015803f017a068a054d023007f02e401f80c30bda00fc33280050156052a01fc0b9000a00fc0d280a8817300ac05c81c8817b016c2dc82470ac24c5411e40b9805616b45c240b3805607aa055c0890c2d029e8088d7b07be402204fc50b0489016e015805b013e029c23b869e80fb01f4002942f0171029e03e859f0009027e03e8753001e0084002859f051901f601582ec80b702f402d81110009016e02d807d015e001a03ec0bd00b602bc3a98005013e17642cf861725ca01f204fc1110601016e0e28005020a02f201cc05b02ee006401a802b121e210c83388230072027c13f812f01b611f41e1892708ca266c0e5829505420a9c24e8e051e9e3464797409f806a011c0108ec500c7135c0db40479e76011a01cc0350922018c01c8021013e546c0a4409f8a320064487884320ce05dc280809f092200ac0bb8155014205645b6811881431c14044805d06160c7a01cc063006a006402d890f108612442a68711007202842068413041a11fc69f932a814312442b98177014211bc88b817f0572028e27684f509d20ab41858f128143243c421906702ee027e0688143133500e6179802b013e548407780b30071027e33d8063006a0064487884320ce14fc04f80d1066a266a04fc53f0cf6018c01a886f09ea1e0c04cc35101b9018e24880350032016c48788430fe2419c01581ef025e052433d802100c604f495e89b30952143404c8cf3015611ac018409983c65482031c035047e0b6202dc0350a9a0d940bb8127166900d601a807100b6094c04f8ec302ce04a4112815f06ca1464382806300321404aac88430056419c29393fd2ba619b410480d1054615cc248886f17ca13b40a7847f288e3d3c74f862f21821a6a031c03500e23b0c0b38129044a016c129809f0e0a0d940af80992ab2210c83393fd2ba6018c1044099806a01c476181670252089402d8253013e1c140af84cf09f60bfc04c8162813f00d4038809f1d86059a04fc05b04a6008437b80350012153c112940302be210c04f83650a4e00ac7ce409fa28e419c01a807100b6094c004822502be0d443b7817d0cda082414b80d100562bfc5f284910032053c23f8fa28133532c115406381a20b0a02dc03500e203140d7803b80d6008201ac05700b600ec98681910e0a00d430e8721216a084a01dc191044a067c539803504a604e4100803a80b7008401a82530272067c0c88a73044a05a4031835d24460df400883250112061440382ab14d900d601a8191044900d609c805b033e00d202dc0c5035d00d60388a7300b600d4115811701b601c4469955520ce05944218a5b203e13e416c81a114d900d60388a73056600d400c80d12aaa419c08b884305b2251452d405b8042094c0318424806b00ac33d95210836106411d8030801f00ac050800f013e016c36a84d5003224a401a861d1e6a05e40828098806b003c36b951700223c1407980348143027c02d86d700560bb42ff8006813f016c36b80730c9e0f9202dc075030e00ac176805b0506029c03a405ba71a2da4655404b8a2e006201cc02b0cf64fc491f84910d361734173403784523bcc0084035820a1a6a017c22101c500ae162805b0009008e28c8310803f05746a9401b81d2358200bc3810d520fea002c0050306007a002c017003600ac002801e802f00ac00f8017000b1a443478004802f00ac00b8005003e1a2c073802f004603c40c7824f0366071407b8153044e0f4200bc017005e007c2e9821b04b203dc0a982a901f606a2017c01f08a600bc01a801f0056168c002402f803e00ac2d18691000900ae017801f00560b2c29180370096028401c4037803e0b2c291801b005f00dc00f869100561a3c9f0802f032e4bec0b7402f8d221a3c01781b3030202f401183e100320c7428482cb1d3d00de00f80370d221a3c77240378752007c1e683cb07de0fb401782cb03bd007e0e1803703ea012c22283a90bae0efc284801f019e027c051820b027e13c41e583ef03a22d8c0f8413f838600dc0fa83a9077e14241058f311dca165c09f420b838600dc0fa84a3075106260c4807114c107d601b81c301c20064251821905d900de10581c303ea00dc06c82ed0032086600293a70b2d082e24e81f583860bb4a17807e8387070c00341f1925a139a0e8c52f0c6a0d8c31f41c3850607440f884a303860064176908501c107c608c85950d3907462f5868d0231070e21d868d0385071e24a80188387125417180188133251c04c402f805e00640d9802307c202f2078c1b3004607d407b402f87ae001416282cb0a4606cc0788023005e03da0cbc30510d9063e1eb82e300564212017c5bf005e0bc20aec1d107be094207dc0fb00ad04360f8820307b60932070c27305c5))) (q (ReplayFast.packedGroup 6 0x2da04bc0210d7206aa01dc02b1b5d00e6025850d00e5009e01c803b004d02560268238811f176430b408b887600f2043c009028d01c6004813c80830a6c08c40258082009202cc0cd00b100960128070810b0794087810c8107007404a801880f70af404e4079841e075201fc03f049501de0e9826080eb00fc0ec407387ae0ef200cc409003101c6200801880df100c00c406b87ee0062031c3f90031016e1d5801880a7187c00c404f8c360062022c60b003101063078018807701ec00c4039810e0062016c509003100961e58018803b145400c400f80e60c82004c025006a01c40078009003a02fc7618107005a4ed4010402d801e002403881db035e00240128035005a050c1859675059e15444244025805a12a4038800f0012007405f802500ee15cc0378143061600e438286d5034e1c8413e8211063d00e6038800f00123b0c016810700de013c2a78d2f004100b60078009065a01c40078009003a02fc0988ec326da041a00ec00900e2003c7618107003a0cb480f8845225e00b401a911724823b64010402d801e0024016870d004a49f403b402d80e23b0c004800f020e0074196901f10861fc40168021007200d40a1830b0206599a01cc00f001201c40ed839a805b3b0c007800900e2041c8f2804e803b0024012800f00ee15cc0388ec3020e1434a19923521fe0504010803502b203d4087801d009e028c8bf83d4803b48d401a943300423b0c00482ad0a1a12a4012800f00ee15cc03881070e1a0264789400f9d8601c40168573003a075c00780b10e1a00e4286803b21fe050415685d502b20d2c07a841b2a4100ee7618071003a04b40168ec300e2007400780b10e1a00e4a65801900de00d4004803b00421ae404d89bf0dc204ac16f90ef0f0a17f4008403b9d8601c400e800f016200e403780350a1a12a4386802d0ae600ec16783bb1e9a4c3409589bf0d5e09d4108872080773b0c00e800900e2003c0588039013601bc01a850d0e1a1b8413c899c807301c4761801d001e02c4016803909da14e40cd40399d8600740048071001e02c404d8039004205cc016867b0056124403586b700a63d6437080d1015e0b3c239862f05ad00e60388ec3003a003c05881d7035d003e7618071003a075c0168039001e00eca19817309fa01d400c403b8ece0074020400f8ece0074020803906ca057c007803516f620c476c8039005a3b0c038801d03ae01d400c943302e615543b380091b7612e40dd812b0826121497f9453014100e67618767003a01c401c803506320b1c09640399a0e1ecc43d803f030e01c4761802d003a008401d86f706ca1d9c0af85f7005612440dd8559007219b43b788a30f8a574c068805b008a1c5202dc02d02be17e459880190bfa00448af862e807300b4248803f030e01c4761801d004200ec2c585f9007100ee0eb850509fe006409a8172807300847618071003a075c01687150d5e0a24020803f022a31e406f401d803a0f14921401d803a01c401c401d801200ec0a1801c8077556c016c03b004200940388ec3031200b401a8265032a081c0d7403b9d8600940c48071005a018c01a402d804a3b0c0c4803b249a09fa00ec30b02d5002600e802500e200b4103805b001100b6a408009801200940c48f2d00e200b401f80b5004a00240c483e91d8e01e4072802b02aa36b40e68419064101e60168009004a062407283e91d8e00fc03880b50056055433a81cd064100b601a8025001206247968319015a00b403c90e5237a44bc17c4079801200940c48f2d005a01c4047889d08425b5203ac48913561c1428a861b010a06f45bb404d8c420062012cec300e2009401d8035009a399408380db0136014c023802080a71cbc9a087c121ca46f489780bb02410136012803b006a011c010807110c2211487288430a9e00242b581270e5e4dfc23c8215103a109c0b8403b80e21d04007803a804b01c40268025001201d40298039009d01d6012854f009a006476194491086451c411847d078600ac22a867108c6117c93b80db0a4202ac069849d015100967618071016202cc7618071016200ac03a81bb0172009401a82d10e5a022c117888a80eb3b0c03880b1009a05b400c404d9d86013401a8053013e01d41188191013e3b0c026803500a601d41188071094602e40dd8559005600fc0c382e9010600b40b087311b2e034403c8096817300fc16880250165027e0268035001e008402986f7094600ac04f854f0ce2115423d9365131602a6149829f054a3e847a78b271e5d027e004809f00cf00fc07540539d86003c010803f00e2023c058804f0a9e140c0af95591086211414380eb0395013676180710ab6013403380a9011e02c408e804f02be014c0e5847b05321602054cec3009a019c015872d01520c6405680b9018600844d8889d225e022c761804d00ce02a418c80ad018601c40da81bb081e02f2061c61b02f502f6396855b0ad600844d88215113a058440d40b99d8601c4059c075020d02a639686711d8601c40048265117e076c02980aa80cf01c40b9817f00120994196404d8152013430d85150e5a19c48d986af00ce4ba2055c07104aa08da033c89d225e019a026c6710056008427f86b70dee26c4026889f0c8a20fc978956e81533b0c038808f0162013c7db901e813f01d411b408b8ab6) (q (ReplayFast.packedGroup 6 0x3c00b8001002a01c40508087001a004c00e8011064200646ef869b01de16443368675122e04ec054803f0012008200cc02b021203f43438e1f01f10046003802b0006002c0078017002a01c40508087001a004c000860d1b5e004408780228027001c03f868d078e01dc022847f09b500360158003002e002c0008013001a00ac00c40178b3613642e98262802b0054008802b00350056001800f0056187402980210a0a00540d681b105d2079c03a86451f5200d200ac60d00560f1c17780ad01da070400f807a801f000c2ce85a50b66003c00a861d00a6070401080ad05de001c0388087298e4ed404f801700690056005802b002200540854023803a008c7cf8fab01f210a40848fa280470a140f68d63031605d200ecf471e8210a42178f43021236ca00ac0070022000c005859d000200ac0878101002a377c00d8070802b003c11180f5001600ac092400f8006002c2ce80010b5600ac131800d801a0204008400d800e01fc01a868d0c8a187402980210a0a3ea411680e102020322000c0070056003c00094310082017c0638011007a014a005c0030bde00540ef802b0016003406680990052060406a802280370ad407f400b800617bc00a81df00ca002c02e80110056042400d801d004a00a42e880d8804b00b403780011e09007600380032912036400e401b830217bc0ef800b00ba013c3098705057e01cc06c4015800e000c01582bb00a6085c00d868d001a031c00a401b8056000c1088013003309bc084869a802b00f406c40138d0203ca006c5ef001a424402e8118801b084410b8040800700ac001800d0202097413794f1002a004c00c808904e10066015800d01ea0632009c02b001a043c34e400d800600ac01b4009800e009a001c00100060b8c02c4003821e03d40d6800d001216949d0802b00061a7a006c02b0d3e0984021802529e50026004802b021e040407a827b04ba191403f83c703820004008800d0026006c00c82b50109006e01a872f00420ca44838479033e026a009c6770061003600686770d390036000807f0c8a0544006840b0e4d0036003809d014600d40388557004202bc7c38d2b0aba021a004c02b039a004c004863d064217cc087802b001a09846d7400d805600ba004c007002603d4080810f0056073434c807f29e201dc006809100360b6c0158033007216fc00481dd052e073a01cc1f9000e0a5c14882951be637bc6c08deb062602ac17280610f2a37c2019c02b039a0b6c01c803b00663bc201dc1fb0b7e00246e44039800e0044036803d046616fc0588ddd07b63782019c20503f63c1a00dc2db003601b4008803900663e9478d81f71fb500e66fa8e0703ee383a00dc007007a006c10182970481006e6fa8e1b1b0a172c00440138026006a019c2971f4d007e084826e803700ac01b82610d2d004e01581cd0c7a40d49ea8321018217cc08c80cd001e1a0c00f80a700360a3c009402780e202742698086804b083c09240139f4e3e7c6e580931ac9001e24e802b004e004c1768283000e0664044859f0049004e27c8012804f032c03e8056804b1a7c04782ec803b012c046806e8027004c2264019803a0092009c00104dd003e007801900d6018c00080128033003c031800100d60292007c00100ae0424089826f001e0034a78825c802707fc008400f8bae022a001c2610249000602a849d004e00cc0098001006a025c05640018066177c0288039004e4234000806d009a025427a80188003009c02a80010076177c02880730ac6000c2d580468007009c2ef81b9001d00060198055083e009c05685df00a2004c84681ad04ee141c000807300060f8c8674003812e00d2000c03503c201b402480210d7235fc6f380010b1a000a024c3e3012900ce02a84f9004e177c0288039002600cc862806902b100ce013805500a2177c01980730ac61b24023c0cb00cd00ce013908d00aa177c0288039002600cc02d806d009a4e4c04180190d4a13c42719303028a048c11a8049239e1a6413d8047164d0126013804880cf00ec2278415001d01560338055004e42342ef8051007a00e403c879501661c8401040b3804e42342ef8051007200f403c8795051901e6036815880cf009c84685df00a200f4036806700420134390879525fd019e013908d0bbe014401e806d002600d405680390d72019c19281fd0f2a0562033c027002600d405693b5010d004e033801280d3009c044908c804f009c97d8807004e4bec2ef8051007a00b40199431038201e400840278166023405a85df00a201cc57c86af03820504768923528ba02cc034838500660e740088035004217f406580b70172009c20b8137235502e62fe850500d207a41e083e7102e206442388832b321c5c1948086816f1414379948f0e2a064443d8883110a419c40c913d07ce56642708087225208c2059c1c100a204dc01580b30d360a0412f8532816701442ef81c7016601ca05ac439088611042b180b480f301e407b81b303e6064a05ac5df00a201cc046802b04d5009e2ef80510072055c2ef8051007206b40ad802721fe01ca059c0510bbe00e481f4009801206fa058c009023502be004819c8157002409940a98012047a049c0090125028e004821c814300240f740038012000a04fc00913650276004812e8137002453a40998ba6) (ReplayFast.packedGroup 1 0x57005600040028101060200ac00080050202043c2cf82830b5a4fb434c4001833e001c00580030056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39072 : (runProg 6 (evenMask 217) (s39072,get4 s39072 0) p39072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2220 := (m.upC 42 0 [46, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [15] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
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
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h27 h29 h30 h64 h72 h76 h78 h87 h91 h92 h93 h120 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u75 := (R u107 (R u91 (R u76 Z548 76) 91) 107)
  have good : Claims4 f s39072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z1005,(R Z5080 u78 78),Z1005,Z1005⟩,⟨Z1884,Z5772,Z1884,Z1884⟩,⟨(R Z2651 u56 56),(R (R Z7106 u64 64) u128 128),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u72 Z179 72),Z3861,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1146,Z5198,Z1146,Z1146⟩,⟨(R (R Z2072 u8 8) u56 56),Z6020,(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,⟨(R u120 Z2867 120),(R (R Z7322 u16 16) u92 92),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u72 Z390 72),Z4252,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1350,Z5325,Z1350,Z1350⟩,⟨(R u43 Z2247 43),Z6472,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3031 107),(R Z7447 u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z750,Z4587,Z750,Z750⟩,⟨Z1653,Z5483,Z1653,Z1653⟩,⟨(R (R Z2459 u16 16) u64 64),Z6886,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3262 u128 128),(R (R Z7643 u30 30) u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1037 u92 92),(R Z5101 u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1947,Z5802,Z1947,Z1947⟩,⟨Z2674,(R Z7175 u16 16),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z226 65),Z3884,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1163 23),Z5221,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u72 Z2093 72),Z6120,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R u49 Z2902 49),(R (R Z7354 u16 16) u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4318,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u91 (R Z1412 u75 75) 91),Z5380,(R u91 (R Z1412 u75 75) 91),(R u91 (R Z1412 u75 75) 91)⟩,⟨(R u45 Z2309 45),(R Z6594 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7485 u64 64) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u76 Z822 76),Z4646,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1745,Z5508,Z1745,Z1745⟩,⟨(R u113 Z2510 113),(R Z6928 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3372,Z7675,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1098,(R Z5155 u78 78),Z1098,Z1098⟩,⟨Z1986,Z5830,Z1986,Z1986⟩,⟨(R u113 Z2726 113),Z7234,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4158 u78 78),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u72 Z1241 72),Z5275,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2202,(R Z6264 u16 16),Z2202,Z2202⟩,⟨Z2965,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z501 76),Z4432,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1560,Z5403,Z1560,Z1560⟩,⟨(R u109 Z2326 109),(R (R Z6688 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3158,(R (R Z7551 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z920,Z4697,Z920,Z920⟩,⟨Z1784,Z5629,Z1784,Z1784⟩,⟨(R u49 Z2527 49),Z6971,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3462,(R (R Z7732 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3800,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1128,(R Z5173 u78 78),Z1128,Z1128⟩,⟨Z2018,Z5862,Z2018,Z2018⟩,⟨(R u120 Z2775 120),(R Z7293 u16 16),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u72 Z331 72),Z4191,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1311,Z5301,Z1311,Z1311⟩,⟨(R u43 Z2223 43),(R Z6368 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2990,Z7421,Z2990,Z2990⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4562,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 (R u23 Z1587 23) 29),Z5441,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u109 Z2358 109),(R (R Z6805 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3208 u128 128),(R Z7593 u92 92),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z989,(R Z5057 u78 78),Z989,Z989⟩,⟨Z1856,Z5753,Z1856,Z1856⟩,⟨Z2574,Z7024,Z2574,Z2574⟩,⟨Z3550,(R (R (R Z7768 u64 64) u92 92) u128 128),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R (R Z7829 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1009,(R Z5085 u78 78),Z1009,Z1009⟩,⟨Z1888,Z5777,Z1888,Z1888⟩,⟨(R u120 Z2659 120),(R (R Z7117 u64 64) u128 128),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u76 (R u72 Z184 72) 76),Z3868,(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨(R u23 Z1151 23),Z5202,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u120 Z2081 120),Z6048,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z2873 120),(R Z7326 u16 16),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u72 Z394 72),Z4256,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R Z1354 u92 92),Z5344,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2270 107),(R (R Z6492 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R Z7451 u92 92),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨(R Z772 u75 75),Z4610,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R Z1672 u92 92),Z5491,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨Z2483,Z6904,Z2483,Z2483⟩,⟨Z3321,(R Z7648 u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3684,Z35,Z35⟩,⟨(R Z1041 u92 92),(R Z5120 u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1955,Z5810,Z1955,Z1955⟩,⟨(R u49 Z2686 49),Z7189,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4123 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1167 23),Z5240,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6144,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2930 113),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z455 u75 75),Z4331,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z1431,Z5385,Z1431,Z1431⟩,⟨(R u109 Z2313 109),Z6604,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z7500 u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4656,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1756,Z5611,Z1756,Z1756⟩,⟨(R u113 Z2514 113),(R Z6936 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3380,Z7683,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,(R Z5159 u78 78),Z1105,Z1105⟩,⟨Z1990,Z5837,Z1990,Z1990⟩,⟨(R Z2756 u56 56),Z7246,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4168 u78 78),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u120 Z1245 120),Z5282,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2206,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2206,Z2206⟩,⟨Z2975,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u43 Z530 43),Z4449,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5409,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u45 Z2330 45),(R (R Z6708 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7567,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z924,Z4702,Z924,Z924⟩,⟨(R u107 Z1815 107),Z5633,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),Z6979,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3488,(R (R Z7738 u30 30) u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z141,Z3816,Z141,Z141⟩,⟨Z1132,(R Z5178 u78 78),Z1132,Z1132⟩,⟨Z2034,Z5872,Z2034,Z2034⟩,⟨Z2780,(R Z7302 u16 16),Z2780,Z2780⟩⟩,⟨⟨Z344,Z4216,Z344,Z344⟩,⟨Z1321,Z5306,Z1321,Z1321⟩,⟨(R u107 Z2228 107),Z6404,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2994,(R Z7425 u30 30),Z2994,Z2994⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4570,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u91 Z1605 91),Z5466,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6849 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3232 u64 64),(R Z7601 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z993,(R Z5064 u78 78),Z993,Z993⟩,⟨Z1862,Z5758,Z1862,Z1862⟩,⟨(R u113 Z2602 113),(R Z7055 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3570,(R Z7774 u30 30),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R (R Z7845 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1019,(R Z5092 u78 78),Z1019,Z1019⟩,⟨Z1913,Z5782,Z1913,Z1913⟩,⟨Z2664,(R Z7137 u30 30),Z2664,Z2664⟩⟩,⟨⟨Z194,Z3876,Z194,Z194⟩,⟨(R u23 Z1155 23),Z5207,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u120 (R u72 Z2085 72) 120),Z6070,(R u120 (R u72 Z2085 72) 120),(R u120 (R u72 Z2085 72) 120)⟩,⟨(R u120 Z2882 120),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u72 Z398 72),Z4294,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R Z1359 u92 92),Z5350,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2274 107),(R (R Z6532 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3052,(R Z7458 u30 30),Z3052,Z3052⟩⟩,⟨⟨(R u76 (R u72 Z808 72) 76),Z4624,(R u76 (R u72 Z808 72) 76),(R u76 (R u72 Z808 72) 76)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5496,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u49 Z2490 49),(R (R Z6916 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3326,(R Z7654 u30 30),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1078,(R Z5125 u78 78),Z1078,Z1078⟩,⟨Z1965,Z5817,Z1965,Z1965⟩,⟨(R u49 Z2700 49),(R Z7193 u30 30),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z255,(R Z4130 u78 78),Z255,Z255⟩,⟨(R u23 Z1202 23),Z5245,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2155,Z6176,Z2155,Z2155⟩,⟨Z2949,(R (R Z7366 u16 16) u30 30),Z2949,Z2949⟩⟩,⟨⟨Z478,Z4352,Z478,Z478⟩,⟨(R (R u29 Z1487 29) u30 30),Z5391,(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u109 Z2317 109),Z6620,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7507,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4672,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1772,Z5616,Z1772,Z1772⟩,⟨(R u113 Z2518 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3420,(R Z7695 u92 92),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R Z5164 u78 78),Z1114,Z1114⟩,⟨Z1994,Z5845,Z1994,Z1994⟩,⟨(R u120 Z2763 120),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z300,(R Z4180 u78 78),Z300,Z300⟩,⟨(R Z1278 u27 27),Z5287,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u43 Z2214 43),(R Z6312 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2982,Z7405,Z2982,Z2982⟩⟩,⟨⟨(R u76 Z609 76),Z4462,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1572,Z5416,Z1572,Z1572⟩,⟨(R u45 Z2334 45),(R (R Z6730 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3193,Z7573,Z3193,Z3193⟩⟩,⟨⟨Z931,Z4724,Z931,Z931⟩,⟨(R u107 Z1828 107),Z5640,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),(R (R Z6992 u30 30) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3496,(R Z7745 u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3842,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1136,(R Z5184 u78 78),Z1136,Z1136⟩,⟨Z2046,Z5972,Z2046,Z2046⟩,⟨(R u23 Z2807 23),(R Z7309 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u72 Z382 72),Z4230,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R Z1330 u30 30),Z5314,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2235 107),(R (R Z6446 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2998,Z7431,Z2998,Z2998⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4579,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1625,Z5471,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3237,(R (R Z7622 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z997,(R Z5068 u78 78),Z997,Z997⟩,⟨Z1867,Z5762,Z1867,Z1867⟩,⟨(R u113 Z2613 113),Z7075,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3589,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1027,(R Z5096 u78 78),Z1027,Z1027⟩,⟨(R u109 Z1930 109),Z5791,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2670,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z207 1),Z3880,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u23 Z1159 23),Z5216,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u120 Z2089 120),(R (R Z6100 u64 64) u128 128),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u120 Z2889 120),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u72 Z402 72),Z4305,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R (R u91 (R Z1407 u75 75) 91) u92 92),Z5375,(R (R u91 (R Z1407 u75 75) 91) u92 92),(R (R u91 (R Z1407 u75 75) 91) u92 92)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z6552 u92 92),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R Z3075 u64 64),(R (R Z7473 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u72 Z812 72),Z4638,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5501,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2506 113),(R Z6920 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3352,(R Z7658 u30 30),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1093 u93 93),(R Z5150 u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1980,Z5825,Z1980,Z1980⟩,⟨(R u113 Z2718 113),Z7223,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4150 u78 78),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5270,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2178,(R Z6240 u16 16),Z2178,Z2178⟩,⟨Z2959,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u76 Z489 76),Z4364,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R u29 Z1491 29) u30 30),Z5398,(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R u109 Z2322 109),(R (R Z6649 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3137 109),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z904,Z4676,Z904,Z904⟩,⟨Z1779,Z5624,Z1779,Z1779⟩,⟨(R u49 Z2523 49),(R Z6961 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3455,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1124,(R Z5169 u78 78),Z1124,Z1124⟩,⟨Z2006,Z5855,Z2006,Z2006⟩,⟨(R u120 Z2771 120),(R (R Z7277 u64 64) u128 128),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z318,(R Z4186 u78 78),Z318,Z318⟩,⟨(R Z1305 u93 93),Z5292,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 Z2219 43),(R (R Z6348 u64 64) u128 128),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2986,Z7412,Z2986,Z2986⟩⟩,⟨⟨(R (R u76 (R Z615 u75 75) 76) u92 92),Z4554,(R (R u76 (R Z615 u75 75) 76) u92 92),(R (R u76 (R Z615 u75 75) 76) u92 92)⟩,⟨(R u23 Z1580 23),Z5435,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2338 45),(R Z6774 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3204,(R Z7579 u30 30),Z3204,Z3204⟩⟩,⟨⟨(R Z960 u27 27),Z4728,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1847,Z5646,Z1847,Z1847⟩,⟨(R u113 Z2555 113),(R Z7007 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3531,(R Z7754 u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3854,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1142,(R Z5191 u78 78),Z1142,Z1142⟩,⟨Z2050,(R Z5992 u92 92),Z2050,Z2050⟩,⟨(R u120 Z2819 120),(R Z7316 u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u72 Z386 72),Z4242,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1340,Z5320,Z1340,Z1340⟩,⟨Z2242,(R Z6460 u30 30),Z2242,Z2242⟩,⟨(R u43 Z3007 43),Z7440,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z746 u16 16),Z4583,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5476,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2435,(R (R Z6877 u64 64) u128 128),Z2435,Z2435⟩,⟨Z3255,(R (R Z7632 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨Z1001,(R Z5073 u78 78),Z1001,Z1001⟩,⟨Z1876,Z5767,Z1876,Z1876⟩,⟨Z2628,(R Z7086 u30 30),Z2628,Z2628⟩,⟨Z3596,(R Z7788 u30 30),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,Z7820,(R u1 Z4 1)⟩,⟨Z1006,(R Z5081 u78 78),Z1006,Z1006⟩,⟨Z1885,Z5773,Z1885,Z1885⟩,⟨Z2652,(R Z7109 u30 30),Z2652,Z2652⟩⟩,⟨⟨(R u72 Z180 72),Z3862,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1147,Z5199,Z1147,Z1147⟩,⟨Z2076,Z6032,Z2076,Z2076⟩,⟨(R u120 Z2869 120),(R (R Z7323 u16 16) u30 30),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u72 Z391 72),Z4253,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1351,Z5326,Z1351,Z1351⟩,⟨(R u43 Z2248 43),Z6476,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3033 107),(R Z7448 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z753,Z4588,Z753,Z753⟩,⟨Z1654,Z5486,Z1654,Z1654⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6892 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3263,(R Z7644 u92 92),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3680,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,(R Z5117 u78 78),Z1038,Z1038⟩,⟨Z1949,Z5806,Z1949,Z1949⟩,⟨Z2678,(R (R Z7178 u16 16) u92 92),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z227 65),Z3885,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1164 23),Z5237,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u120 (R u72 Z2094 72) 120),Z6124,(R u120 (R u72 Z2094 72) 120),(R u120 (R u72 Z2094 72) 120)⟩,⟨(R u113 Z2921 113),(R (R Z7355 u16 16) u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4320,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1424,Z5381,Z1424,Z1424⟩,⟨(R u45 Z2310 45),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z7487 u64 64) u128 128),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u72 Z823 72),Z4647,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1746,Z5608,Z1746,Z1746⟩,⟨(R u113 Z2511 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3373,(R (R Z7677 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1099,(R Z5156 u78 78),Z1099,Z1099⟩,⟨Z1987,Z5831,Z1987,Z1987⟩,⟨Z2731,Z7236,Z2731,Z2731⟩⟩,⟨⟨(R u72 Z277 72),(R Z4160 u78 78),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u120 Z1242 120),Z5276,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2203,(R Z6280 u16 16),Z2203,Z2203⟩,⟨Z2970,(R Z7388 u16 16),Z2970,Z2970⟩⟩,⟨⟨Z505,Z4438,Z505,Z505⟩,⟨Z1563,Z5405,Z1563,Z1563⟩,⟨(R u109 Z2327 109),Z6692,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3179 u64 64),(R (R Z7556 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z921,Z4698,Z921,Z921⟩,⟨(R u43 Z1789 43),Z5630,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),(R Z6972 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3464,(R (R Z7733 u30 30) u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1129,(R Z5175 u78 78),Z1129,Z1129⟩,⟨Z2020,Z5866,Z2020,Z2020⟩,⟨(R u120 Z2776 120),(R Z7294 u16 16),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u72 Z333 72),Z4194,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1315,Z5302,Z1315,Z1315⟩,⟨(R u43 Z2224 43),Z6372,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2991,(R (R Z7422 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4564,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1588 29),Z5442,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 Z2360 109),(R (R Z6817 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3209,(R (R (R Z7596 u64 64) u92 92) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z990,(R Z5058 u78 78),Z990,Z990⟩,⟨Z1858,Z5754,Z1858,Z1858⟩,⟨Z2575,(R (R Z7026 u64 64) u128 128),Z2575,Z2575⟩,⟨Z3553,(R Z7770 u30 30),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R (R Z7831 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1015,(R Z5086 u78 78),Z1015,Z1015⟩,⟨Z1889,Z5778,Z1889,Z1889⟩,⟨(R u120 Z2660 120),(R Z7119 u30 30),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u76 (R u72 Z185 72) 76),Z3873,(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨(R u23 Z1152 23),Z5203,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u72 Z2082 72),Z6052,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R u120 Z2876 120),(R Z7327 u16 16),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u72 Z395 72),Z4274,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R Z1355 u92 92),Z5345,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2271 107),(R Z6498 u30 30),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3042 107),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z773 u75 75),Z4612,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R Z1673 u92 92) u128 128),Z5492,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R Z2484 u128 128),Z6905,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3322,(R (R (R Z7651 u64 64) u92 92) u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3688,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1042,(R Z5121 u78 78),Z1042,Z1042⟩,⟨Z1956,Z5814,Z1956,Z1956⟩,⟨(R u49 Z2687 49),Z7190,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4124 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1168 23),Z5241,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6148,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2937 113),(R (R Z7362 u16 16) u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z459,Z4332,Z459,Z459⟩,⟨(R (R Z1436 u12 12) u27 27),Z5387,(R (R Z1436 u12 12) u27 27),(R (R Z1436 u12 12) u27 27)⟩,⟨(R u109 Z2314 109),Z6608,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3105,(R Z7502 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4662,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1768,Z5612,Z1768,Z1768⟩,⟨(R u113 Z2515 113),(R Z6937 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3412,(R (R Z7684 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1107,(R Z5160 u78 78),Z1107,Z1107⟩,⟨Z1991,Z5838,Z1991,Z1991⟩,⟨(R Z2757 u56 56),(R (R Z7247 u64 64) u128 128),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4170 u78 78),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u120 (R u72 Z1246 72) 120),Z5283,(R u120 (R u72 Z1246 72) 120),(R u120 (R u72 Z1246 72) 120)⟩,⟨(R u43 Z2210 43),Z6296,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2976,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u76 Z602 76),Z4450,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5410,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u45 Z2331 45),(R (R Z6710 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7568 u92 92),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z926,Z4704,Z926,Z926⟩,⟨(R u107 Z1818 107),Z5635,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),(R (R Z6981 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3489,(R (R Z7739 u30 30) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3817,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1133,(R Z5180 u78 78),Z1133,Z1133⟩,⟨Z2035,(R Z5890 u16 16),Z2035,Z2035⟩,⟨Z2785,(R Z7303 u16 16),Z2785,Z2785⟩⟩,⟨⟨(R Z352 u87 87),Z4220,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1322,Z5310,Z1322,Z1322⟩,⟨(R u107 Z2229 107),Z6420,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2995,Z7428,Z2995,Z2995⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4572,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1608,Z5467,Z1608,Z1608⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6850 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3234 u64 64),(R Z7602 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z994,(R Z5065 u78 78),Z994,Z994⟩,⟨Z1863,Z5759,Z1863,Z1863⟩,⟨(R u113 Z2603 113),Z7068,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3581,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3652,(R (R Z7847 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1021,(R Z5093 u78 78),Z1021,Z1021⟩,⟨(R u109 Z1918 109),Z5786,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2665 120),(R Z7138 u30 30),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u1 Z195 1),Z3877,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1156 23),Z5209,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2086,Z6072,Z2086,Z2086⟩,⟨(R u120 Z2885 120),(R (R Z7334 u16 16) u30 30),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u72 Z399 72),Z4295,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨(R u91 Z1397 91),Z5351,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R Z6534 u30 30) u92 92),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3067,(R Z7459 u30 30),Z3067,Z3067⟩⟩,⟨⟨(R u76 Z809 76),Z4626,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5497,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2495 49),(R Z6917 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3327,(R Z7655 u30 30),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z5126 u78 78),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1975,Z5818,Z1975,Z1975⟩,⟨(R u113 Z2708 113),Z7200,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z267,(R Z4132 u78 78),Z267,Z267⟩,⟨(R u23 Z1203 23),Z5246,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2175,(R Z6198 u30 30),Z2175,Z2175⟩,⟨Z2950,(R (R Z7367 u16 16) u30 30),Z2950,Z2950⟩⟩,⟨⟨(R Z480 u12 12),Z4361,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R (R u29 Z1488 29) u30 30),Z5392,(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u109 Z2319 109),(R (R Z6628 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7511 u64 64) u128 128),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4673,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1774,Z5618,Z1774,Z1774⟩,⟨(R u113 Z2519 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3451,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z87,Z3769,Z87,Z87⟩,⟨(R Z1121 u30 30),(R Z5165 u78 78),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1995,Z5846,Z1995,Z1995⟩,⟨(R u120 Z2764 120),(R Z7257 u30 30),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u23 Z314 23),(R Z4182 u78 78),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u91 Z1283 91),Z5289,(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u43 Z2216 43),Z6320,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2983,Z7406,Z2983,Z2983⟩⟩,⟨⟨(R (R u76 (R Z612 u75 75) 76) u92 92),Z4464,(R (R u76 (R Z612 u75 75) 76) u92 92),(R (R u76 (R Z612 u75 75) 76) u92 92)⟩,⟨(R u29 (R u23 Z1574 23) 29),Z5417,(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u45 Z2335 45),(R (R Z6747 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3201,Z7574,Z3201,Z3201⟩⟩,⟨⟨Z932,Z4725,Z932,Z932⟩,⟨(R u107 Z1830 107),Z5642,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2552 113),(R Z6997 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3498,(R (R (R Z7747 u64 64) u92 92) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3847,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1137,(R Z5185 u78 78),Z1137,Z1137⟩,⟨Z2047,Z5976,Z2047,Z2047⟩,⟨(R u120 Z2815 120),(R (R Z7310 u16 16) u92 92),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u72 Z383 72),Z4232,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R Z1333 u30 30),Z5317,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 Z2236 107),(R (R Z6448 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2999,Z7432,Z2999,Z2999⟩⟩,⟨⟨(R Z696 u30 30),Z4580,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1630,Z5472,Z1630,Z1630⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6862 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3248,Z7628,Z3248,Z3248⟩⟩,⟨⟨Z998,(R Z5070 u78 78),Z998,Z998⟩,⟨Z1869,Z5763,Z1869,Z1869⟩,⟨(R u113 Z2614 113),Z7076,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3591,(R Z7782 u30 30),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3665,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1028,(R Z5097 u78 78),Z1028,Z1028⟩,⟨(R u109 Z1931 109),Z5793,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2671 120),Z7153,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u1 Z213 1),Z3881,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u23 Z1160 23),Z5217,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u72 Z2090 72),(R Z6108 u16 16),(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨(R (R u120 Z2890 120) u128 128),(R (R Z7344 u16 16) u30 30),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R u72 Z403 72),Z4306,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨(R (R u91 (R Z1409 u75 75) 91) u92 92),Z5376,(R (R u91 (R Z1409 u75 75) 91) u92 92),(R (R u91 (R Z1409 u75 75) 91) u92 92)⟩,⟨(R u45 Z2299 45),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3077 u64 64),Z7480,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z813,Z4640,Z813,Z813⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5502,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3353,(R (R (R Z7659 u30 30) u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5151 u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1981,Z5826,Z1981,Z1981⟩,⟨(R u113 Z2719 113),Z7225,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z271 u8 8),(R Z4152 u78 78),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1238,Z5271,Z1238,Z1238⟩,⟨Z2180,(R Z6244 u16 16),Z2180,Z2180⟩,⟨Z2960,(R Z7377 u16 16),Z2960,Z2960⟩⟩,⟨⟨Z495,Z4366,Z495,Z495⟩,⟨(R u29 Z1492 29),Z5400,(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u109 Z2323 109),Z6656,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3139 109),(R Z7531 u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z906,Z4684,Z906,Z906⟩,⟨Z1780,Z5625,Z1780,Z1780⟩,⟨(R u49 Z2524 49),(R Z6962 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,(R (R Z7711 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1125,(R Z5170 u78 78),Z1125,Z1125⟩,⟨Z2008,Z5856,Z2008,Z2008⟩,⟨(R u120 Z2772 120),Z7288,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u23 Z320 23),(R Z4187 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1307,Z5295,Z1307,Z1307⟩,⟨(R u43 Z2220 43),Z6352,(R u43 Z2220 43),(R u43 Z2220 43)⟩,⟨Z2987,(R Z7413 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R (R u76 (R Z616 u75 75) 76) u92 92),Z4556,(R (R u76 (R Z616 u75 75) 76) u92 92),(R (R u76 (R Z616 u75 75) 76) u92 92)⟩,⟨(R u23 Z1581 23),Z5437,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 Z2339 45),(R Z6775 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3205 u128 128),Z7584,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u91 Z970 91),Z4730,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1849,Z5650,Z1849,Z1849⟩,⟨(R u113 Z2556 113),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3540,(R Z7760 u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3858,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1143,(R Z5192 u78 78),Z1143,Z1143⟩,⟨Z2051,(R Z5996 u30 30),Z2051,Z2051⟩,⟨(R u120 Z2821 120),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u72 Z387 72),Z4244,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨Z1341,Z5321,Z1341,Z1341⟩,⟨(R u43 Z2243 43),Z6464,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3011 43),Z7442,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z747 u16 16),Z4584,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5478,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R Z2456 u64 64),(R (R Z6880 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3258 u128 128),(R Z7634 u30 30),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1002,(R Z5075 u78 78),Z1002,Z1002⟩,⟨Z1877,Z5768,Z1877,Z1877⟩,⟨Z2637,(R (R Z7094 u64 64) u128 128),Z2637,Z2637⟩,⟨Z3613,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3619,(R (R Z7822 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z1007,(R Z5082 u78 78),Z1007,Z1007⟩,⟨Z1886,Z5774,Z1886,Z1886⟩,⟨(R Z2653 u56 56),Z7112,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u76 Z181 76),Z3863,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u23 Z1149 23),Z5200,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u120 Z2078 120),Z6034,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z2870 120),(R Z7324 u16 16),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u72 Z392 72),Z4254,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1352,Z5342,Z1352,Z1352⟩,⟨(R u43 Z2250 43),Z6480,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 (R u91 Z3035 91) 107),(R Z7449 u92 92),(R u107 (R u91 Z3035 91) 107),(R u107 (R u91 Z3035 91) 107)⟩⟩,⟨⟨Z758,Z4596,Z758,Z758⟩,⟨Z1659,Z5487,Z1659,Z1659⟩,⟨Z2479,Z6896,Z2479,Z2479⟩,⟨Z3317,(R Z7646 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3682,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1039 u92 92),(R Z5118 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1950,Z5808,Z1950,Z1950⟩,⟨Z2681,(R (R Z7179 u16 16) u30 30),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z231 65),Z3886,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1165 23),Z5238,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u120 (R u72 Z2095 72) 120),(R Z6136 u30 30),(R u120 (R u72 Z2095 72) 120),(R u120 (R u72 Z2095 72) 120)⟩,⟨(R u113 Z2924 113),(R (R Z7358 u16 16) u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4329,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1426,Z5382,Z1426,Z1426⟩,⟨(R u45 Z2311 45),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3102 u92 92),(R (R Z7488 u64 64) u128 128),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4648,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1754,Z5609,Z1754,Z1754⟩,⟨(R u113 Z2512 113),Z6933,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3375,Z7679,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1101,(R Z5157 u78 78),Z1101,Z1101⟩,⟨Z1988,Z5835,Z1988,Z1988⟩,⟨Z2734,(R (R Z7237 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z283,(R Z4164 u78 78),Z283,Z283⟩,⟨(R u120 (R u72 Z1243 72) 120),Z5279,(R u120 (R u72 Z1243 72) 120),(R u120 (R u72 Z1243 72) 120)⟩,⟨Z2204,(R Z6284 u16 16),Z2204,Z2204⟩,⟨Z2971,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨(R Z510 u78 78),Z4440,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1566 u78 78) u93 93),Z5406,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u109 Z2328 109),Z6694,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7560 u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z922,Z4699,Z922,Z922⟩,⟨(R u43 Z1792 43),Z5631,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2529 49),(R Z6973 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3465,(R (R Z7734 u30 30) u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3811,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1130,(R Z5176 u78 78),Z1130,Z1130⟩,⟨Z2021,Z5867,Z2021,Z2021⟩,⟨Z2777,(R Z7295 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R u72 Z335 72),Z4196,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1316,Z5304,Z1316,Z1316⟩,⟨(R u107 Z2226 107),Z6388,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2992,Z7423,Z2992,Z2992⟩⟩,⟨⟨(R u109 Z657 109),Z4566,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u23 Z1592 23),Z5464,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2361 109),(R (R Z6828 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3210 u128 128),(R Z7597 u30 30),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z991,(R Z5060 u78 78),Z991,Z991⟩,⟨Z1859,Z5755,Z1859,Z1859⟩,⟨(R u49 Z2576 49),(R (R Z7033 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3560,(R Z7772 u30 30),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R (R Z7832 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1016,(R Z5087 u78 78),Z1016,Z1016⟩,⟨Z1890,Z5780,Z1890,Z1890⟩,⟨(R u120 Z2661 120),(R (R Z7128 u30 30) u92 92),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u72 Z186 72),Z3874,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u23 Z1153 23),Z5205,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u120 Z2083 120),Z6056,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 Z2878 120),(R Z7328 u16 16),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u72 Z396 72),Z4292,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R Z1356 u92 92),Z5347,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6506,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R Z7453 u30 30),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨(R Z775 u75 75),Z4616,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5493,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R Z2485 u128 128),Z6913,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3324,(R Z7652 u30 30),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3691,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 (R u23 Z1044 23) 29),(R Z5122 u78 78),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1959,Z5815,Z1959,Z1959⟩,⟨(R u49 Z2688 49),Z7191,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z244,(R Z4126 u78 78),Z244,Z244⟩,⟨(R u23 Z1172 23),Z5242,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6160,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2942,(R (R Z7363 u16 16) u30 30),Z2942,Z2942⟩⟩,⟨⟨Z466,Z4340,Z466,Z466⟩,⟨(R (R Z1437 u12 12) u27 27),Z5389,(R (R Z1437 u12 12) u27 27),(R (R Z1437 u12 12) u27 27)⟩,⟨(R u109 Z2315 109),Z6612,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3108 45),(R Z7503 u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4664,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1769,Z5614,Z1769,Z1769⟩,⟨(R u113 Z2516 113),Z6942,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3417,(R (R Z7686 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,(R Z5162 u78 78),Z1108,Z1108⟩,⟨Z1992,Z5840,Z1992,Z1992⟩,⟨Z2759,(R (R Z7248 u30 30) u92 92),Z2759,Z2759⟩⟩,⟨⟨Z292,(R Z4172 u78 78),Z292,Z292⟩,⟨(R u120 (R u72 Z1247 72) 120),Z5284,(R u120 (R u72 Z1247 72) 120),(R u120 (R u72 Z1247 72) 120)⟩,⟨(R u43 Z2212 43),Z6300,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2978,Z7399,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z604 76),Z4451,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R (R Z1570 u78 78) u93 93),Z5411,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u45 Z2332 45),(R (R Z6712 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3189,(R Z7569 u30 30),Z3189,Z3189⟩⟩,⟨⟨Z927,Z4706,Z927,Z927⟩,⟨(R u107 Z1819 107),Z5637,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),Z6988,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3491,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3823,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1134,(R Z5181 u78 78),Z1134,Z1134⟩,⟨Z2043,Z5956,Z2043,Z2043⟩,⟨Z2787,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z380 72),Z4224,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1323,Z5311,Z1323,Z1323⟩,⟨(R u107 Z2232 107),Z6436,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2996,Z7429,Z2996,Z2996⟩⟩,⟨⟨(R Z693 u16 16),Z4577,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u91 Z1617 91),Z5468,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6851 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3235 u64 64),(R Z7603 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z995,(R Z5066 u78 78),Z995,Z995⟩,⟨Z1864,Z5760,Z1864,Z1864⟩,⟨(R u113 Z2604 113),(R Z7073 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3582,(R Z7776 u30 30),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3653,(R (R Z7850 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1022,(R Z5094 u78 78),Z1022,Z1022⟩,⟨(R u109 Z1924 109),Z5787,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2666 120),(R Z7140 u30 30),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u1 Z200 1),Z3878,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1157 23),Z5212,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u120 Z2087 120),Z6092,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z7335 u16 16),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u72 Z400 72),Z4296,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨(R u91 Z1401 91),Z5373,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u107 Z2276 107),(R Z6538 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3073 u64 64),(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u76 Z810 76),Z4628,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5498,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2496 49),(R Z6918 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3328,(R Z7656 u30 30),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3710,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z5148 u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1976,Z5820,Z1976,Z1976⟩,⟨(R u113 Z2712 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4138 u78 78),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u23 Z1206 23),Z5268,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2176,Z6206,Z2176,Z2176⟩,⟨Z2952,(R (R Z7368 u16 16) u30 30),Z2952,Z2952⟩⟩,⟨⟨(R Z483 u12 12),Z4362,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R u29 Z1489 29) u30 30),Z5394,(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u109 Z2320 109),Z6632,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7525 u92 92),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z883,Z4674,Z883,Z883⟩,⟨Z1775,Z5619,Z1775,Z1775⟩,⟨(R u113 Z2521 113),Z6959,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3452,(R Z7697 u30 30),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3773,Z88,Z88⟩,⟨Z1122,(R Z5166 u78 78),Z1122,Z1122⟩,⟨Z1996,Z5850,Z1996,Z1996⟩,⟨Z2769,(R Z7263 u30 30),Z2769,Z2769⟩⟩,⟨⟨Z315,(R Z4184 u78 78),Z315,Z315⟩,⟨(R u91 Z1284 91),Z5290,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u43 Z2217 43),Z6332,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2984,(R (R Z7410 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u76 (R Z613 u75 75) 76),Z4466,(R u76 (R Z613 u75 75) 76),(R u76 (R Z613 u75 75) 76)⟩,⟨(R u29 Z1575 29),Z5433,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u45 Z2336 45),(R Z6766 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3202,Z7576,Z3202,Z3202⟩⟩,⟨⟨Z933,Z4726,Z933,Z933⟩,⟨Z1833,Z5644,Z1833,Z1833⟩,⟨(R u113 Z2553 113),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3501,(R Z7748 u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z3848,(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1138,(R Z5186 u78 78),Z1138,Z1138⟩,⟨Z2048,Z5980,Z2048,Z2048⟩,⟨(R u120 Z2816 120),(R (R Z7311 u16 16) u30 30),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u72 Z384 72),Z4234,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1338,Z5318,Z1338,Z1338⟩,⟨(R u107 Z2238 107),Z6452,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3002 43),(R (R Z7433 u64 64) u128 128),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4581,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5473,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6868 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3250,(R (R Z7629 u64 64) u128 128),Z3250,Z3250⟩⟩,⟨⟨Z999,(R Z5071 u78 78),Z999,Z999⟩,⟨Z1870,Z5765,Z1870,Z1870⟩,⟨(R u113 Z2616 113),Z7077,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3593,(R Z7784 u30 30),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3668,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1031,(R Z5099 u78 78),Z1031,Z1031⟩,⟨Z1939,Z5795,Z1939,Z1939⟩,⟨(R u120 Z2672 120),(R (R Z7169 u64 64) u128 128),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3882,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1161 23),Z5219,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u120 (R u72 Z2091 72) 120),Z6112,(R u120 (R u72 Z2091 72) 120),(R u120 (R u72 Z2091 72) 120)⟩,⟨(R (R u120 Z2891 120) u128 128),(R (R (R Z7352 u16 16) u64 64) u128 128),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R u72 Z404 72),Z4307,(R u72 Z404 72),(R u72 Z404 72)⟩,⟨(R (R u91 (R Z1410 u75 75) 91) u92 92),Z5377,(R (R u91 (R Z1410 u75 75) 91) u92 92),(R (R u91 (R Z1410 u75 75) 91) u92 92)⟩,⟨(R u45 Z2300 45),(R Z6570 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3078 u64 64),(R (R Z7482 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u76 (R u72 Z820 72) 76),Z4644,(R u76 (R u72 Z820 72) 76),(R u76 (R u72 Z820 72) 76)⟩,⟨Z1731,Z5506,Z1731,Z1731⟩,⟨(R u113 Z2508 113),(R Z6925 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3357,(R (R Z7666 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,(R Z5152 u78 78),Z1095,Z1095⟩,⟨Z1982,Z5827,Z1982,Z1982⟩,⟨(R u113 Z2720 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z272,(R Z4154 u78 78),Z272,Z272⟩,⟨(R u72 Z1239 72),Z5272,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2198,(R Z6248 u16 16),Z2198,Z2198⟩,⟨Z2962,(R Z7379 u16 16),Z2962,Z2962⟩⟩,⟨⟨(R u76 Z499 76),Z4368,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1556,Z5401,Z1556,Z1556⟩,⟨(R u109 Z2324 109),Z6664,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3143 109),(R Z7536 u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z907,Z4688,Z907,Z907⟩,⟨Z1781,Z5626,Z1781,Z1781⟩,⟨(R u49 Z2525 49),Z6967,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3458,(R (R Z7726 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3795,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1126,(R Z5171 u78 78),Z1126,Z1126⟩,⟨Z2012,Z5860,Z2012,Z2012⟩,⟨(R u120 Z2773 120),(R (R Z7289 u64 64) u128 128),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4188 u78 78),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1309,Z5298,Z1309,Z1309⟩,⟨(R u43 Z2221 43),Z6356,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2988,(R Z7414 u30 30),Z2988,Z2988⟩⟩,⟨⟨Z618,Z4558,Z618,Z618⟩,⟨Z1582,Z5438,Z1582,Z1582⟩,⟨(R u109 Z2356 109),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3206 u128 128),(R (R Z7587 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u91 Z971 91),Z4731,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1850,Z5651,Z1850,Z1850⟩,⟨(R u113 Z2557 113),Z7019,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3546,(R (R (R Z7762 u64 64) u92 92) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z177,Z3859,Z177,Z177⟩,⟨Z1144,Z5193,Z1144,Z1144⟩,⟨Z2054,Z6000,Z2054,Z2054⟩,⟨Z2827,(R Z7320 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u72 Z388 72),Z4246,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1342,Z5322,Z1342,Z1342⟩,⟨(R u43 Z2244 43),Z6466,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3016 43),(R (R Z7443 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z748 u16 16),Z4585,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5479,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2457 u16 16),(R (R Z6882 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3260 u128 128),Z7639,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1003,(R Z5078 u78 78),Z1003,Z1003⟩,⟨Z1879,Z5769,Z1879,Z1879⟩,⟨Z2648,(R Z7098 u30 30),Z2648,Z2648⟩,⟨Z3614,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R (R Z7826 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z1008,(R Z5083 u78 78),Z1008,Z1008⟩,⟨Z1887,Z5776,Z1887,Z1887⟩,⟨(R Z2654 u56 56),Z7113,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u76 Z182 76),Z3866,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u23 Z1150 23),Z5201,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u72 Z2079 72),(R Z6040 u16 16),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨(R u120 Z2872 120),(R Z7325 u16 16),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u72 Z393 72),Z4255,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1353,Z5343,Z1353,Z1353⟩,⟨(R u107 Z2269 107),Z6484,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3037 107),(R Z7450 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z764,Z4604,Z764,Z764⟩,⟨Z1665,Z5489,Z1665,Z1665⟩,⟨(R Z2482 u128 128),Z6902,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3319,(R Z7647 u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3683,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1040 u92 92),(R Z5119 u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1953,Z5809,Z1953,Z1953⟩,⟨(R u49 Z2682 49),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4121 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1166 23),Z5239,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6140,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2928 113),(R (R Z7360 u16 16) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4330,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1428,Z5383,Z1428,Z1428⟩,⟨(R u45 Z2312 45),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7492 u30 30),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4652,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,Z5610,Z1755,Z1755⟩,⟨(R u113 Z2513 113),Z6934,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3378,(R (R Z7681 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1102,(R Z5158 u78 78),Z1102,Z1102⟩,⟨Z1989,Z5836,Z1989,Z1989⟩,⟨Z2754,(R Z7238 u92 92),Z2754,Z2754⟩⟩,⟨⟨(R u72 Z285 72),(R Z4166 u78 78),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u72 Z1244 72),Z5280,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2205,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2205,Z2205⟩,⟨Z2973,(R Z7393 u16 16),Z2973,Z2973⟩⟩,⟨⟨(R u43 Z525 43),Z4444,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1567 u93 93),Z5407,(R Z1567 u93 93),(R Z1567 u93 93)⟩,⟨Z2329,(R (R Z6700 u64 64) u128 128),Z2329,Z2329⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7563 u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z923,Z4700,Z923,Z923⟩,⟨(R u43 Z1793 43),Z5632,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2530 49),Z6978,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3467,(R (R Z7737 u30 30) u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3813,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1131,(R Z5177 u78 78),Z1131,Z1131⟩,⟨Z2022,Z5868,Z2022,Z2022⟩,⟨Z2778,(R (R Z7298 u16 16) u30 30),Z2778,Z2778⟩⟩,⟨⟨Z341,Z4214,Z341,Z341⟩,⟨Z1317,Z5305,Z1317,Z1317⟩,⟨(R u107 Z2227 107),(R (R Z6400 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2993,(R Z7424 u92 92),Z2993,Z2993⟩⟩,⟨⟨(R u109 Z659 109),Z4568,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u91 Z1604 91),Z5465,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u109 Z2363 109),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3211,(R Z7599 u30 30),Z3211,Z3211⟩⟩,⟨⟨Z992,(R Z5063 u78 78),Z992,Z992⟩,⟨Z1861,Z5756,Z1861,Z1861⟩,⟨(R u49 Z2579 49),(R (R Z7036 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3561,(R Z7773 u30 30),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R (R Z7839 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1018,(R Z5089 u78 78),Z1018,Z1018⟩,⟨(R u45 Z1892 45),Z5781,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2662,(R Z7132 u92 92),Z2662,Z2662⟩⟩,⟨⟨(R u76 Z187 76),Z3875,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u23 Z1154 23),Z5206,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u72 Z2084 72),Z6058,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R u120 Z2879 120),(R Z7330 u16 16),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u72 Z397 72),Z4293,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R Z1357 u92 92),Z5349,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2273 107),Z6518,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R Z7457 u30 30),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨(R Z776 u75 75),Z4620,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5494,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R Z2486 u128 128),Z6915,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3325,(R Z7653 u30 30),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3694,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 (R u23 Z1057 23) 29),(R Z5124 u78 78),(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨Z1962,Z5816,Z1962,Z1962⟩,⟨(R u49 Z2692 49),(R Z7192 u92 92),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z247,(R Z4128 u78 78),Z247,Z247⟩,⟨Z1201,Z5244,Z1201,Z1201⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6168 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2946,(R (R Z7365 u16 16) u30 30),Z2946,Z2946⟩⟩,⟨⟨Z477,Z4350,Z477,Z477⟩,⟨(R u29 Z1477 29),Z5390,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),Z6616,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7506,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4668,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1771,Z5615,Z1771,Z1771⟩,⟨(R u113 Z2517 113),Z6944,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3418,(R (R Z7687 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1111,(R Z5163 u78 78),Z1111,Z1111⟩,⟨Z1993,Z5844,Z1993,Z1993⟩,⟨(R u120 Z2762 120),(R Z7255 u92 92),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4178 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1254,Z5286,Z1254,Z1254⟩,⟨(R u43 Z2213 43),Z6304,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2979,(R Z7401 u92 92),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z606 76),Z4452,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R Z1571 u78 78),Z5415,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 Z2333 45),(R Z6715 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3191,Z7572,Z3191,Z3191⟩⟩,⟨⟨Z930,Z4708,Z930,Z930⟩,⟨(R u107 Z1827 107),Z5638,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3495,(R Z7744 u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3830,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1135,(R Z5182 u78 78),Z1135,Z1135⟩,⟨Z2044,Z5960,Z2044,Z2044⟩,⟨(R u23 Z2802 23),(R Z7307 u16 16),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u72 Z381 72),Z4228,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1327,Z5312,Z1327,Z1327⟩,⟨(R u107 Z2233 107),Z6440,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2997,Z7430,Z2997,Z2997⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4578,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R Z1622 u87 87) u93 93),Z5470,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6854 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3236 u64 64),(R (R (R Z7604 u30 30) u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z996,(R Z5067 u78 78),Z996,Z996⟩,⟨Z1866,Z5761,Z1866,Z1866⟩,⟨(R u113 Z2605 113),Z7074,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3586,(R Z7777 u30 30),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3654,(R (R Z7851 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1025,(R Z5095 u78 78),Z1025,Z1025⟩,⟨(R u109 Z1925 109),Z5788,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2667 120),(R Z7142 u30 30),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u1 Z201 1),Z3879,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u23 Z1158 23),Z5213,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u72 Z2088 72),Z6094,(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨(R (R u120 Z2888 120) u128 128),(R Z7339 u16 16),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R u72 Z401 72),Z4302,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u91 Z1404 91),Z5374,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z6540 u92 92),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R Z3074 u64 64),(R (R Z7467 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u72 Z811 72),Z4632,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5500,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2505 49),(R Z6919 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3351,(R Z7657 u30 30),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1091 u87 87),(R Z5149 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1979,Z5823,Z1979,Z1979⟩,⟨(R u113 Z2714 113),Z7215,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4140 u78 78),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1212,Z5269,Z1212,Z1212⟩,⟨Z2177,Z6218,Z2177,Z2177⟩,⟨Z2958,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u76 Z488 76),Z4363,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R u29 Z1490 29) u30 30),Z5396,(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u109 Z2321 109),Z6646,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3134 109),(R Z7526 u92 92),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z894,Z4675,Z894,Z894⟩,⟨Z1778,Z5620,Z1778,Z1778⟩,⟨Z2522,Z6960,Z2522,Z2522⟩,⟨Z3454,(R Z7702 u30 30),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3774,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1123,(R Z5167 u78 78),Z1123,Z1123⟩,⟨Z2000,Z5854,Z2000,Z2000⟩,⟨Z2770,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R u23 Z317 23),(R Z4185 u78 78),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1290,Z5291,Z1290,Z1290⟩,⟨(R u43 Z2218 43),Z6340,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2985,Z7411,Z2985,Z2985⟩⟩,⟨⟨(R (R u76 (R Z614 u75 75) 76) u92 92),Z4468,(R (R u76 (R Z614 u75 75) 76) u92 92),(R (R u76 (R Z614 u75 75) 76) u92 92)⟩,⟨(R u29 Z1576 29),Z5434,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u45 Z2337 45),(R (R Z6770 u16 16) u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3203,(R (R Z7577 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨Z934,Z4727,Z934,Z934⟩,⟨Z1837,Z5645,Z1837,Z1837⟩,⟨(R u113 Z2554 113),(R Z7005 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3512,(R (R (R Z7753 u64 64) u92 92) u128 128),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3849,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1140,(R Z5190 u78 78),Z1140,Z1140⟩,⟨Z2049,Z5984,Z2049,Z2049⟩,⟨(R u120 Z2818 120),(R Z7315 u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u72 Z385 72),Z4236,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1339,Z5319,Z1339,Z1339⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z6456 u92 92),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R u43 Z3005 43),(R Z7434 u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z724,Z4582,Z724,Z724⟩,⟨(R (R Z1647 u30 30) u64 64),Z5475,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6873 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3252,(R (R Z7631 u64 64) u128 128),Z3252,Z3252⟩⟩,⟨⟨Z1000,(R Z5072 u78 78),Z1000,Z1000⟩,⟨Z1875,Z5766,Z1875,Z1875⟩,⟨(R u113 Z2617 113),(R (R Z7081 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3595,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3672,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1036 u92 92),(R Z5100 u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1943,Z5797,Z1943,Z1943⟩,⟨(R u120 Z2673 120),(R (R Z7171 u64 64) u128 128),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u65 Z225 65),Z3883,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1162 23),Z5220,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u120 Z2092 120),Z6116,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R (R u120 Z2892 120) u128 128),(R (R (R Z7353 u16 16) u30 30) u92 92),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R u72 Z405 72),Z4308,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨(R (R u91 (R Z1411 u75 75) 91) u92 92),Z5379,(R (R u91 (R Z1411 u75 75) 91) u92 92),(R (R u91 (R Z1411 u75 75) 91) u92 92)⟩,⟨(R u45 Z2301 45),(R Z6592 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3099 u128 128),Z7484,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u76 (R u72 Z821 72) 76),Z4645,(R u76 (R u72 Z821 72) 76),(R u76 (R u72 Z821 72) 76)⟩,⟨Z1742,Z5507,Z1742,Z1742⟩,⟨(R u113 Z2509 113),(R Z6927 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3359,(R (R Z7672 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1096,(R Z5154 u78 78),Z1096,Z1096⟩,⟨Z1985,Z5829,Z1985,Z1985⟩,⟨(R u113 Z2725 113),(R Z7229 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z273 u8 8),(R Z4156 u78 78),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u120 Z1240 120),Z5274,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2201,(R (R Z6260 u16 16) u30 30),Z2201,Z2201⟩,⟨Z2963,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R u76 Z500 76),Z4430,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1558,Z5402,Z1558,Z1558⟩,⟨(R u109 Z2325 109),(R (R Z6669 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3145 109),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z908,Z4692,Z908,Z908⟩,⟨Z1782,Z5627,Z1782,Z1782⟩,⟨(R u49 Z2526 49),(R (R Z6970 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3460,(R (R Z7729 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1127,(R Z5172 u78 78),Z1127,Z1127⟩,⟨Z2017,Z5861,Z2017,Z2017⟩,⟨(R u120 Z2774 120),(R (R Z7292 u64 64) u128 128),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u72 Z330 72),Z4189,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1310,Z5300,Z1310,Z1310⟩,⟨(R u43 Z2222 43),(R Z6364 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2989,Z7419,Z2989,Z2989⟩⟩,⟨⟨(R u45 Z622 45),Z4560,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u29 (R u23 Z1586 23) 29),Z5440,(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u109 Z2357 109),(R (R Z6792 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3207 u128 128),(R (R Z7588 u30 30) u92 92),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z985 u87 87),Z4732,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1853,Z5652,Z1853,Z1853⟩,⟨(R u113 Z2558 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3547,(R (R (R Z7765 u64 64) u92 92) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z3860,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨Z1145,Z5195,Z1145,Z1145⟩,⟨Z2060,Z6016,Z2060,Z2060⟩,⟨(R Z2839 u87 87),(R Z7321 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u72 Z389 72),Z4248,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1343,Z5324,Z1343,Z1343⟩,⟨(R u43 Z2245 43),Z6468,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3028 107),(R (R Z7444 u30 30) u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z749 u16 16),Z4586,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5480,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6883 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3261 u128 128),(R (R Z7642 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1004,(R Z5079 u78 78),Z1004,Z1004⟩,⟨Z1882,Z5771,Z1882,Z1882⟩,⟨(R Z2650 u56 56),Z7104,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3615,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39072 ok39072)
