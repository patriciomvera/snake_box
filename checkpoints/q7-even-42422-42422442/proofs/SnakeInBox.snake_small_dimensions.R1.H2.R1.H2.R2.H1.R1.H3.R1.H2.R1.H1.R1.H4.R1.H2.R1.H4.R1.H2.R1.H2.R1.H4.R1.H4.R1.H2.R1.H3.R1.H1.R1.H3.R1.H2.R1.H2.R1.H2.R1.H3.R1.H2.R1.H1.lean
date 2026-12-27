import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s37174 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440961) (lf 1044938479589195826) (lf 90117)) (node (lf 319523) (lf 918813493921284112) (lf 319523) (lf 319523)) (node (lf 13893165191) (lf 927851479636181044) (lf 13893165191) (lf 13893165191)) (node (lf 1990851) (lf 7674638246268285353998) (lf 1990851) (lf 1990851))) (node (node (lf 9731907717) (lf 3408249) (lf 9731907717) (lf 9731907717)) (node (lf 103915460059301) (lf 6862900447727854010392) (lf 103915460059301) (lf 103915460059301)) (node (lf 8117504253868195217548) (lf 140751649472524) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315497005) (lf 96768029491236) (lf 7315497005) (lf 7315497005))) (node (node (lf 13892706443) (lf 105557411520540) (lf 13892706443) (lf 13892706443)) (node (lf 31339638464533) (lf 837764092583575580) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 846753704886501384) (lf 1744981) (lf 1744981)) (node (lf 2023655) (lf 134155988795496) (lf 2023655) (lf 2023655))) (node (node (lf 2080579607) (lf 954865381221621818) (lf 2080579607) (lf 2080579607)) (node (lf 12953575583) (lf 8264979101420431556638) (lf 12953575583) (lf 12953575583)) (node (lf 1007643) (lf 6789140486433576091660) (lf 1007643) (lf 1007643)) (node (lf 3293449) (lf 8707655929791062081578) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3244363) (lf 1153035866164822072) (lf 1597587)) (node (lf 1324114368157466630) (lf 7379472327789397770256) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 128107132035269) (lf 7600923351756606799930) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 12617678868) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624254603) (lf 3383707) (lf 13624254603) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 9371720692151699734552) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125297862) (lf 15838576723) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718443) (lf 114360618450986) (lf 17114718443) (lf 17114718443))) (node (node (lf 44533509398537) (lf 878304192522305566) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737953542169) (lf 864793387331960860) (lf 35737953542169) (lf 35737953542169)) (node (lf 974937) (lf 846766899026231304) (lf 974937) (lf 974937)) (node (lf 17114816747) (lf 846773497975144484) (lf 17114816747) (lf 17114816747))) (node (node (lf 10330428896601853558792) (lf 1144019869408149568) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738356228145) (lf 8265096195010743402526) (lf 35738356228145) (lf 35738356228145)) (node (lf 6510321749) (lf 8707628891700623392780) (lf 6510321749) (lf 6510321749)) (node (lf 3408153) (lf 7674728333653995716650) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221568645) (lf 3490133) (lf 1044949475376562256) (lf 13221568645)) (node (lf 127555698196616) (lf 9371783738148436525072) (lf 127555698196616) (lf 127555698196616)) (node (lf 15772262603) (lf 8265042170506912530496) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 1153014973027663892) (lf 16040911047) (lf 16040911047))) (node (node (lf 80999653353768227677749252) (lf 954870333050617872) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130854635831466) (lf 7379562404179991855128) (lf 130854635831466) (lf 130854635831466)) (node (lf 53331750395977) (lf 1098994319367241776) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657385143260282928) (lf 12617924658) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 936845489248256136) (lf 102258474123299) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 105016045559963) (lf 1008916274136809500) (lf 105016045559963) (lf 105016045559963)) (node (lf 1728663) (lf 140750105935880) (lf 1728663) (lf 1728663)) (node (lf 115457101795695841518534718) (lf 1044938478649671716) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1269787) (lf 954876381639639118) (lf 1269787) (lf 1269787)) (node (lf 1153027620231151792) (lf 7527136367765052981292) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 778271) (lf 8707691942095406694412) (lf 778271) (lf 778271)) (node (lf 3522847) (lf 8560118009296671146032) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355786375) (lf 3539297) (lf 9002947964452679057476) (lf 13355786375)) (node (lf 8633913990596238000266) (lf 8265096187314162008080) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100344827939109294114897932) (lf 8265069198701746569292) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846266603) (lf 882808890990297108) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171471) (lf 918841536568459288) (lf 1171471) (lf 1171471)) (node (lf 12953460909) (lf 8265069170114444247064) (lf 12953460909) (lf 12953460909)) (node (lf 123709085556937) (lf 17181597884) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852433461) (lf 15973449838) (lf 7852433461) (lf 7852433461))) (node (node (lf 29139004465157) (lf 116553870237748) (lf 29139004465157) (lf 29139004465157)) (node (lf 105565801365676) (lf 7527046288075924013086) (lf 105565801365676) (lf 105565801365676)) (node (lf 5973286937) (lf 9395552268) (lf 5973286937) (lf 5973286937)) (node (lf 141304291655872) (lf 103365904564262) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1279072873654468628) (lf 6346364587667236257808) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 117111747322053) (lf 9371900847131911159852) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564942032) (lf 1153049057351761932) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178801) (lf 8781587024572645507120) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 9003074055346641010738) (lf 1138821)) (node (lf 1400995) (lf 1143993478645252112) (lf 1400995) (lf 1400995)) (node (lf 44535120437257) (lf 927853678659469364) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 1044938477173276686) (lf 1876069) (lf 1876069))) (node (node (lf 110511187435657) (lf 3506553) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304812884139) (lf 7600770210677578252312) (lf 130304812884139) (lf 130304812884139)) (node (lf 8707854109071898083468) (lf 116011094409236) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307833233580) (lf 107763145932836) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 13892837519) (lf 109962102112284) (lf 13892837519) (lf 13892837519)) (node (lf 11363716797751741530132) (lf 927836086473162780) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 134704738771141) (lf 78074452492296) (lf 134704738771141) (lf 134704738771141)) (node (lf 1693418338862825528) (lf 17181802604) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10268893331) (lf 900827140743299136) (lf 10268893331) (lf 10268893331)) (node (lf 140200686117023) (lf 7822284265248361283614) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810635) (lf 9002749775282748817420) (lf 1810635) (lf 1810635)) (node (lf 3293453) (lf 8707664936990316838954) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409359877) (lf 3457357) (lf 1153051259327840312) (lf 1409359877)) (node (lf 11879620745) (lf 9371720687753653223440) (lf 11879620745) (lf 11879620745)) (node (lf 8560262142083443769540) (lf 7822320309438543102010) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676901) (lf 6493992585651732906004) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476885643) (lf 3506559) (lf 11476885643) (lf 11476885643)) (node (lf 8707709974640019669132) (lf 918817891967991832) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092016033906830) (lf 16376291444) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144045712696983758) (lf 97868346441776) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 79724190736521) (lf 954849988058570782) (lf 79724190736521) (lf 79724190736521)) (node (lf 1405158271937314840) (lf 954865381221548060) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 679959) (lf 8707628889501600137224) (lf 679959) (lf 679959)) (node (lf 1144052310303654074) (lf 6789203550022498926628) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 10330573028832560988168) (lf 954873085252239432) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1441187619047669808) (lf 864785690750517292) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6241820749) (lf 6789194529629104635916) (lf 6241820749) (lf 6241820749)) (node (lf 3522841) (lf 9002947950159027896362) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 140751448539216) (lf 11074183301)) (node (lf 10994520700901422022666) (lf 7822284257551779889168) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1679437) (lf 8265060184905422045248) (lf 1679437) (lf 1679437)) (node (lf 860261) (lf 8707655917696434176020) (lf 860261) (lf 860261))) (node (node (lf 112709673787531) (lf 89620398440472) (lf 112709673787531) (lf 112709673787531)) (node (lf 1450033) (lf 8265006119719660945432) (lf 1450033) (lf 1450033)) (node (lf 53331750395921) (lf 1062965522885083192) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577896691) (lf 12617973816) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 105564055535668) (lf 10134659219) (lf 10134659219)) (node (lf 103916399583387) (lf 1008918473160097820) (lf 103916399583387) (lf 103916399583387)) (node (lf 1630359) (lf 6493893502061884063756) (lf 1630359) (lf 1630359)) (node (lf 141304358953199) (lf 140750106165284) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 3959660571) (lf 1144027568137027662) (lf 3959660571) (lf 3959660571)) (node (lf 581699) (lf 9371810775139363586092) (lf 581699) (lf 581699)) (node (lf 1826975) (lf 882808890453426188) (lf 1826975) (lf 1826975)) (node (lf 3309861) (lf 936852088397889584) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13745036271623) (lf 3309923) (lf 8707908152260916215888) (lf 13745036271623)) (node (lf 59926672416811) (lf 774702701744455704) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886871749) (lf 8265096221399022469198) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 1098981673104474132) (lf 16040943819) (lf 16040943819))) (node (node (lf 9961593089371192508422) (lf 1008913529116033048) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1466419) (lf 9371954879332323426328) (lf 1466419) (lf 1466419)) (node (lf 1008921229322191048) (lf 140751447679056) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16443654356) (lf 127556100358206) (lf 16443654356) (lf 16443654356))) (node (node (lf 83418980840616371454885892) (lf 123158389325876) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738356244511) (lf 837756396002246686) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564368537) (lf 101164465455116) (lf 14564368537) (lf 14564368537)) (node (lf 3195139) (lf 107764756545574) (lf 3195139) (lf 3195139))) (node (node (lf 1302559) (lf 7379382255796850196496) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 918836583665713204) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 90169483231246) (lf 1892581) (lf 1892581)) (node (lf 3424565) (lf 8781695110963702595632) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 882808893406216248) (lf 1138823)) (node (lf 10773348923200854310916) (lf 7084261372214724771856) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99135754527527676485877828) (lf 954876376337989684) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852630117) (lf 140750105985038) (lf 7852630117) (lf 7852630117))) (node (node (lf 1138699) (lf 3375485) (lf 1138699) (lf 1138699)) (node (lf 130304007577765) (lf 774702702281457688) (lf 130304007577765) (lf 130304007577765)) (node (lf 100948774286038799349235726) (lf 14966669354) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307430383788) (lf 134151425392676) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 26939175854093) (lf 116559171977244) (lf 26939175854093) (lf 26939175854093)) (node (lf 16577454265) (lf 102258474123292) (lf 16577454265) (lf 16577454265)) (node (lf 134704470204565) (lf 96766150443016) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056315) (lf 103365099175972) (lf 2056315) (lf 2056315))) (node (node (lf 10671546515) (lf 954868679756480547) (lf 10671546515) (lf 10671546515)) (node (lf 12819325087) (lf 7822320294045380313118) (lf 12819325087) (lf 12819325087)) (node (lf 1728715) (lf 1062926485121449996) (lf 1728715) (lf 1728715)) (node (lf 3457297) (lf 855787294702420010) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483134469) (lf 3440975) (lf 1071961177536184382) (lf 2483134469)) (node (lf 15637717129) (lf 918813493921480720) (lf 15637717129) (lf 15637717129)) (node (lf 8560262142083443769480) (lf 9371864826031473524794) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449944167) (lf 9002749779680795328532) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740152582155) (lf 107212047613968) (lf 24740152582155) (lf 24740152582155)) (node (lf 16040468651) (lf 1143997876691959832) (lf 16040468651) (lf 16040468651)) (node (lf 5436465229) (lf 2097375) (lf 5436465229) (lf 5436465229)) (node (lf 7449944145) (lf 107763951239216) (lf 7449944145) (lf 7449944145))) (node (node (lf 114910844559503) (lf 1008913529518686238) (lf 114910844559503) (lf 114910844559503)) (node (lf 12953526425) (lf 918839882200645660) (lf 12953526425) (lf 12953526425)) (node (lf 974871) (lf 8560081958509419560968) (lf 974871) (lf 974871)) (node (lf 208915397443676) (lf 1153019372147982372) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 101715094446217) (lf 954875276826345507) (lf 101715094446217) (lf 101715094446217)) (node (lf 141300197744817) (lf 954857684640104492) (lf 141300197744817) (lf 141300197744817)) (node (lf 6241755165) (lf 9002803818478277361676) (lf 6241755165) (lf 6241755165)) (node (lf 3473693) (lf 1153049059365027882) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1105927) (lf 3490139) (lf 140753059151976) (lf 1105927)) (node (lf 10994736881380117200906) (lf 9371846788543219826704) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928551710733) (lf 8265096213702441074752) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638241481) (lf 846774596413046804) (lf 15638241481) (lf 15638241481))) (node (node (lf 112711552868493) (lf 878296495538143256) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362477585) (lf 7822320290746845429784) (lf 4362477585) (lf 4362477585)) (node (lf 5436416017) (lf 114361826435152) (lf 5436416017) (lf 5436416017)) (node (lf 2007157) (lf 129754720993336) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 109964249595956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010609527555859234970) (lf 1144027563506122780) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510288981) (lf 6493920523659648335884) (lf 6510288981) (lf 6510288981)) (node (lf 9445881521099733975230) (lf 9002947946860493013028) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10671579283) (lf 1008922877850550356) (lf 10671579283) (lf 10671579283)) (node (lf 1663171) (lf 8265042159511796252716) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348696) (lf 1071960074803331084) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227943) (lf 1098981674983522352) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9739988966106397196292) (lf 3408241) (lf 9003074071839315427408) (lf 9739988966106397196292)) (node (lf 26941055082509) (lf 900803493189877784) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 950340894631034892) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234301610) (lf 1153035863748902932) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 87420906365063) (lf 89620801110044) (lf 87420906365063) (lf 87420906365063)) (node (lf 16308920467) (lf 864777994168942620) (lf 16308920467) (lf 16308920467)) (node (lf 1008921229187940496) (lf 1099008065611399276) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974963) (lf 134153572876356) (lf 974963) (lf 974963))) (node (node (lf 83572884127876) (lf 139651063988276) (lf 83572884127876) (lf 83572884127876)) (node (lf 1432179870104240158) (lf 927828389891833886) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 761931) (lf 127552744914956) (lf 761931) (lf 761931)) (node (lf 3318163) (lf 130854501072934) (lf 3318163) (lf 3318163))) (node (node (lf 10551960982613777367054) (lf 8264825971336519286800) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412634141899923931268) (lf 1144016568389681204) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 114358739402766) (lf 1876131) (lf 1876131)) (node (lf 3391803) (lf 9003074054247129382960) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204363) (lf 3424585) (lf 1098981675520393272) (lf 1204363)) (node (lf 15369347237) (lf 8264852992934283558928) (lf 15369347237) (lf 15369347237)) (node (lf 114912455614661) (lf 1144030862041055284) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852564517) (lf 90169885884436) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033287691) (lf 3473789) (lf 5033287691) (lf 5033287691)) (node (lf 103915460010125) (lf 7527046284777389129752) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967751) (lf 1827004) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735143) (lf 2097190) (lf 8523735143) (lf 8523735143))) (node (node (lf 44533509398543) (lf 139648916504604) (lf 44533509398543) (lf 44533509398543)) (node (lf 135252279705750) (lf 113254932578332) (lf 135252279705750) (lf 135252279705750)) (node (lf 9002984002601856041108) (lf 114358336749576) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007675) (lf 8707628904894762926116) (lf 1007675) (lf 1007675))) (node (node (lf 1237127) (lf 1008911876090232867) (lf 1237127) (lf 1237127)) (node (lf 2089151) (lf 8265060166213724373022) (lf 2089151) (lf 2089151)) (node (lf 1663131) (lf 6789167508031340363788) (lf 1663131) (lf 1663131)) (node (lf 3227925) (lf 1062952877561839658) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630814725) (lf 3375445) (lf 1062957276816310340) (lf 4630814725)) (node (lf 15637880969) (lf 1143993478645448720) (lf 15637880969) (lf 15637880969)) (node (lf 7181279307) (lf 9371954898024021098554) (lf 7181279307) (lf 7181279307)) (node (lf 6912794663) (lf 6789167512429386874900) (lf 6912794663) (lf 6912794663))) (node (node (lf 42333143965709) (lf 864780748316999696) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040583339) (lf 7600896311467144855576) (lf 16040583339) (lf 16040583339)) (node (lf 44535523123217) (lf 950360688256548912) (lf 44535523123217) (lf 44535523123217)) (node (lf 7315726385) (lf 130853695766576) (lf 7315726385) (lf 7315726385))) (node (node (lf 792713258540826760) (lf 918841537910636588) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11585104751532957843482) (lf 1144019866924613660) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2023641) (lf 1044938476770623496) (lf 2023641) (lf 2023641)) (node (lf 14093884496544902529118) (lf 1153022670682914852) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 972878684850667668) (lf 1008918479804039244) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 141300197695665) (lf 7379535393577343860780) (lf 141300197695665) (lf 141300197695665)) (node (lf 14832804045) (lf 8707664920497642422284) (lf 14832804045) (lf 14832804045)) (node (lf 3408159) (lf 6789203556619568693296) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617368583) (lf 3440993) (lf 140753461805166) (lf 2617368583)) (node (lf 102815948431499) (lf 9371864802941729341456) (lf 102815948431499) (lf 102815948431499)) (node (lf 100344827939109294114947140) (lf 8265060189303468556360) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 846777894947979284) (lf 7315742763) (lf 7315742763))) (node (node (lf 7527046280383705464964) (lf 878304192119652376) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686289) (lf 7822338305145354944536) (lf 11879686289) (lf 11879686289)) (node (lf 114912858316945) (lf 127558315638888) (lf 114912858316945) (lf 114912858316945)) (node (lf 958565) (lf 13154877508) (lf 958565) (lf 958565))) (node (node (lf 15944596496389) (lf 113254932701236) (lf 15944596496389) (lf 15944596496389)) (node (lf 9224227823600260169882) (lf 774706000816341022) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288969) (lf 8707529812508821061644) (lf 6510288969) (lf 6510288969)) (node (lf 141304358772929) (lf 1153055656032239652) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 12550627467) (lf 1144030866671910996) (lf 12550627467) (lf 12550627467)) (node (lf 42336097181701) (lf 8265060173910305767468) (lf 42336097181701) (lf 42336097181701)) (node (lf 141302345441489) (lf 1153029266142167052) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244331) (lf 8707746005082144538672) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9731907719) (lf 3506545) (lf 8781713156148537688168) (lf 9731907719)) (node (lf 11068532859376786292748) (lf 1008889885857382424) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 130306960629957) (lf 122608164110348) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315693645) (lf 1153051256911921172) (lf 7315693645) (lf 7315693645))) (node (node (lf 113810124972175) (lf 10939170844) (lf 113810124972175) (lf 113810124972175)) (node (lf 64325255864371) (lf 954849988058529820) (lf 64325255864371) (lf 64325255864371)) (node (lf 1745107) (lf 5239505895649074839560) (lf 1745107) (lf 1745107)) (node (lf 17114783987) (lf 134154378182736) (lf 17114783987) (lf 17114783987))) (node (node (lf 116558232961156) (lf 918841538850160698) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953575611) (lf 7084387480700872769566) (lf 12953575611) (lf 12953575611)) (node (lf 1007699) (lf 17181016076) (lf 1007699) (lf 1007699)) (node (lf 3547567) (lf 6567833617236861780010) (lf 3547567) (lf 3547567))) (node (node (lf 999903581552459918) (lf 79168327090192) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 5302198343) (lf 954868679756480564) (lf 5302198343) (lf 5302198343)) (node (lf 1892515) (lf 846766899428884494) (lf 1892515) (lf 1892515)) (node (lf 3244351) (lf 8707691962986127622194) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 90119) (lf 3473729) (lf 1062952878098710578) (lf 90119)) (node (lf 352291) (lf 927820693310242832) (lf 352291) (lf 352291)) (node (lf 8486430125394151096454) (lf 954873077803057204) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990819) (lf 846777894545326094) (lf 1990819) (lf 1990819))) (node (node (lf 10268778629) (lf 3424633) (lf 10268778629) (lf 10268778629)) (node (lf 95119232770189) (lf 7084261376612771282968) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 116011094360078) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307900154029) (lf 97867541135396) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671480967) (lf 105564055535644) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864357) (lf 864785690750451740) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 7231754255613330292744) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986815033) (lf 17181769832) (lf 7986815033) (lf 7986815033))) (node (node (lf 1677910023) (lf 954870335869190202) (lf 1677910023) (lf 1677910023)) (node (lf 17114341567) (lf 9371783745845017919518) (lf 17114341567) (lf 17114341567)) (node (lf 104576584825608356753915930) (lf 846766899294666764) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178765) (lf 9002803834970951778346) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3375437) (lf 8707908139066776682552) (lf 7158066364012550996100)) (node (lf 1324114368157466630) (lf 7527046280379342618640) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 114912455598217) (lf 7822284280641524072506) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 129752305074196) (lf 15638241445) (lf 15638241445))) (node (node (lf 10403045515) (lf 3408255) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488486564) (lf 837753097467363352) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8191291231262545068174) (lf 15839420524) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773452495) (lf 129753781469226) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10035389073414974177288) (lf 864780749256523806) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4362543157) (lf 900822184887795740) (lf 4362543157) (lf 4362543157)) (node (lf 729111) (lf 7231862342004387381256) (lf 729111) (lf 729111)) (node (lf 17114816699) (lf 8707655926492527198244) (lf 17114816699) (lf 17114816699))) (node (node (lf 10330573011789929414664) (lf 1144021520621748288) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1441187619047669808) (lf 9371900839435329765406) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6510321741) (lf 9002776796880513089548) (lf 6510321741) (lf 6510321741)) (node (lf 3424537) (lf 8560172049193664806954) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000375941) (lf 3539285) (lf 1062963873886077008) (lf 10000375941)) (node (lf 127555698294920) (lf 7379562399781945344016) (lf 127555698294920) (lf 127555698294920)) (node (lf 13758980235) (lf 9371846814931498893376) (lf 13758980235) (lf 13758980235)) (node (lf 1108016365787996358) (lf 6567833605142233874452) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 81000834017446539126980612) (lf 1008895936393117712) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130853696258190) (lf 7527136356769936703512) (lf 130853696258190) (lf 130853696258190)) (node (lf 5436448841) (lf 140751649767472) (lf 5436448841) (lf 5436448841)) (node (lf 1657385142991847472) (lf 129754318340146) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 936845489248239752) (lf 102259078152244) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 103916399648939) (lf 1144024264971190300) (lf 103916399648939) (lf 103916399648939)) (node (lf 2023647) (lf 1153049057083326472) (lf 2023647) (lf 2023647)) (node (lf 141304358985975) (lf 1062952877159186468) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 2080612379) (lf 954876376337989699) (lf 2080612379) (lf 2080612379)) (node (lf 1153027620231119024) (lf 7600923344060025405484) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1843423) (lf 9002839847275296391180) (lf 1843423) (lf 1843423)) (node (lf 3178789) (lf 8707691961886615994416) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134610055) (lf 3162467) (lf 1153035866970128452) (lf 10134610055)) (node (lf 1417261) (lf 9371900831738748370960) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 8265096220299510841420) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 936852086518841364) (lf 15906726091) (lf 15906726091))) (node (node (lf 43432789811215) (lf 927848735823216664) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879686289) (lf 9371873814539030609944) (lf 11879686289) (lf 11879686289)) (node (lf 114912724066449) (lf 17181696188) (lf 114912724066449) (lf 114912724066449)) (node (lf 7852433461) (lf 16376103028) (lf 7852433461) (lf 7852433461))) (node (node (lf 46731190509573) (lf 116561319460916) (lf 46731190509573) (lf 46731190509573)) (node (lf 12685099180) (lf 7822194193255813709854) (lf 12685099180) (lf 12685099180)) (node (lf 729113) (lf 93467883945996) (lf 729113) (lf 729113)) (node (lf 141304291655872) (lf 103366038798374) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1279072873654468620) (lf 684626311687372816) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 112713432342661) (lf 9371954890327439704108) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214564909264) (lf 9003074034455920082956) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3162419) (lf 9002947953457562779696) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1153051258925187122) (lf 1204357)) (node (lf 1466531) (lf 6346391609265000529936) (lf 1466531) (lf 1466531)) (node (lf 57730333745221) (lf 954875276826345524) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315726437) (lf 1062952875682791438) (lf 7315726437) (lf 7315726437))) (node (node (lf 13490069641) (lf 3539321) (lf 13490069641) (lf 13490069641)) (node (lf 130303739125901) (lf 7822131139562495524888) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 1062965520469164052) (lf 1695823) (lf 1695823)) (node (lf 1067481769849749676) (lf 114360215797796) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7600770206283894702214) (lf 109964249595932) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11363716797751741415444) (lf 954857684640038940) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 119311307415701) (lf 6493893499862860808200) (lf 119311307415701) (lf 119311307415701)) (node (lf 1693418338862694456) (lf 134156391448686) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10671562903) (lf 918841539252813888) (lf 10671562903) (lf 10671562903)) (node (lf 1564859) (lf 8265006123018195828766) (lf 1564859) (lf 1564859)) (node (lf 2056413) (lf 1153011673955860492) (lf 2056413) (lf 2056413)) (node (lf 3326221) (lf 846777896424374314) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483101701) (lf 3490125) (lf 1153055657374416952) (lf 2483101701)) (node (lf 15637815461) (lf 837748699420852240) (lf 15637815461) (lf 15637815461)) (node (lf 7969930299079227113608) (lf 9371846811632964010042) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547845) (lf 6567779561946705330196) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624500363) (lf 3539327) (lf 13624500363) (lf 13624500363)) (node (lf 8707709976289488437388) (lf 927825091356950552) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 16376389748) (lf 1712209) (lf 1712209)) (node (lf 7449976937) (lf 101166881374256) (lf 7449976937) (lf 7449976937))) (node (node (lf 97316511015053) (lf 954852741804097566) (lf 97316511015053) (lf 97316511015053)) (node (lf 1581241) (lf 1008908577555300380) (lf 1581241) (lf 1581241)) (node (lf 778263) (lf 846773496096096264) (lf 778263) (lf 778263)) (node (lf 1711434936395595868) (lf 846774597486788644) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10330573028832560971784) (lf 1008916280780783688) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 175926222979120) (lf 900814488306352172) (lf 175926222979120) (lf 175926222979120)) (node (lf 761941) (lf 846773496364531724) (lf 761941) (lf 761941)) (node (lf 3375389) (lf 1153035865225297962) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 1062977068025610344) (lf 13221666949)) (node (lf 10994736881380184383522) (lf 8265006115321614434320) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 59928820162635) (lf 9371864829330008408128) (lf 59928820162635) (lf 59928820162635)) (node (lf 7047258185) (lf 9002803822876323872788) (lf 7047258185) (lf 7047258185))) (node (node (lf 112711552835723) (lf 107212584484888) (lf 112711552835723) (lf 112711552835723)) (node (lf 35737416605713) (lf 9371810764144247308312) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436448785) (lf 140751649833016) (lf 5436448785) (lf 5436448785)) (node (lf 16846332147) (lf 104465953177656) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403094675) (lf 105557613084724) (lf 10403094675) (lf 10403094675)) (node (lf 138001394393259) (lf 1144026463994478620) (lf 138001394393259) (lf 138001394393259)) (node (lf 2023575) (lf 846754804666581004) (lf 2023575) (lf 2023575)) (node (lf 141304358887615) (lf 7674728330355460833316) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2080595987) (lf 1008922871206674467) (lf 2080595987) (lf 2080595987)) (node (lf 614467) (lf 7527172396562072010796) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 936852085981970444) (lf 1843297) (lf 1843297)) (node (lf 3326245) (lf 1044938479454978096) (lf 3326245) (lf 3326245)))) (node (node (node (lf 40133852209159) (lf 3342691) (lf 8781695128555888640080) (lf 40133852209159)) (node (lf 24741897609229) (lf 83566373601304) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 9371900865823608832078) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 140750106034196) (lf 16040943787) (lf 16040943787))) (node (node (lf 87420906365067) (lf 1144003925751349272) (lf 87420906365067) (lf 87420906365067)) (node (lf 11289920812058490978322) (lf 774706000279355420) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 941365585509941392) (lf 140752455336016) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 134706416615636) (lf 134153170223166) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 83418980840616371656237060) (lf 139646432870435) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 69823350956091) (lf 864777994169122846) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101272265) (lf 12617613324) (lf 15101272265) (lf 15101272265)) (node (lf 3227907) (lf 114361826410534) (lf 3227907) (lf 3227907))) (node (node (lf 10551960965571011592206) (lf 7526956208386795044880) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111747289221) (lf 927843783054671924) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 96766553096206) (lf 1925349) (lf 1925349)) (node (lf 3522869) (lf 9003056039848619868208) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 936852088934760504) (lf 1204359)) (node (lf 10773348927598900822020) (lf 7379409277394614468624) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99135164195684672269221896) (lf 1008919572671742004) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315693637) (lf 9002947934765865107470) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 3391869) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511117) (lf 6862963498122637312024) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465358) (lf 14966718512) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 17181212708) (lf 1957999) (lf 1957999))) (node (node (lf 44531361898509) (lf 116561319460892) (lf 44531361898509) (lf 44531361898509)) (node (lf 104465954128022) (lf 105557411659804) (lf 104465954128022) (lf 104465954128022)) (node (lf 9003002018649834406084) (lf 101164197019656) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1040507) (lf 6494019616045590200356) (lf 1040507) (lf 1040507))) (node (node (lf 1237139) (lf 954868685058244672) (lf 1237139) (lf 1237139)) (node (lf 17114325179) (lf 8265042151815214858270) (lf 17114325179) (lf 17114325179)) (node (lf 2056403) (lf 140746883907596) (lf 2056403) (lf 2056403)) (node (lf 3490065) (lf 882808892466692138) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630618117) (lf 3457359) (lf 140750240579646) (lf 4630618117)) (node (lf 12416589961) (lf 927820693310439440) (lf 12416589961) (lf 12416589961)) (node (lf 8560262142083443753096) (lf 7822347331036307374138) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047274535) (lf 1153011674492731412) (lf 7047274535) (lf 7047274535))) (node (node (lf 42333143932939) (lf 89619861766160) (lf 42333143932939) (lf 42333143932939)) (node (lf 12819243151) (lf 7084387477402337886232) (lf 12819243151) (lf 12819243151)) (node (lf 44535523155985) (lf 116011094540324) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449944113) (lf 114361021104176) (lf 7449944113) (lf 7449944113))) (node (node (lf 114908697043081) (lf 1144021518340046878) (lf 114908697043081) (lf 114908697043081)) (node (lf 1531963) (lf 927847081589604380) (lf 1531963) (lf 1531963)) (node (lf 103367511432038938879508502) (lf 846777894142672904) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1711434936395595868) (lf 846777896021721124) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 119307280490633) (lf 954875282128011340) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115557171377) (lf 1008900880973856812) (lf 106115557171377) (lf 106115557171377)) (node (lf 761885) (lf 1153018271025725452) (lf 761885) (lf 761885)) (node (lf 3490077) (lf 9003074050948594499626) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1099008064067895404) (lf 1006706695)) (node (lf 12550774955) (lf 7600977371862391160848) (lf 12550774955) (lf 12550774955)) (node (lf 59928820162629) (lf 9371900858127027437632) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108541542600) (lf 8707664924895688933396) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112711552835717) (lf 83566373658648) (lf 112711552835717) (lf 112711552835717)) (node (lf 1369129474381414416) (lf 8265042148516679974936) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 6510223377) (lf 116012436914256) (lf 6510223377) (lf 6510223377)) (node (lf 958579) (lf 134152767569976) (lf 958579) (lf 958579))) (node (node (lf 1220629) (lf 112161125400628) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 1008922871206674460) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 5973385289) (lf 6567707499954620760076) (lf 5973385289) (lf 5973385289)) (node (lf 9445881521099197104318) (lf 1153035864822644772) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10671579275) (lf 1144030862041055267) (lf 10671579275) (lf 10671579275)) (node (lf 1613893) (lf 9371846803936382615596) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348688) (lf 1098981672567603212) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3309863) (lf 140750106263600) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205138888510980100) (lf 3441009) (lf 1153051260938453072) (lf 9740205138888510980100)) (node (lf 59926672416805) (lf 918817891967795224) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960662733) (lf 14161117196) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941613) (lf 9003056024455457079316) (lf 1941613) (lf 1941613))) (node (node (lf 9731956871) (lf 107212987154460) (lf 9731956871) (lf 9731956871)) (node (lf 1089973376418857106) (lf 900806791724777500) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 696403) (lf 140753327775852) (lf 696403) (lf 696403)) (node (lf 1040503) (lf 17181474884) (lf 1040503) (lf 1040503))) (node (node (lf 954846693886673028) (lf 864793393975787578) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1432213955031851066) (lf 954849988058710046) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1007709) (lf 129751768203276) (lf 1007709) (lf 1007709)) (node (lf 3326211) (lf 134153036005414) (lf 3326211) (lf 3326211))) (node (node (lf 86441664369572064459407374) (lf 9371630615761105649680) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412670170696942895236) (lf 900825483422728244) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925351) (lf 129751902421006) (lf 1925351) (lf 1925351)) (node (lf 3506491) (lf 1153051258790969392) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335435) (lf 3457353) (lf 140750106329144) (lf 1335435)) (node (lf 1026915284114751620) (lf 9371657637358869921808) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 110514274869385) (lf 1144037459110920244) (lf 110514274869385) (lf 110514274869385)) (node (lf 6778560549) (lf 96766955749396) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 3506557) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884133) (lf 7600833261072361553944) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405666967695) (lf 14161526846) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449927759) (lf 96768432144426) (lf 7449927759) (lf 7449927759))) (node (node (lf 26939175837705) (lf 139651063988252) (lf 26939175837705) (lf 26939175837705)) (node (lf 135252682408086) (lf 116553870114844) (lf 135252682408086) (lf 135252682408086)) (node (lf 9003002017000365523092) (lf 127552476479496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523833451) (lf 1153014974101405732) (lf 8523833451) (lf 8523833451))) (node (node (lf 1253401) (lf 1008911880586788928) (lf 1253401) (lf 1253401)) (node (lf 17114325151) (lf 9371864810638310735902) (lf 17114325151) (lf 17114325151)) (node (lf 2056347) (lf 846770197829599244) (lf 2056347) (lf 2056347)) (node (lf 3277077) (lf 1071960076816597034) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9463472261) (lf 3391829) (lf 1071964476071067716) (lf 9463472261)) (node (lf 101166882259080) (lf 7084387473004291375120) (lf 101166882259080) (lf 101166882259080)) (node (lf 5167996939) (lf 7527172407557188288576) (lf 5167996939) (lf 5167996939)) (node (lf 16040927463) (lf 8560054943508725055508) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217707533) (lf 878307490117713936) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040419471) (lf 7822257240352062128152) (lf 16040419471) (lf 16040419471)) (node (lf 6510223439) (lf 116011094638640) (lf 6510223439) (lf 6510223439)) (node (lf 7315529777) (lf 134152230699056) (lf 7315529777) (lf 7315529777))) (node (node (lf 936828446616682632) (lf 954870334929666092) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11585104749883086422042) (lf 918844280247222300) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1777815) (lf 1062952875280138248) (lf 1777815) (lf 1777815)) (node (lf 14093884496544902398014) (lf 855787294299766820) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7969822186296669536392) (lf 1144026466477916236) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 869299194305118384) (lf 7527109346167288709164) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 794719) (lf 9002812825677532119052) (lf 794719) (lf 794719)) (node (lf 3440927) (lf 8707664940288851722288) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 140753864458356) (lf 4765048839)) (node (lf 129205167038635) (lf 7822347307946563190800) (lf 129205167038635) (lf 129205167038635)) (node (lf 100344237589254090412032012) (lf 8265069196502723313736) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960523) (lf 8707691946493453205524) (lf 7449960523) (lf 7449960523))) (node (node (lf 918828891648401546) (lf 864780748853870616) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1581233) (lf 8265060162915189489688) (lf 1581233) (lf 1581233)) (node (lf 123709085573321) (lf 129756533588076) (lf 123709085573321) (lf 123709085573321)) (node (lf 958549) (lf 13960183888) (lf 958549) (lf 958549))) (node (node (lf 29139004497941) (lf 113262784528436) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115557187757) (lf 6862963501421172195358) (lf 106115557187757) (lf 106115557187757)) (node (lf 794713) (lf 9002677717688710758412) (lf 794713) (lf 794713)) (node (lf 17249059040) (lf 792726996127137830) (lf 17249059040) (lf 17249059040))) (node (node (lf 837756402512576650) (lf 1144037463741677664) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 97926681079912863791333380) (lf 9371864818334892130348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9445746397716005191888) (lf 8707800028486463782924) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3326251) (lf 1153029268558086192) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10268778631) (lf 3539313) (lf 1153051262549065832) (lf 10268778631)) (node (lf 11068532859376786243596) (lf 1143997876691763224) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 130305886822541) (lf 1062926485121818636) (lf 130305886822541) (lf 130305886822541)) (node (lf 893005) (lf 1153055654958497812) (lf 893005) (lf 893005))) (node (node (lf 13892722831) (lf 13086654492) (lf 13892722831) (lf 13892722831)) (node (lf 29140480991253) (lf 1008893184392282140) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728707) (lf 76974940848136) (lf 1728707) (lf 1728707)) (node (lf 2023667) (lf 17181573200) (lf 2023667) (lf 2023667))) (node (node (lf 116558434312324) (lf 927848738104918074) (lf 116558434312324) (lf 116558434312324)) (node (lf 106115691405471) (lf 7379535385880762466334) (lf 106115691405471) (lf 106115691405471)) (node (lf 679963) (lf 6272631652368769122316) (lf 679963) (lf 679963)) (node (lf 3178761) (lf 6789194546121779052586) (lf 3178761) (lf 3178761))) (node (node (lf 999903581552427150) (lf 837748699420655632) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 6912811079) (lf 1008911876090232884) (lf 6912811079) (lf 6912811079)) (node (lf 1990891) (lf 103363622780942) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 9002839868166017318962) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 1098981675117740082) (lf 77978150488493595035746308)) (node (lf 417827) (lf 954842291477118992) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 1008916274136809524) (lf 1646665) (lf 1646665)) (node (lf 1597603) (lf 882808890587643918) (lf 1597603) (lf 1597603))) (node (node (lf 13490004101) (lf 3449251) (lf 13490004101) (lf 13490004101)) (node (lf 130303739125925) (lf 7379409281792660979736) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132620) (lf 14161182740) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307497500845) (lf 101166076067876) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 113810124955783) (lf 105557613084700) (lf 113810124955783) (lf 113810124955783)) (node (lf 64325255864341) (lf 900814488306286620) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632900) (lf 8707493781512778776584) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852597305) (lf 130857722298476) (lf 7852597305) (lf 7852597305))) (node (node (lf 2080563219) (lf 1008913531397734458) (lf 2080563219) (lf 2080563219)) (node (lf 12953575583) (lf 7379562407478526738462) (lf 12953575583) (lf 12953575583)) (node (lf 1827037) (lf 7231862344203410636812) (lf 1827037) (lf 1827037)) (node (lf 3195149) (lf 1153018273038991402) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3391821) (lf 9003056044246666379320) (lf 1089541)) (node (lf 1324114368157466630) (lf 7822194185559232315408) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 128106595131529) (lf 8265006138411358617658) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443613413) (lf 134150351650836) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476787339) (lf 3441023) (lf 11476787339) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 864774695634239512) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297806) (lf 15839518828) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718439) (lf 134151828045866) (lf 17114718439) (lf 17114718439))) (node (node (lf 10035389090457605750796) (lf 878307491057238046) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3825639449) (lf 918836583665713180) (lf 3825639449) (lf 3825639449)) (node (lf 680007) (lf 103363220127752) (lf 680007) (lf 680007)) (node (lf 16846315707) (lf 9002803831672416895012) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330573028832560988180) (lf 918844288233209928) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 175926223028280) (lf 9371954882630858309662) (lf 175926223028280) (lf 175926223028280)) (node (lf 794717) (lf 1153014972490792972) (lf 794717) (lf 794717)) (node (lf 3473689) (lf 8707746001783609655338) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11074117765) (lf 3359063) (lf 1071971073140834384) (lf 11074117765)) (node (lf 1044936280432214152) (lf 7527136352371890192400) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 13893197963) (lf 7600977398250670227520) (lf 13893197963) (lf 13893197963)) (node (lf 1908841) (lf 6789194534027151147028) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017453136196747268) (lf 1008913528579162128) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1071961176731369614) (lf 7600923333064909127704) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 44535388905489) (lf 140752455090226) (lf 44535388905489) (lf 44535388905489)) (node (lf 1657384043480219696) (lf 134152364916786) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1543675923) (lf 107214866432052) (lf 1543675923) (lf 1543675923)) (node (lf 103916399648923) (lf 927853678659469340) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826967) (lf 1153051256106614792) (lf 1826967) (lf 1826967)) (node (lf 141304358985967) (lf 1071960076413943844) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1946378259) (lf 954876383787122766) (lf 1946378259) (lf 1946378259)) (node (lf 1153027620096901296) (lf 7822284272944942678060) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1827023) (lf 1153022669072302092) (lf 1827023) (lf 1827023)) (node (lf 3195173) (lf 9002839867066505691184) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355835527) (lf 3195235) (lf 1153049061109858372) (lf 13355835527)) (node (lf 26941055131685) (lf 9371954874934276915216) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323595) (lf 9371900864724097204300) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726059) (lf 1044938477575929876) (lf 15906726059) (lf 15906726059))) (node (node (lf 43432789794827) (lf 954852741401444376) (lf 43432789794827) (lf 43432789794827)) (node (lf 106114751766673) (lf 8265096191712208519192) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085556881) (lf 1062965523690389572) (lf 123709085556881) (lf 123709085556881)) (node (lf 134706416615636) (lf 2097340) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 46732801187861) (lf 123151745187875) (lf 46732801187861) (lf 46732801187861)) (node (lf 12886450348) (lf 8264916051025648255006) (lf 12886450348) (lf 12886450348)) (node (lf 15101272277) (lf 96766418878476) (lf 15101272277) (lf 15101272277)) (node (lf 17248813248) (lf 103366441500710) (lf 17248813248) (lf 17248813248))) (node (node (lf 10478164980977407000588) (lf 6862873421732043227152) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125908377215173) (lf 864793387331960884) (lf 125908377215173) (lf 125908377215173)) (node (lf 876647) (lf 1153051256375050252) (lf 876647) (lf 876647)) (node (lf 3227955) (lf 1153035865627951152) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 1153055656971763762) (lf 1335429)) (node (lf 1351717) (lf 711647909451644944) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 1008918473160097844) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258181) (lf 1071960074937548814) (lf 7047258181) (lf 7047258181))) (node (node (lf 13490135177) (lf 3187075) (lf 13490135177) (lf 13490135177)) (node (lf 103915728511141) (lf 8264852997332330070040) (lf 103915728511141) (lf 103915728511141)) (node (lf 61028331806735) (lf 14966620196) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307833036972) (lf 127554355527716) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1187857) (lf 112163272884252) (lf 1187857) (lf 1187857)) (node (lf 12819308723) (lf 1008900880973791260) (lf 12819308723) (lf 12819308723)) (node (lf 134704738771093) (lf 846754804398145544) (lf 134704738771093) (lf 134704738771093)) (node (lf 1693418338057388088) (lf 17181818990) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10268893319) (lf 927847087293972544) (lf 10268893319) (lf 10268893319)) (node (lf 12819325087) (lf 9371810767442782191646) (lf 12819325087) (lf 12819325087)) (node (lf 1810587) (lf 765688905285812236) (lf 1810587) (lf 1810587)) (node (lf 3244303) (lf 8560118005998136262698) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630585349) (lf 3359055) (lf 882809993186279486) (lf 4630585349)) (node (lf 12416491657) (lf 864770297587728400) (lf 12416491657) (lf 12416491657)) (node (lf 8560226109437932765320) (lf 7822338323837052616762) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547813) (lf 6789140490831622602772) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155085) (lf 878285499884830736) (lf 1155085) (lf 1155085)) (node (lf 12819243179) (lf 954846689523826712) (lf 12819243179) (lf 12819243179)) (node (lf 44535523156041) (lf 2097235) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449976913) (lf 12617908272) (lf 7449976913) (lf 7449976913))) (node (node (lf 114908697059469) (lf 954849988058832926) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953526425) (lf 1144016568389681180) (lf 12953526425) (lf 12953526425)) (node (lf 974919) (lf 7231916385199915925512) (lf 974919) (lf 974919)) (node (lf 208915397509228) (lf 8707664933691781955620) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 84122774184073) (lf 1144024269602144328) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115691421873) (lf 918828887084269612) (lf 106115691421873) (lf 106115691421873)) (node (lf 6241820701) (lf 7674638245168773726220) (lf 6241820701) (lf 6241820701)) (node (lf 3391773) (lf 8707908131370195288106) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 1071984267280367720) (lf 13221798021)) (node (lf 10994736873683535806474) (lf 9371810759746200797200) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 59928551710789) (lf 7822347334334842257472) (lf 59928551710789) (lf 59928551710789)) (node (lf 860233) (lf 1153018271562596372) (lf 860233) (lf 860233))) (node (node (lf 95117487743109) (lf 878288798956634136) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362477613) (lf 7527172385566955733016) (lf 4362477613) (lf 4362477613)) (node (lf 6510223433) (lf 140752455139384) (lf 6510223433) (lf 6510223433)) (node (lf 16443662515) (lf 114361557975096) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 107215269134388) (lf 12013707411) (lf 12013707411)) (node (lf 102816351084699) (lf 954876376337989660) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076798002143725928598) (lf 7674485122781442850828) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 140204578824383) (lf 8560172045895129923620) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 2080595979) (lf 1008922875703066708) (lf 2080595979) (lf 2080595979)) (node (lf 1614019) (lf 7600959372857044434988) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 1044938477039058956) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162407) (lf 1062952877964492848) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13745036271621) (lf 3285391) (lf 1153049061915164752) (lf 13745036271621)) (node (lf 59926403964965) (lf 837753097467166744) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510062301381) (lf 9371954912317672259668) (lf 121510062301381) (lf 121510062301381)) (node (lf 16846250155) (lf 9002866873271107174420) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956875) (lf 1143997876692082712) (lf 9731956875) (lf 9731956875)) (node (lf 12550824083) (lf 86864908501020) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322190992) (lf 1071984262045827155) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16443539668) (lf 17181425726) (lf 16443539668) (lf 16443539668))) (node (node (lf 117108257235091) (lf 139648916504628) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823350956063) (lf 900806791724957726) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101272217) (lf 104463000387596) (lf 15101272217) (lf 15101272217)) (node (lf 3252619) (lf 127555966140454) (lf 3252619) (lf 3252619))) (node (node (lf 10551960982613777399830) (lf 7600743184681767469072) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670172896167502018) (lf 954865381221548084) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990885) (lf 12617629710) (lf 1990885) (lf 1990885)) (node (lf 3178809) (lf 1153049059767681072) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335431) (lf 3375433) (lf 1044938479991849016) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 7600770206279531741200) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 99135754527527676485877768) (lf 1144027563506122804) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315693605) (lf 9003083042754686468110) (lf 7315693605) (lf 7315693605))) (node (node (lf 2885787659) (lf 3416479) (lf 2885787659) (lf 2885787659)) (node (lf 130304812916909) (lf 7084324427007554584600) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644900102929432590) (lf 1540179) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523735147) (lf 1540134) (lf 8523735147) (lf 8523735147))) (node (node (lf 26939175854089) (lf 123156241842204) (lf 26939175854089) (lf 26939175854089)) (node (lf 135252682408114) (lf 109955995041820) (lf 135252682408114) (lf 135252682408114)) (node (lf 8117540287063797563540) (lf 12617580552) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1007731) (lf 6789167521225479897124) (lf 1007731) (lf 1007731))) (node (node (lf 10671546503) (lf 954868679756505152) (lf 10671546503) (lf 10671546503)) (node (lf 140200551866527) (lf 9371846796239801221150) (lf 140200551866527) (lf 140200551866527)) (node (lf 1728667) (lf 6494019602851450667020) (lf 1728667) (lf 1728667)) (node (lf 3522833) (lf 936852087995236394) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483200005) (lf 3490127) (lf 936856487249707076) (lf 2483200005)) (node (lf 15637881009) (lf 954842291477315600) (lf 15637881009) (lf 15637881009)) (node (lf 1663051) (lf 8265096210403906191418) (lf 1663051) (lf 1663051)) (node (lf 7449927751) (lf 103364025434132) (lf 7449927751) (lf 7449927751))) (node (node (lf 15944059559941) (lf 107212047810576) (lf 15944059559941) (lf 15944059559941)) (node (lf 16040468623) (lf 7379535382582227583000) (lf 16040468623) (lf 16040468623)) (node (lf 53331750412361) (lf 140752454975524) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449747505) (lf 127555160834096) (lf 7449747505) (lf 7449747505))) (node (node (lf 114910844559501) (lf 900814494413422636) (lf 114910844559501) (lf 114910844559501)) (node (lf 34638576115755) (lf 954868679756480540) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777875) (lf 882808890184990728) (lf 1777875) (lf 1777875)) (node (lf 208914994790492) (lf 8707691955289546227748) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 828746454143238280) (lf 954875276826345539) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 141300197728441) (lf 1144008871808237612) (lf 141300197728441) (lf 141300197728441)) (node (lf 15101305045) (lf 6789203536828359393292) (lf 15101305045) (lf 15101305045)) (node (lf 3522845) (lf 1153051258388316202) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3375457) (lf 140753327587436) (lf 2617319431)) (node (lf 11611234443) (lf 7822338300747308433424) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 9371954901322555981888) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 9002812830075578630164) (lf 1925227) (lf 1925227))) (node (node (lf 774698310208405636) (lf 89620398637080) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1450157) (lf 9371846792941266337816) (lf 1450157) (lf 1450157)) (node (lf 114912858317001) (lf 122609506680912) (lf 114912858317001) (lf 114912858317001)) (node (lf 7852679253) (lf 17181376568) (lf 7852679253) (lf 7852679253))) (node (node (lf 15944596496403) (lf 112163272884276) (lf 15944596496403) (lf 15944596496403)) (node (lf 9224227824150620029082) (lf 1144030862041055260) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 729173) (lf 6789068428839538032652) (lf 729173) (lf 729173)) (node (lf 9445881518900173848766) (lf 9003074047650059616292) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 12550660251) (lf 1144030864524427348) (lf 12550660251) (lf 12550660251)) (node (lf 46734412161093) (lf 7600977387255553949740) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457315920) (lf 140750105968652) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162411) (lf 7674728336952530599984) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740205143286557491204) (lf 3457393) (lf 1153052360450097232) (lf 9740205143286557491204)) (node (lf 59926672416781) (lf 927825091356753944) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510062301325) (lf 950360685840629772) (lf 121510062301325) (lf 121510062301325)) (node (lf 893035) (lf 1153049057888632852) (lf 893035) (lf 893035))) (node (node (lf 113809185431687) (lf 94568939094044) (lf 113809185431687) (lf 113809185431687)) (node (lf 31339638579237) (lf 918821190502694940) (lf 31339638579237) (lf 31339638579237)) (node (lf 942163) (lf 140753461166163) (lf 942163) (lf 942163)) (node (lf 974951) (lf 127557308317776) (lf 974951) (lf 974951))) (node (node (lf 116558434312338) (lf 878307492936286266) (lf 116558434312338) (lf 116558434312338)) (node (lf 1432213954964701214) (lf 1008893184392462366) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 761883) (lf 130851279847436) (lf 761883) (lf 761883)) (node (lf 3350935) (lf 1098992666072973350) (lf 3350935) (lf 3350935))) (node (node (lf 105014032031895) (lf 711647907975233552) (lf 105014032031895) (lf 105014032031895)) (node (lf 8412670172895966150788) (lf 918839882200645684) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990887) (lf 134149948997646) (lf 1990887) (lf 1990887)) (node (lf 3162431) (lf 1153055656837546032) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1597579) (lf 3490121) (lf 8707718987882426777656) (lf 1597579)) (node (lf 161630826807302) (lf 774698304234946576) (lf 161630826807302) (lf 161630826807302)) (node (lf 128107132035271) (lf 7379562422871689527354) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906709733) (lf 97866467393556) (lf 15906709733) (lf 15906709733))) (node (node (lf 10403029131) (lf 3539325) (lf 10403029131) (lf 10403029131)) (node (lf 130303739076749) (lf 7822194189957278826520) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532717199) (lf 13154017348) (lf 131405532717199) (lf 131405532717199)) (node (lf 8523735119) (lf 101166478721066) (lf 8523735119) (lf 8523735119))) (node (node (lf 44531361882121) (lf 107212987334686) (lf 44531361882121) (lf 44531361882121)) (node (lf 135252682358934) (lf 123151745187868) (lf 135252682358934) (lf 135252682358934)) (node (lf 729171) (lf 129751499767816) (lf 729171) (lf 729171)) (node (lf 8523833403) (lf 6567833613938326896676) (lf 8523833403) (lf 8523833403))) (node (node (lf 31337759301641) (lf 1008911876090257472) (lf 31337759301641) (lf 31337759301641)) (node (lf 17114325151) (lf 7822347315643144585246) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956932425629850) (lf 7231889365801174908940) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293461) (lf 1098981674580869162) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000343173) (lf 3424597) (lf 1098986073835339844) (lf 10000343173)) (node (lf 127555698294948) (lf 7822257235954015617040) (lf 127555698294948) (lf 127555698294948)) (node (lf 99740291179273090748661770) (lf 7600959383852160712768) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577798375) (lf 8707628896098669903892) (lf 16577798375) (lf 16577798375))) (node (node (lf 42333143932933) (lf 918841536031588368) (lf 42333143932933) (lf 42333143932933)) (node (lf 16040583311) (lf 8264979098121896673304) (lf 16040583311) (lf 16040583311)) (node (lf 53331750412305) (lf 950367285326413872) (lf 53331750412305) (lf 53331750412305)) (node (lf 7047094321) (lf 17181311024) (lf 7047094321) (lf 7047094321))) (node (node (lf 7674638247921714299016) (lf 1008900885470511148) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 105016045559987) (lf 927851479636181020) (lf 105016045559987) (lf 105016045559987)) (node (lf 1728711) (lf 1071960074534895624) (lf 1728711) (lf 1728711)) (node (lf 14093884496544365527102) (lf 882808892064038948) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 972878684850667656) (lf 1144026468625399884) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9445602264933595545776) (lf 8264979109117012951084) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 778319) (lf 1153019370537369612) (lf 778319) (lf 778319)) (node (lf 3473695) (lf 9002812845468741419056) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 8707800055974254477374) (lf 9597689991)) (node (lf 12550758539) (lf 8265069165716397735952) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947084) (lf 8265096218100487585864) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960491) (lf 9002839851673342902292) (lf 7449960491) (lf 7449960491))) (node (node (lf 918828891447050372) (lf 878307490654584856) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1450129) (lf 9371864807339775852568) (lf 1450129) (lf 1450129)) (node (lf 114912858284177) (lf 130856045215854) (lf 114912858284177) (lf 114912858284177)) (node (lf 958517) (lf 15570796648) (lf 958517) (lf 958517))) (node (node (lf 46731190542357) (lf 116553870114851) (lf 46731190542357) (lf 46731190542357)) (node (lf 105565801365676) (lf 7084324430306089467934) (lf 105565801365676) (lf 105565801365676)) (node (lf 6510288921) (lf 1153002877862707212) (lf 6510288921) (lf 6510288921)) (node (lf 17249059008) (lf 103365501861926) (lf 17249059008) (lf 17249059008))) (node (node (lf 1279038238836817932) (lf 684626310076760080) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926681115941660810297348) (lf 7822347323339725979692) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013431976714764496) (lf 1153035863212032012) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457325) (lf 8560226095687728234544) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13490004103) (lf 3252619) (lf 1153055660595642472) (lf 13490004103)) (node (lf 97318390292621) (lf 6346391613663047041048) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960629901) (lf 1071933684510777356) (lf 130306960629901) (lf 130306960629901)) (node (lf 892973) (lf 11006165028) (lf 892973) (lf 892973))) (node (node (lf 10671480971) (lf 102265520603164) (lf 10671480971) (lf 10671480971)) (node (lf 64324987412517) (lf 1144001175226662940) (lf 64324987412517) (lf 64324987412517)) (node (lf 1990867) (lf 6272523563778688778248) (lf 1990867) (lf 1990867)) (node (lf 17114783975) (lf 129757942218856) (lf 17114783975) (lf 17114783975))) (node (node (lf 1237015) (lf 954865381221548067) (lf 1237015) (lf 1237015)) (node (lf 140200686117051) (lf 7527109338470707314718) (lf 140200686117051) (lf 140200686117051)) (node (lf 1007691) (lf 6493992581253686394892) (lf 1007691) (lf 1007691)) (node (lf 3211529) (lf 846773498377797674) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140077751713934) (lf 864770297587531792) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893181639) (lf 1144019866924613684) (lf 13893181639) (lf 13893181639)) (node (lf 1925315) (lf 846770197963816974) (lf 1925315) (lf 1925315)) (node (lf 3375425) (lf 1153022671622438962) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 1106053) (lf 3522881) (lf 1153035865762168882) (lf 1106053)) (node (lf 1351843) (lf 1008885487810871312) (lf 1351843) (lf 1351843)) (node (lf 57729796874309) (lf 1144024264971190324) (lf 57729796874309) (lf 57729796874309)) (node (lf 8929278100447367282850) (lf 936852086116188174) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10268844169) (lf 3473785) (lf 10268844169) (lf 10268844169)) (node (lf 103915460059277) (lf 7526983234382605828120) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854107422429315212) (lf 950356288330924052) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307833233612) (lf 12617809956) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 13892706439) (lf 107215269134364) (lf 13892706439) (lf 13892706439)) (node (lf 64324987297813) (lf 918828887084204060) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632852) (lf 1152998479547695112) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693418338862825560) (lf 134156257230956) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 2080563207) (lf 1144021520219095098) (lf 2080563207) (lf 2080563207)) (node (lf 17114341567) (lf 7527136360068471586846) (lf 17114341567) (lf 17114341567)) (node (lf 1810643) (lf 8707601870102859120652) (lf 1810643) (lf 1810643)) (node (lf 3244301) (lf 846774597889441834) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3440973) (lf 9003074058645175894072) (lf 872488965)) (node (lf 12416589989) (lf 8264916043329066860560) (lf 12416589989) (lf 12416589989)) (node (lf 128107668971721) (lf 9371810782835944980538) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676933) (lf 17181081620) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624270987) (lf 3473791) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 900803493190074392) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125265038) (lf 16375513171) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718415) (lf 17181261866) (lf 17114718415) (lf 17114718415))) (node (node (lf 10035389090457605734408) (lf 927848736225869854) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4362543129) (lf 927843783054671900) (lf 4362543129) (lf 4362543129)) (node (lf 974931) (lf 846770197561163784) (lf 974931) (lf 974931)) (node (lf 16846250171) (lf 1153018272636338212) (lf 16846250171) (lf 16846250171))) (node (node (lf 84628054252196339615170568) (lf 927851487487967304) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 175926223028272) (lf 837764092583641132) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510321693) (lf 6567833600744187363340) (lf 6510321693) (lf 6510321693)) (node (lf 3490073) (lf 1153029268155433002) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 1098992670905106512) (lf 13221601413)) (node (lf 1400875) (lf 7600923328666862616592) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 7822338327135587500096) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 860263) (lf 846773496901402644) (lf 860263) (lf 860263))) (node (node (lf 95117487743115) (lf 1144021517400522768) (lf 95117487743115) (lf 95117487743115)) (node (lf 130854635831438) (lf 7822284261949826400280) (lf 130854635831438) (lf 130854635831438)) (node (lf 6510223437) (lf 116011094704184) (lf 6510223437) (lf 6510223437)) (node (lf 7852679219) (lf 17181327410) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422724115) (lf 105557411659811) (lf 3422724115) (lf 3422724115)) (node (lf 138001394393267) (lf 954875276826345500) (lf 138001394393267) (lf 138001394393267)) (node (lf 2023623) (lf 78074720927756) (lf 2023623) (lf 2023623)) (node (lf 141304358985919) (lf 1098981674178215972) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 1946378251) (lf 1008919579315667022) (lf 1946378251) (lf 1946378251)) (node (lf 565315) (lf 8265006130714777223212) (lf 565315) (lf 565315)) (node (lf 2089183) (lf 855787292689154060) (lf 2089183) (lf 2089183)) (node (lf 3227941) (lf 882808892869345328) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3228003) (lf 1153051260133146692) (lf 1122313)) (node (lf 26941055131661) (lf 711652306021744664) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 9371954907919625748556) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846282987) (lf 1062952876085444628) (lf 16846282987) (lf 16846282987))) (node (node (lf 43432789794823) (lf 954870333587488792) (lf 43432789794823) (lf 43432789794823)) (node (lf 12953460881) (lf 9371900836136794882072) (lf 12953460881) (lf 12953460881)) (node (lf 123709085524113) (lf 1062963868517163088) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443654372) (lf 114361960628286) (lf 16443654372) (lf 16443654372))) (node (node (lf 83418980840614172431630340) (lf 123156241842228) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564735) (lf 9371720695450234617886) (lf 1564735) (lf 1564735)) (node (lf 14564368585) (lf 97865930522636) (lf 14564368585) (lf 14564368585)) (node (lf 3162371) (lf 104466221613094) (lf 3162371) (lf 3162371))) (node (node (lf 1279072873654419468) (lf 7084234350616960499728) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 117111478853765) (lf 900822184887795764) (lf 117111478853765) (lf 117111478853765)) (node (lf 106994141370981130044981282) (lf 1153055654421626892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309875) (lf 8707908134668730171440) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 855787295641944120) (lf 1597573)) (node (lf 10773348927599370608674) (lf 6862900443329807499280) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 57729796874249) (lf 1144026463994478644) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258149) (lf 1098981672701820942) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379382255801213173892) (lf 3219847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390243469) (lf 9371657641756916432920) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465414) (lf 14161362986) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1067481769849749676) (lf 129753378816036) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9346855575561) (lf 113262784528412) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819308695) (lf 1144008871808172060) (lf 12819308695) (lf 12819308695)) (node (lf 134705007206549) (lf 846758102933078024) (lf 134705007206549) (lf 134705007206549)) (node (lf 1693417238545760312) (lf 17181868148) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1253527) (lf 927848738507571264) (lf 1253527) (lf 1253527)) (node (lf 17114325179) (lf 7600959365160463040542) (lf 17114325179) (lf 17114325179)) (node (lf 2056415) (lf 103363488563212) (lf 2056415) (lf 2056415)) (node (lf 3408145) (lf 8707691958588081111082) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409392645) (lf 3408207) (lf 1044939579771912254) (lf 1409392645)) (node (lf 15637880997) (lf 900799095143563280) (lf 15637880997) (lf 15637880997)) (node (lf 8560262138234951729288) (lf 8265060181606887161914) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15369543845) (lf 846766899831537684) (lf 15369543845) (lf 15369543845))) (node (node (lf 15944059559947) (lf 89619861569552) (lf 15944059559947) (lf 15944059559947)) (node (lf 11879669903) (lf 1008889885857579032) (lf 11879669903) (lf 11879669903)) (node (lf 53331750412365) (lf 2097363) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449976881) (lf 104465416306736) (lf 7449976881) (lf 7449976881))) (node (node (lf 114908697059465) (lf 954870333990141982) (lf 114908697059465) (lf 114908697059465)) (node (lf 1515673) (lf 900825483422728220) (lf 1515673) (lf 1515673)) (node (lf 581655) (lf 7674638242969750470664) (lf 581655) (lf 581655)) (node (lf 208915397509212) (lf 9002812838871671652388) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 101715094462613) (lf 927853686511222860) (lf 101715094462613) (lf 101715094462613)) (node (lf 141300197744829) (lf 927836086473228332) (lf 141300197744829) (lf 141300197744829)) (node (lf 761933) (lf 8707655913298387664908) (lf 761933) (lf 761933)) (node (lf 3440925) (lf 9003056036550084984874) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7231862348606289805445) (lf 3440987) (lf 1099005865044639848) (lf 7231862348606289805445)) (node (lf 90068884532266470469812234) (lf 7822320286348798918672) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 42336231399437) (lf 8265069192104676802624) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257865) (lf 6789203541226405904404) (lf 15638257865) (lf 15638257865))) (node (node (lf 112709673787525) (lf 774708756306296856) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288702993) (lf 7600959361861928157208) (lf 3288702993) (lf 3288702993)) (node (lf 53331750363153) (lf 116011631607876) (lf 53331750363153) (lf 53331750363153)) (node (lf 9224480056519836713138) (lf 127555697705016) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013756563) (lf 109962102112308) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109995) (lf 1008919572671741980) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777753) (lf 6272559594774731063308) (lf 1777753) (lf 1777753)) (node (lf 9445881521099734106334) (lf 8707800041680603316260) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3959676955) (lf 1008922871206674499) (lf 3959676955) (lf 3959676955)) (node (lf 1630403) (lf 7822320301741961707564) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 1062952875548573708) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211559) (lf 1071960077219250224) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40133852274697) (lf 3375473) (lf 8781713142954398154832) (lf 40133852274697)) (node (lf 59926403964941) (lf 864774695634042904) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323589) (lf 116011094310920) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 9002947938064399990804) (lf 15772246187) (lf 15772246187))) (node (node (lf 113809185431691) (lf 1144021517937393688) (lf 113809185431691) (lf 113809185431691)) (node (lf 16308986035) (lf 837756396002066460) (lf 16308986035) (lf 16308986035)) (node (lf 1008921229322158224) (lf 140753059340392) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023543) (lf 129755526299716) (lf 2023543) (lf 2023543))) (node (node (lf 117108257235077) (lf 139646432993332) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823216705567) (lf 918821190502875166) (lf 69823216705567) (lf 69823216705567)) (node (lf 14564270233) (lf 114358605185036) (lf 14564270233) (lf 14564270233)) (node (lf 3293443) (lf 129754989428774) (lf 3293443) (lf 3293443))) (node (node (lf 10551960982613777399822) (lf 7822104113566684741648) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7822338331541218279556) (lf 1008908577555300404) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876163) (lf 104463134605326) (lf 1876163) (lf 1876163)) (node (lf 3359035) (lf 8781713125362212110384) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597575) (lf 3408201) (lf 1071960077756121144) (lf 1597575)) (node (lf 11611185285) (lf 7822131135164449013776) (lf 11611185285) (lf 11611185285)) (node (lf 99135754527527676485861384) (lf 1008922871206674484) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852564549) (lf 1153055654555844622) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885804043) (lf 3441021) (lf 2885804043) (lf 2885804043)) (node (lf 130304007577741) (lf 7379472332187444281368) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644899552838074382) (lf 1728700) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449960527) (lf 15838576678) (lf 7449960527) (lf 7449960527))) (node (node (lf 44531361898505) (lf 123158389325852) (lf 44531361898505) (lf 44531361898505)) (node (lf 1107989974287270038) (lf 112155286732828) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9003002018649834406036) (lf 104462731952136) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007723) (lf 846770199440212004) (lf 1007723) (lf 1007723))) (node (node (lf 1302679) (lf 954870336271843392) (lf 1302679) (lf 1302679)) (node (lf 1564831) (lf 7822338308443889827870) (lf 1564831) (lf 1564831)) (node (lf 2056395) (lf 6567806579146423091212) (lf 2056395) (lf 2056395)) (node (lf 3178773) (lf 1044938479052324906) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630683653) (lf 3539279) (lf 1044942878306795588) (lf 4630683653)) (node (lf 15637815433) (lf 1008885487811067920) (lf 15637815433) (lf 15637815433)) (node (lf 5302231115) (lf 9371900854828492554298) (lf 5302231115) (lf 5302231115)) (node (lf 7449927719) (lf 6494019607249497178132) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740957921293) (lf 878304191582781456) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819193999) (lf 7527109335172172431384) (lf 12819193999) (lf 12819193999)) (node (lf 5436465225) (lf 14161510438) (lf 5436465225) (lf 5436465225)) (node (lf 7315726417) (lf 129754184122416) (lf 7315726417) (lf 7315726417))) (node (node (lf 114910844559497) (lf 900827139401121836) (lf 114910844559497) (lf 114910844559497)) (node (lf 11585104751532957909018) (lf 1008911876090232860) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1777863) (lf 936852085713534984) (lf 1777863) (lf 1777863)) (node (lf 2089087) (lf 9002839860469435924516) (lf 2089087) (lf 2089087))) (node (node (lf 972861642219094152) (lf 954875284275494988) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 141300197728433) (lf 7084387488397454164012) (lf 141300197728433) (lf 141300197728433)) (node (lf 15101305037) (lf 846774595876175884) (lf 15101305037) (lf 15101305037)) (node (lf 3359007) (lf 1153055656434892842) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3408225) (lf 1099009163579523182) (lf 4764803079)) (node (lf 15772000427) (lf 8265060158517142978576) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 7600977402648716738632) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 1153019371074240532) (lf 7449976939) (lf 7449976939))) (node (node (lf 918813498284261508) (lf 107212584681496) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12953460909) (lf 7600977376260437671960) (lf 12953460909) (lf 12953460909)) (node (lf 123709085573325) (lf 127557510332520) (lf 123709085573325) (lf 123709085573325)) (node (lf 7852679221) (lf 12752224318) (lf 7852679221) (lf 7852679221))) (node (node (lf 46730922074131) (lf 113254932578339) (lf 46730922074131) (lf 46730922074131)) (node (lf 9224227824150619963546) (lf 1144037459110920220) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973385241) (lf 846758103201513484) (lf 5973385241) (lf 5973385241)) (node (lf 9408965512754617893054) (lf 1153051257985663012) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12550627475) (lf 1144030862041055299) (lf 12550627475) (lf 12550627475)) (node (lf 55530505183301) (lf 7822338316140471222316) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345474257) (lf 8707745985290935238668) (lf 141302345474257) (lf 141302345474257)) (node (lf 3195179) (lf 8560172052492199690288) (lf 3195179) (lf 3195179)))) (node (node (node (lf 84122371432583) (lf 3482023) (lf 1153055658985029712) (lf 84122371432583)) (node (lf 59926403915789) (lf 954846689523630104) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 116011094343692) (lf 130306155323533) (lf 130306155323533)) (node (lf 893029) (lf 9003074038853966594068) (lf 893029) (lf 893029))) (node (node (lf 10671497359) (lf 107213926793244) (lf 10671497359) (lf 10671497359)) (node (lf 31339638579221) (lf 927828389891653660) (lf 31339638579221) (lf 31339638579221)) (node (lf 679955) (lf 140753864646772) (lf 679955) (lf 679955)) (node (lf 8523800679) (lf 129756331606096) (lf 8523800679) (lf 8523800679))) (node (node (lf 954846693886673028) (lf 900827140340645946) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953575611) (lf 1144001175226843166) (lf 12953575611) (lf 12953575611)) (node (lf 680011) (lf 134149814779916) (lf 680011) (lf 680011)) (node (lf 3514795) (lf 140753326932006) (lf 3514795) (lf 3514795))) (node (node (lf 999903581552459926) (lf 774698303697944592) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630279) (lf 927847081589604404) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 17181032462) (lf 1892547) (lf 1892547)) (node (lf 3211583) (lf 846777896961245234) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 1335443) (lf 3539273) (lf 1153029269094957112) (lf 1335443)) (node (lf 161635054706722) (lf 7084324422609508073488) (lf 161635054706722) (lf 161635054706722)) (node (lf 114912455614601) (lf 7527136375461634375738) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443580645) (lf 101165002326036) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476770955) (lf 3359103) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884109) (lf 8264916047727113371672) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405532684431) (lf 14161576004) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773485263) (lf 12617859114) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 44533509398541) (lf 837759151492251678) (lf 44533509398541) (lf 44533509398541)) (node (lf 1515577) (lf 139646432870428) (lf 1515577) (lf 1515577)) (node (lf 729159) (lf 17180983304) (lf 729159) (lf 729159)) (node (lf 17114816755) (lf 6789194542823244169252) (lf 17114816755) (lf 17114816755))) (node (node (lf 31337759285257) (lf 1008913531800387648) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581121) (lf 8265069173412979130398) (lf 1581121) (lf 1581121)) (node (lf 1810525) (lf 8560054939110678544396) (lf 1810525) (lf 1810525)) (node (lf 3375385) (lf 140750106214442) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074084997) (lf 3473749) (lf 140750643232836) (lf 11074084997)) (node (lf 127555161325704) (lf 8264979093723850162192) (lf 127555161325704) (lf 127555161325704)) (node (lf 13893214411) (lf 7822320312737077985344) (lf 13893214411) (lf 13893214411)) (node (lf 15638257863) (lf 9002776801278559600660) (lf 15638257863) (lf 15638257863))) (node (node (lf 42334217805837) (lf 954852740864573456) (lf 42334217805837) (lf 42334217805837)) (node (lf 104465417191566) (lf 9371783742546483036184) (lf 104465417191566) (lf 104465417191566)) (node (lf 5436465169) (lf 936845485086998576) (lf 5436465169) (lf 5436465169)) (node (lf 1657385143260479568) (lf 101167015591986) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 936845489248256140) (lf 1008913530458210348) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 105016045559979) (lf 954873077803057180) (lf 105016045559979) (lf 105016045559979)) (node (lf 2023635) (lf 1098981672299167752) (lf 2023635) (lf 2023635)) (node (lf 14093884494345342271550) (lf 936852087592583204) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 972878684850651272) (lf 954876376337989667) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1153027620231151800) (lf 7379562415175108132908) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1040479) (lf 846777894411108364) (lf 1040479) (lf 1040479)) (node (lf 3490079) (lf 1153019372953288752) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 8707800059272789360708) (lf 10134560903)) (node (lf 15772115115) (lf 9371873810140984098832) (lf 15772115115) (lf 15772115115)) (node (lf 100344827939107644646129676) (lf 9371900862525073948744) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040960235) (lf 1153022669609173012) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828891648401540) (lf 900827138058944536) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12953460881) (lf 7822347312344609701912) (lf 12953460881) (lf 12953460881)) (node (lf 123709085573265) (lf 134154580099188) (lf 123709085573265) (lf 123709085573265)) (node (lf 7852564533) (lf 15839232108) (lf 7852564533) (lf 7852564533))) (node (node (lf 46732801155093) (lf 116559171977268) (lf 46732801155093) (lf 46732801155093)) (node (lf 12886450362) (lf 7379472335485979164702) (lf 12886450362) (lf 12886450362)) (node (lf 729161) (lf 90169349013516) (lf 729161) (lf 729161)) (node (lf 141304291655872) (lf 1062942977795899430) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 10478164980977407000588) (lf 5829855753602429288464) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681115943859833552900) (lf 8265096202707324796972) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564942040) (lf 8707908114877520871436) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3506477) (lf 8707800048277673082928) (lf 3506477) (lf 3506477)))) (node (node (node (lf 84122371432581) (lf 3375481) (lf 1153055660864077932) (lf 84122371432581)) (node (lf 130304007577771) (lf 711652307498156056) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898132676) (lf 1098994316951322636) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315497005) (lf 93469494558756) (lf 7315497005) (lf 7315497005))) (node (node (lf 113810124955787) (lf 107214866432028) (lf 113810124955787) (lf 113810124955787)) (node (lf 64324987412501) (lf 94561490010140) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728659) (lf 6493884492663606050824) (lf 1728659) (lf 1728659)) (node (lf 2089207) (lf 130857453863016) (lf 2089207) (lf 2089207))) (node (node (lf 1677910035) (lf 954865386523361338) (lf 1677910035) (lf 1677910035)) (node (lf 1581247) (lf 7822257243650597011486) (lf 1581247) (lf 1581247)) (node (lf 614427) (lf 6567779557548658819084) (lf 614427) (lf 614427)) (node (lf 3227913) (lf 7231916403891613597738) (lf 3227913) (lf 3227913))) (node (node (lf 303139) (lf 900799095143366672) (lf 303139) (lf 303139)) (node (lf 13490512007) (lf 918844280247222324) (lf 13490512007) (lf 13490512007)) (node (lf 1925283) (lf 846773496498749454) (lf 1925283) (lf 1925283)) (node (lf 3408193) (lf 882808893003563058) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p37174 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14b420a51f582b607828f9c06f034547c60dc81bd007a47ba1bdc5c906f547be2e48381228201740fd51418b920e048d0914103a2008a1bdc37b210d46be07d90aaa31f169c8c747b78ffa2014450885f0f6e21748d781eca24313e489051eda31e060443081ed0f8320243e051eb9d923b8c1818e86a3d316dc27285dca3cf169c2ae918f034a479642c87a3910a1e8a8f1c67b20fd478644a88930e61477e3fe88051142217c3db885d03da15d42e8514fa29e07b28a5d14b113d47762e491db8722450a8ecc5c7071207dc2cd8750a347468c3db51d78e421c7c30351d5808605c400c80dca3a713f438f86cea3a3171c39183950ead473e07c84a28a2f13e42dc8516a39b13e428b451387c2144a8e5c5a50b761ff442a8891074e174c35d8730a393187434451c7886a121a8e2c0ad03c5470e33d8734a38313e428951bf90be21728dec1c903c146ee0f091b9a2a61e828a2c1c3030245140f6509ba13606928dbc181230546d63db88a123671ff41d351b18d261b0a8d7c5230ba146b61cc9148a3571a843528606a35305748aec4f322b9469e070909f092a070429781eaa34b1c64397515f8b7e457a8d1c8a110a946862e48381233f065c0fb515f8ba2215445087b7113e457a8b0c5b322c1467642f87b303c145962ab84f322c9466e1d2919990ba217c4025167a2ce20ea8cbc8551ddf228444f46698cd23bba8cac10f03bd45be0b2916ea3270e348c8c5c9032e421a8b0c36d22c145ee8bd87b2a31f15742e8518d8e76227c450918b8ffa0e928c4c3fd0861461e857872ea30b225444951838b820da40e781eca303225c41e8506a2ff215c842517d908245ee42f889b0e5d45e63469177817245d633d8d72a2e7225440b5171a15e421241ec885107945be2d6916d89e6154428390bb210945ae2df8713228e1cec8b4c89322cf225445151658a0e06948b1c83b112a1e828b0c5bf0e26451c44988950f72228c8afc1ed0a621cea8aec507107a22143d781e0a2b71cbc2e890afa15e224a8acc18f0371455e368872e8f7f217c3df5155a16207828a9c8950f59454642e885f1111453e1d2914d8f6e452e45087fca293063c37f8316a28f1c4c397514583c21edc45087aaa287062c84350e18b8643828a0c1d303ed084601c8210a27f16e41f08514a27b0c9c2b181a88f9b01cc3e6888d0ef544ee39191398dfe1d4289bc47d01b944d602180dca26722243d3c85f0f4d44c61298364a25718ac895512f84c61a22896c6250d1144ae28886ec81bf199404f828b04c1036e06d800901bd44961059124a25318ac373512780c61532892c14d21c9448e04b824ca24316d428b511f878e115c1ef511d84c60d9288dd0eb0f8520464298810a2331f443e1511788d611f42ce5115829a444e0218170a22318f4303427d84fa09823e3c3ff004508560ff8265012e09243ec887d0f8e0852887c09302220302886c5670a99442e025851102f119a60258668a213197c344510783b2075c0114785911e1e12882c8a110fd440e3ec876d04411d9e3b38004a203075c1aa47698ed2001287fc6290d110fd61e6847b07e943f61e386170a060f7a3ccc2070092086a23cc79910fa1e1a234c47908d216723f1c797111a1f8a3d4c1a90ef31de43d447e58fca21f43ec50fb80ca1532871c3cd07e91f563ea888d101521ae10390e28fa322343e6476d8eda1f423edd0f90cb21f6c3bac5e70eea21aa24fc3cf00ca127c3208402a1f3196412546638d0e198633086630b3943de30380230e0243d60cc831aa1e71b3437350f1812a099c12447d7911e1f5a877d0eb0f0543b61e6804d0c5e0fc23cec3cd009a18bc1f9421f8402087a3b8c1670ee21e72875c88d0fa943a6332868aa1cf16e423f44898a760c6a241c4890b12120a3c4c8530f11439636682f2844b0804112466f90fa1f1a055c66f01560982871c62d0d9a0bcc005821a90cf1db443385e6a1c316d42b285dc8d230a7c346c68d0bd61a42110c20300b2088286fc8a10f6d43763108652a1b71b745ff50d98986193483450d79e820c1c732422380aa088a86ac2430476188c32950d381561672868c3a91106221440050cf910e206e43b881aa19b170c2b584e70bb9432e3268a84a19319345b650c78b8613e42b2854ca18b170c26b843f0945430e04f827d01a9430633386a88e4f1c9c39286068867074c01142238c66088a216c4330a6e10b2334c3cd0a2218ac1fa46678cd2199c2ce50bf8ade06ea85ec56f037942ee42b90b9912a20ea85bc1df216b20f444287aea167169c0ef85cf21631eb4857c89510ad116e21b845aa15b111425448359abe089c6b247778eee20d2295c5310a561cea855c5c507fa10fc26a84a2a153094c16a82c4a14f0ff425350a587fa170c26d84a2a1471c8c3a950a18b8613842db85daa13f171c37f87230eae0aec1ab509d8352426e3db88a10f3d42662e081cf0e3a07bc84bc73b212b1efc42f88a8a127072419b41bf8cde16720dac1bf0a7606d21a9c349015209821a8c3530b360d42848c19103a207f2847c2190ca208f2846c61f0ca5422e19183a4a1130b4426580b90249421e0ea81f6a10b16ec2a885a10ba1420e2d184c908b536162dd84d30aba1752050c09d01421672691c1ff0421340e69180310056340a691cd85004e348a840c04301ad) (ReplayFast.packedGroup 6 0x2092409c8a1108d1fbe45087ee8ff71fec409478190a61e023cdc86d0f35179e44685e68ecf22343b347f5911a1fd22f3c8630bcd213643485e6909721942f34583909e160a424c8510b05211e4258582904321342c14533908e14ca3b9c8490a6510f6410843c800b1dcc002476b8ed6001298ac6f324bb1c740e7925ca62718cc11245cd8b761732988c61f0dcd07b62e081eca61f15742e7c5bb0b9d4c3600c82f28a27159c2dc85128e7f16fc39f51e98b8647a287ec03721f9439610590e4a147171c85150ad8b8a42b210dc20704350fb61e683ec87e70f341f946cf89fa1b3a1a9c20906a5054627f81508bc3170c2f045df8b86177a2eec5c30bb9176e2e185da8a3713e428d451589f2145228cc4f90a31111e1e8844687df0f341f752f1813a42021f8c3cd07e1128e2e284a28bc7170c2f14403879e100a130c20904c112962e284a48943171425044a78b8a129a254c5c509511d5e2e387568e9f171c3a747538b8e1d4a179c20b05e507ee2e481fa83ef17240fb41f98b9207e23a8c5c70ea11d562e38754a4af15ac97851d3871a495a37cc6f923a5037e10480de8157082405550a18ad64282848c5c921214c2e07d90c4a6130e5c0fec5c903f94c1e0f5857f09214bfe9828bc3086210bc27183d325fe2f02982c3fd09ba10c294cc4bb253203ec5e153038d1a4c0633d8f08a5ff19ec21b8458a5fb10fc24247a98f52218297dd21b0e154be61cd8584a5a3169438986f325a14aae38e873b032e4aaa953c15f254d4bde2e283fd0a994bd618283071e6501de0dc81bd02da01da979c503198146063719180a5e3170c2db84e10bb94bbe94d8bb6a5db063c85f52eb8b664b9294dc5b32379206694d8818a5d3226c415c85f1055460627985b323014b9e420889aa2e745cc41252e583860782971c7130b661cba8adc5bb22b5463e0c781baa3031cbc0b2918081e316ec8c740eb81d603c401152e182fa06048438b5ca477158c2d9923aa52f16cc94b52df8316421a2e8c5bb0ba14b462ad92d0a5bb1c6490f526f830249ba96dc1a922661c3296cc5b709ae11fa8a1c5c322854b5e37987130b661b7496852d58de61c4c2d992d38aaa1b6c968c70b1102224e44a88930e5d4b3e4408706a59b17040c081eca59716b40ae91bca59312d495052c7899a1b0a8a5c153239944160a981b88747452c1d1482da20a20b2962c4d908fd4b0e4428818a58347940d047b590121ed295fc5ad02ba06848dc91bca57b02240db52358b7e1c7491a52bb8e1a21fc44fc8a10b7e227c39d52b98b4e1c740e4836f22bf457c29192b78a42425a95ac6ff0b8e1a4c1cc8756a38f1afc2478673238d4ace2ad871d06de457a8e7c5c907fa13748e752af8b924aba89cc5c9073644e2958c5c90b1a4abe1ce81f6a14f172485352ad819e008a853c109214d4aae2e4836701ee07ea954c15b0b5a4a9e3709164a54b16b40ae9164a467170491952a3a2a61ffa950c3f90829493e2d8924ea53f1b1494ec88325372214439515d8b5a457294cc4c7099a12ec5e08bbf21562f0a94bc16522b94a5607280e70fce1dbe00288530edd4a4e1c58eeca523169c0e191ed8b8247b2947c18103494a360ec84430b3948e62e392388f5b215c44a87ad03c54a2e0c790bca5131bbc943c18f0a994a162a481b68f1f454c3c747a590361e92941c883110a49c2940c0fb214949ce93988869083217c420479590121e5293fc8a1105906ae31d86a8834306ac29181a0a3b7170c8ed527d9dde21ba93dc5810ae6078293cc2ff03c149de279855502ca1b842d685068a2713e4289513f89f244fa93ac5bb2406466484552738d8621d643b8874a4e320041d5520b8aae482a42ec85d10be20141d5526f8e321bcc92e526d8302453a935c15d03c1453e2e0914ea4d3451c933c70b062b0c54449514d86d206041d2914d230549968c287fea4c716cc0ad91f523720692930c38f24bf075484f9256a4bb0dbc84bc5bf212d496e913870aa31b16fc8c652598e26495291dc4f302ba48ea92bc5c9032e07540fe52558dba487a929c64d082949460e491f4a49f02e40ef513b8b8e44ea926c43f0b3944ee1c78765227548062dd85a50e26480241dc5ab1075492e0b285ad0dc24572924c3770b861d6489d4315912a2202189c3130a960c52923c7b310be226a41dc7130de613cc2aa86db1075491638c92438dba1cba920d1f70e0d425e84b81eca47f063c2b481b8a47b13cc91dc6db0a0d48e61c7913aa46f16cc2b186db235148d6379836b231948ce0f6914d075148c68a583a6a45f054c0f0519f8ad2145a2c2c58d0b0a467a916c7651dc948ae04490bc9077141c41d8841112a217c44088a311361c1c39c92298d561caa913d0b9110101de03f80770045489638c917ca4471b8438551f1865a47c2910c6f322d5487e2dd855b0b4a456a3f8c8950fe14876440870a8d431a8490c521b9dde21fa422c8a1108a14ca90cc6f90dfa181a767c64d1d9d201e4048806a42f0e743ae5215914e20ce43b8832a427057436d9164a107420c908c57f03c5483e03781a8a41b0b441d5520b82ba0692904c0db017235e2903c0b91ae5481636e870aa407156c2d385d0a4031cec8cb85d0a3ff193433d904aa10f17241ca9086a3fb157c8fdc64d0e1917362ac84cd0b9947e627e859ca3ef)) (q (ReplayFast.packedGroup 6 0x287c9ea85b724ae2efc037856126f62f14870856509ae177c5e183f90eba193420a881521be49fc3ed8b5d0736065c0fb81fb0b36038495a8494a6f72a5498f9257177e15843768a1f00de2c0c91d864d264620fc297937aa63f2a5458186ed143e2f1c26991f510b21e8c961884727a62f142ae93d50b724f5c5df806f0c9a105429693cf263d4f5e54a8b03178e47d49e98bc50ace44fc0a9931ea7ab1bb450f8b03178245e606d9178a7a72c0c54a815d178e15743768a1f09a64cb29e8c3250e15496e92d8506a79f1c1c0a99360a79b1bcc3498738a7974b9c39553c9a6ea229a9e3c48f242a1ce29e2c7a326c54f0e3bc889ca783152c0fb53bf832e4eda9dec3f901c64eec9b15163a2c6141a9ddd2c308294ee622e857d0e554ede1cb81f6a76b16ac0af86e30a0d4ece0cb86ff07360c5a9b0c5610da2146c1e9841726c2104a9d8c52f03514ebe2cb8486a75b010404753ab815a121a9d4c6ff07361d5a9d3c52d0e154e9622e93a390521ec29d0c05d011d4e7e38993898de64e223edc18101c61f6a9cac67b27294e76047939b802605c29ccc39d272f1c8c3a85395817237929c9c8330f7945960af9164a72315740af9172a71f1c4c39c538d864a06949c5c5310e154e2634e8738a70f19142175385808603529c1c39706354e062be8738a6ff160439d537d810a0f9c215537b90361052891c56522454dde2b19376a6f31c4c2d986db22fa48ea9bbc32525ad4dd64198492a6e71c4c9b8c6f30e710d3e1a7859ca6df07540fe536d803205c29b5c03b09014da630f908d26cf17d43725365a4fe12529b1c7bb10621f6a9b0c52f0e0a06a29afc011011d4d7638e935b8de61cea8a5c6d12295199e333849d088d4d661fe84a2a6970f549a5535788861202900c6f324014d561fc849087df01041f753538db64c2e3269240a533026c06e46eda5321bb425590e1178a4c2c5e08a950d1a130c258867b177e2f0c2b5808b07fa4c1421586511606438c0ae804b1c454cc686f9330a1f3066487c530ba5321bb48f4853724ae2efc25b930b17854cce9998838a6a303ec25250b78b66057485b923aa69f03ec0a0534d8302070c0f5534b8b421b6c8429349a17614129a0c5a70ba2070c42a9333a1be07aa94ccbc725321bb2995d1970ba14ca685c88570ba14ace414883ea2e71684370932a9107215c2e746ed8dda220c2738bbf0c9a137c5e183f909ca2f0421b868d0cf63c243ae91730e464aae95a8777891e1afc3bb8878a2e70d8476f4bc9882245cc22c4883952a2f1c2ae92b310aa216493f8eef0f464ccc5e481a300ce220a5e4c17d0a5e14c40c08b5d23262edc9558bc907361bfc0fd81f701c203e42cd8bc326821d5a955c5bb2555220e9998a95178e4acc42b915310aa437c2ae8b030b4e220c994531f90ae454c94d8bb723264c7c5ae525387f2494a9a3c6f3268b1c4c39d533fa4f61cba441c1c303d6220c07080ad267d4d0e33d86c0a6532d748c99328a6831a4c24a533f85ba04e299ec8970e5d1bb63768a95064a2ea299dc62b07e14ce69138504a66f10fc25052e187f21252376d2e121c22f1436d8ef90dd31bb42f686e8a43b155c36d85ab0a0e459485c853124394cd621b8490a5c34ccc9708a94a5df15fc24852e1978e15742d285cf1df6215c42c875f22a61e8c0d28b0325c24bba999ca951606056c5d4533181c207aa997c60f1a454cb62d086db2657173c85d85068edf1dbc42652ff8ace146420c92fea65346f45db53278dfe1d42992c5b323494c8e2b1815d2476458e8b181a2a6431a4c1635317a62e1c1a98fc1c30b664552983c847260e4c3c1e986d10a351e5e3b38796a63b19ac130531b809a18bc10d5319a2a20baa98bc52d08214c3e326870ea60f4b0c423864d082214b438652b38ac60baa937c437091d480e8a98868a3eb169c98751ef88b215f439851e780960fc28efc0f723a5471e232859ca3531a7424741578052055c03987690ef9469e1fe8428a2db054c28b5145807a010428a5141833201842a6513782a61462891c5b50bb5447e0248518a1f3064c01150f1896219ec22c848f24fe208a859c38b234d427e2de91c68fb716f498340778ad201da101c2030fb542660cb91409143065c8f748958b76479a447c5bb23bd22362e09144910b16b48d447b78b761eda441c5bb216521f60e7926e90ef073c959486d8b4245b2434c5b323e921961c5909e90c70dbc84c42118c36084242fc5bb240509f6104827c90a7080489148518c26447a427c29f226d202610190f08bab080c87c41ef8b8207ba10ec20104390bae2dd85d4840b0814175424d84060932124c2030491093e101824e8497080c1254251840609421edc3c707b50f761e383dc87bf0f1c1ef420f83fe083a248c5bd0921141e27985068a0b13cc28245d38b76174a39dc5bf0e7507ce2e081f283d717040f541f18b8207c239ec5bf0e791ce62df87388e8316fc3a044978b7a125a24ac5bd0929123e2de848e892716f4249421383fe084a3f5c8090fd5212642f88488ee7217c3b9479390be1e4a3d9c85f0f65207642f881c8ed721f43b5477f90fa1dfa425c88f10951da64478768901b223c40647c5911e1f12414c87710511f7643b87dc8f2321dc3c84533910a14ca423c88511051fa644287e8904322544104825912a) (q (ReplayFast.packedGroup 6 0x538e07680f3004551ee022947a8d431d443508752a9c315742e844018a76152421740f5880203d425154df811610aaa6ec60f1a46446411254db82122d320c8c1d1032207da994c5a1265153663e583daa9af1c2c18a8734a9ab0604a2e54d38076035aa68c43709254846908845ca99f155492554cd84a60d42a65c15b1c4153260ae8e20a353130c21b83f92351531e07b81f8a96716dca5954c58aaa157c56851d98eb24762a61c6dd1cd14766a6185df0a7214ec8ec54c38b1a162c1c493c107121d42a60c5bf0b7a297aa5fc15b1c4d52f61c281faa97715ac27385e2a9731934781546986b651a2a5bc1c3259952d6423870ca96713942f054af8cf652baa58c0b90b62078aa57c7190e6152b633d8730a95704240fc54a98eb23c3aa53c5fb0d15111e223859ca94b0e1c3aa44618b520f5423054a38dba4b72a50c8491135527e3748f0ea93b16ac36d917da2fa141aa4dc7210ead526683b900705fa3d4aa4bc66f0f0d48962ab85ab0dc648949da54958d021cc2a49c53b0bbd499e36e9266a5a31b7496854918dba1b6c60b548ba916524ca488f7ca92709941388d9aa92309ac6d5548b9e42522c78b548f84ca09cc7cc548d84da3f32a45c2671b05522602494878c5a086a213c55b084d426e0c0909b259952162b985d08c7f465c2e744278aaa158c572441d884e10742a6463d8c7e18f42a654838c5a1baaa40c82508b951ee314947aa8ff019ca3ec645047d51ee14e821aa8f31b842d4925aa8ef4b9c8a35475862a451aa39c6dd25f71c4c97d873aa8e31c2ca37d1510b9d51b62b188470f461c3429881a4a8d73b0417e8e86a8d30de4a33c25306ad51961da85dea8c715ac2ef5267a4ce4912a30c1c90b66078a684cd471a12046c6f5545f89a6174a972c5a725c950de2d3943710bd4a2e046832f251550bea178428a8bb056c44a545b8392078a8b4c71306de4c948b4873aa8b346ec0d15457a4761c4c36d917ca17742ec93b517f864a39720bdd15322fd05d60bd800b02e9515628388430fd60c22a29c067048951460ae8894a89f0424855544d8db61c2aa25c5ad286e4212a24c6db0e5d511e0709320a88b421485d923a977f0cac5df5195a30a1ee28b1c377062520e60c081c30aae05742d691630a0e20e442190df0f6a46540f55333839248da991c181038642dc91d9323021e4ccaa21c15b064a2252a20c2db048550fe02280d48eeb0424163443d80fa008a034c867087900163ba8069000950f63899180a877179c40550ff8cca43faa1cd0b101e150de42b915325c945568aa80f0a86b16242ed54338d9a1baaa18c4c9099e2f2aa17c04121c550b61e8859ca7a31b749e8542b86f20ef2a14c4d71611509e1c386a70ea9509687a831305da008a9ffc62927bf011410d53d38de61c2a944c2db0479194632786510c0d45661c38750909b213440883da9fb71c4c379872b0e0e1aac39c4bc5832e0c6a5e1c0e327a6124a5e0c0e303d52efe16d83bc976f19ec5834ba986fe0ef23e5c7fb0f951a8e7ed85031c991a7e351869f0c0d1bb61b286ed17822d7633d8b038d1a3b7a50fc55f07f216f40e180e3092a20c441b94010f8214a40f546ed943e495c5df8bc521c2135c5e183f90dda2ea4581856d0b6a177c25593df0eba1b742af864d22b22d740c592df037a2edc0339325082a207444d5159943e495c5df8bc521c219342af86ed22b22ea436e8b030b660d9426b8bc307f216f42b68153095613e42e181c303c23b8c64a8edd0f5e4ffc9449400a8471a743898eef263e1cf4070836703f5506e0e181eca833100c2a651c38dd2416a8acca1f0dda15b49ef9158978b506c5e08bc52832054c5d485550dc616a4283883d112e470a959c8910e55118628292b308c1508641588a8a83f489c383541d8e32204aa00c847258614cc386841502fa0c7ca00541b943e495c5df8bc50aa62ea43718b032302160494b5419978a2c0c5d483650dd2505e37181651cd1505629988a4a7b74f6c0f541078802041c86254138c3e4234a08c5f50dcd503e2218486a81b42c42e8540ba37e1742a04c6cb0dcd501e04d80d4a80b211c38554038e461d5aa00c06703794ffe31f908ca7fb063c0de52ed87fa12825e3c08d065e4bb250fcbc7143e054c5818ba90b4a156c36e85d127af215c99fd153230a4cfa50fc765178e169437693d70ad2156c2e88859108e4b0c50f8bbf099a19349ef93fb17821a3433d907327d613c29fdc5b90a2e145436883d3262d287e5818bc70b4a156c2e88857230a2094376876527ae15a489f808d17821a34263867b20e6287c3688734a5ff15f422e4a1f8dda15a489f8bc10a320f4c210846125fe02e450f53f9908e4b0c98b53f7913646fc2e953f5886e204a9f9c54b03714fc61fc926ea6534ca428353ef83fa03f607e810300454fb63828ed0a7d7021c0da53e98ce6121a9f3c08703794f9624a81150d851b3e17786cea7c714dc2a481baa363038408a91b109514d4e961884726a54f8631790e2a7bf0cbc37653dd9066216a9edc52f09214f66257926ea7af2f145818bc70b4215442e88857217249dc5d453d58d3a1254249852f27a715fc0f553cf87fa13b298fceef24fe2a56389869d0e7214b424a46eda63e1bb450f8a9509a2132c5df925717814dee1e986d123812a5698f8a950dda) (ReplayFast.packedGroup 6 0x45aaaf7c0fb09ba4d62af6c6f30e3a1a749e355eb8cf61934261843707f21ddaaf4c6f30b521b6c8b555e78ad6136c2ee55e58dba49a2a3cc56302be51e2af1c1fb03f214ec2c685dcabc3065c1cb81faabbf137c25395dd8a6e1772253c0fb0d4e129a867d1cd2b161b441e9870f219e1042aedc4df0bba14dc29d84a30b324c222fcc5f9041217fc35482c0a9d31bcca7455d98b5e52ba9a5c559269545ce2ad9172a61f15649874c5989763162107c60f041d55661829558a91b0994a46537d8ace4df28b0c1c322c1548e2db9522abaf062c0fb5539813e54e2a62c56329894abe0cb92aea76b155c9da421183fe0842428c03310a120ee2df883aabab062c1bd558b8aca562aae9c71d06d64d6a909c5b324255536196818f2a9957462aa95c6ab430594a25515f8e260db48af47f3866e1fcc3f887bf11465682ae7d1b503dd57362e684cd10b6572e43a86c4a21b13e488655c9896a0fe42474667a1be170438c9183039e14a440940a78b3a029c33352698de649a220dc0610836100a878c4370b5e43c2ae3d24b0b024602ae2c1d52611570e21b954ea9bf0f341e7856729bd57061bc83baab7f1b74adec6db12c545f6371917ca93b1544a4e49398cf619f449c55bb914656e68c2872aa84312c4a1052d9879a0f4496c55b78aca16d48e055b587a20f3c26f95b381f6128aad8c3cd07a216dc272847eab5f0f341e7856b09ce537aad6c6db20f956562719594ab570f3430085ef0ad21b9c8e055a9a5ce1cb2ad3c6db279506b60d6854ca0d741a47ee86af20d556967158e5d05ea38c285ec64d11bd100620090bcab4754bc7ca4ba985ae2ea2ad0c1cf2b3f0dbcacec73b2b3714c40f65599ab2e3e3c1398f7aab2f09941368fc2a50f171c27d83cf135f1bfc94349a7935e12bc26089a6935f26bc25a89a4ab2b0f341e780890ade10aa6cccda91b8209a46cc5593a3ea42c4928559182be056c489558f937a26b41ea89d884fb027c13e558d864e540a40cc4b72542206436240ef81de111425153cb8b564f2c283534389964d0aac5c5b50a29562605b80b916c1561e1c5831a910b155c4424735859e561a396c72d0ae61cd2ac3c67d0d814cb62ad932ca347174c8d181eeab0b15cc2c091ecab070de406f43f5808e189c1fa42238402088a649d1190425324610482610bfa008a646cc8d192609946484ca5991a32941398c92843f087c3ec5581839e4b32abfc7810f9155f632c824caaf74b0c95052db83024b6aabcc10f00a601c2ab7d1192add525ea4b80c0843f1db410f557780aa5592abac5c70b861d8aab9c7c30fa2087aab8c10d01ad55be02c95648497196412587c2aadb1f0cab5c7d1043955a688d820eaacf197c35455658c6e0892ab1c6830c0d558602c9312aabf070c2d381deaabb156c17547ad8f5a174aaadc56d0bbd55661808f46aaaf00ac69155558062348aaa9c385298d55462b691e8aa9f0fe425a8490aa9b15b40dc554b8212474aaa4c2df0775542e01d81292a15551e18082f71e395516aa2830105ee3cb2aa2cf3505f63fe262bc4c718ad316625884b718b1315e25d84cd18ad550e32f8686aa83389c74983011da91096212862100820fca230c55308c1028e0a580a3004554fe2ac82eaa7f3157c32693f8aa7b12ec34e953d0e72148429685cf27ba123aa9ec8a7115220cc8df848f0a3e173a03fc56900fe05bc0db553b9b563c8413b8fcc9e0b0104310842507e13ae67828eb90d723bfaa9cc283008a0372a9bc64d1215486e379921aaa6b101432955339fa63d241388dd4aa633d046e682711f953e1e7958f8704d636daa97cf3f04d6372aa8fd52f2a3e366c1368d82aa3f09bca8f552f9b9e3d0c1358f98aa5b002400c8172aa57007400780dcaa5319344d543bd85c20ef2a93d527099a131c4d25527935612dc4e3502fa05e0cd47cb55258f2a2182a91c4d70bb5548632690508fd71b843f5551f84ee3c5a7aac0a12709220e8a988828fd749dc0b288430fd60c2a6c4cd891eaa09d4792551d85fa39eaa8dcf271b1609d47ab551985ea3a4aa37d46f0e193fee16d83c29f7f50e49284f2f9f7e3cc4139900a9cab00640bc4e4f814210cc06a4e2b9c9e395479783051c55395618183011ca9393e7fd8e4f060e3ca2a8bc04302f154562d880bf03c9079e2da85650bbd07760ee857503cd544e2ad85d0aa23168c2e7550f8b46131c2e7550d808e542e04d80d6a107215c41291530b4e420aa84c0490a354c6632284008f2f01240268514879317c4006860302e21b9c8e641cd810208fc0228142839747ec5f3416980524b340f8857b038607340e580530a6605a41e48796a3f7156c266931923f5092e875824aaa0f19f433d8baca903520442b55058f7a20cc3dd85c12a091e962b1864d00de06a43d28416aa0b038c1fc85330aee1242a81c563034953f62d794fcaa0315f424754ff908e47f2a7ec7130cf615942da90e1095610dc9cf88a3104a461422c937b0e55508621b869d08ba508439c54fb8d9a53e631286e6a9ef15942da94efa38253bc8e654f59dba1acc77054f38dce18ac28a54f1a39a47040a694ef809605c2a76c58b0b1a0d5aa75c64d1db953a6389921b8e16486c39c54e789de13b489fc567227d10ce02180470a2903ae0c880eb032b06440fd81f9032a10caa72d2190ea9)))) (q (q (ReplayFast.packedGroup 6 0x4c5a868d0d10e1541c633d84db07fa15ac22483232c5658ec37486450d7a41c4a17862708515c9e191962aae4b0db49a35723908e4e2ab18c3692c615c861fc8bc8ae3f1a4ca0153c98d3a4f2222fd2e908bd5c762598490ae370fe421b84c31122226c44c927f1056207443a849108ba4a84362971981c202b40339717859204e2b8ac56522415c4e93f852d24dd5c462b583fd09b610aa3e3c3cf0f8d5c3e8c2872cada31b74b6853b9904a46149dc570da73e1b745fb570b82a6562ab84c34305815c1e3799626a85f136c1fe856b285e58ba9bdc6270c3a10a2387c84725861c3c9bd8410ae0b1bfc1cc8756a78b01bc07183f9278a44f2b63c3270ac61bcc1b696c6ac6758cc440562bac565882b81c82f106e46143e092430b0207aab80c64d2c755bfe1ae8b02ac5b1704b1656fd8a4a2082b16c43701c612ccb1681eb0a4a20843dc40f589be03d2b7dc1530da24482b7cc0e121491e963d291332def0f4cb7ac6d12b6d44ce2b1806f0c9a06a489987088a4f16bca6b872d0a4e225c423870f2dea10dc959864d18395bd63268c3cade7057c8be56f18dfe0e643aa56ef8eba079ab76c64d253d5bae30e8652acb316bcb2c47cd844601543e6561b86ce53320d2c7650ea105a619381810ac61704379836d0e261cecb0d88a5115221fc3cf87bf0e1644f40d286db02d15ba61c582c6ac37437c777961aadcf0b7415f56e58c9a130c361556b8d4e2b823bdd56b0ef55b8e35f877710e614b4a5a529d8e124a7435f56e1886e49fc409852524dd5b7eb6f8c2506da30e2b6fc36906de3152a3ec5630dba1cbc44d88970f4e1fa442381a706161c24033820d28f95b762f886030dcd51fe2b1889b112e1e9c42381a928fe1c22a08c5e928215b6e193914cadb317bc30086e6ad4717a4b514e739c9639dc35c8e72adaf17bc2fb8652adab18f432956d3865a5952b68c6db18315b3ea838efca4b7155492d56cd8b82073c38c844cad97524478756c986360c4c37d82f2a7c301349f05601886e580445152bb8de61c741b792baad8f1c2c43f90df1dde4dfc96656c589ba4d3ab61c0492ce95b060a682f2ad7f43b4adb533b8aca448499d958aa04b409c7e286b920495af633f96bb859e02ec6d754a78bda529ab5cc66504c15ade103820905415ad610582ed21ed5ace777935aa72f1d641be93970bbd572eae58898ad630b04189824705d20cea1e2c3c507760df43ad56af829a0d5291ec55524795ab616d83baad571a9ca0156a98abe19342619240ad4f199434356a58c3a194cb51c5f30d0d5a8616b965487ff14e429d831680fb0ffc03e842ead3f17ac2fd86e6ad3b038c248569bacfe53e2b4cc6cb0e5217aca0456858e265a12b4bc759264f0e0c99356959da25a4e711819f1a395a46189831b03260bcab47c04721c55a36b3f966cad1706045e0568985ea394ab43c6ff0ea94ace38c941d25655a16add9346ad070a5c34656818d9a5922b3fc5ed0bf61a1ab3ec2d7077559ee2658ef6a83b1704a0e4c5d8aaa157c62e56798dba593ab3bc4af2a2159d6314821aace703ec09f567184b20d5ab37c673054d51ce3799472acdb1894372566b84a60b12b34c5c507fa4432a3cc32528f1599e12982c0accb0cac1895663898213244f4566186fa428ab2fc2a301b1597685791a4acb7211c9e95645ac8a2242a20c6452881596638c9494891314e4244565786de4d72b2ac37f0775594e0339440aca31a0405d845cac9f156c2e88859108e1e8c9c653cf885e4f3c216564d83d6038425453978a724e5ab25c3fd01dd11368c290b90b5e155436d8505089a58029a4c4c107aa4d242e756498c5a1b9ab23c6a70eae165c25284a907fa13c2a4dd54329361a1ab22ceef268d590e340872ca54f0c94953444d889a1caaa20c32b2881097e12f825d21ed479694791e529c159061959586ac7f14e429d9586ac7b45140db563b8dba5884b1cc3150e114ce636d9338ac6f0c8c1938aa6a4bb060492e5635874a453c3ff85812c6746149215265a4ca1cb2953d4790a624a9ab18c5af295e49941d3562f8ad6136c8c4562d886e038c0f5939309214a7e94f870cac5749941d5518b86da462cb0ed0df1dde5872b14c2cb0755589e1b6914f0b024632b12c73125ff15cc97f562385e60c728c5c32723154a9e2d492a6a4671bcc1b683a924661ff42c0889e887b15ac26d83fd085210c4020843cac431b74b0fc67b0e5958761b6961ba6b61604966561986d60e8e1d195d2ac2f437c77781ef0b024d6ab0ac563064e1c3296dc56325b5584e21b83f92bd9584636e86db17f1583e16a90f904aa0afab06cf8f0e0a3ecab05c2610bd6086ab04c3cf09f61532b03c22f0842013a7ecc5350a8206da7bfcf7f04ea099c7d24f7f9fb209bc7bf4151831205429f9c53927e5581610583189c8f3f1c7e885031c8d4a1629b9284ac070db41b58b68a44715549114a5d8996131c2588a5cac0313cc2d488208cf32444489802287af130c33c83d708b11c2638485210e1d57fe37985af0dba45aaafec6f32bf71a7439f921529a14ce62d485550c9a0f5499c870ea83b073ca0e55f9831e021cafbc32f03794c662aa86db0a0a1c3c1e99318ab4f1554ad355f5873257ce37f90ad831e0cbc18d4101820242b2af4c36b2bd1524e0fc81fb0b1a524aaf8c6f306da) (q (ReplayFast.packedGroup 6 0xf4c0f087b10f6a20a444e867b23df16bc8f7484fa1c2159442783272e325d0cb555747a48e078aba1c1c30b5e19ec396889b0f66078c0f080b902a62f1c4f156ab88925aaab8cc4ab09ce5c62b93c67b0abe1934b8d872cae330e3c37f970128061a4c33d872d0d7e49b643a8898909f438425581c30b5e112493696ab09b619ec427872d1466226c21b87b3105611640f083d32e155aaeb5584eaa4db070cb93971924d95cde1fc864d0e1d5c661b390e109ce137c25581c30b5e1bfca0186932e4e06042b197370e1221fc44088891116437c8a987a7100e07ac0f1913d2e320eaab9bc5af0cf6193439694d72e6e3002b93d0e109ce1594b80870911024614b0f57018c9a57e455353a78b5e4e9c2ad85d12bcb5c9c42b55818406094c75353a7a74e16bc36e95f100d60e7cac096ef16ad56069d385af0dba57c4191806b073e5c1cac0875f2df62ba2387c55f0b6a159438795e4ac7720c424753a780d60e3c37f9403039a4e9c0e1963b0d4e43842b285af08920e7c33d962111361ecc0f181e1015a054cac5912121da5a6cb80974186ca3b7ab80c4eb05b2094c152563b86465c1c0e190e1095616bc27384db2e4e1ffc1d5867b2c420b4444d87b3105607840a9958b07a6106422c90c7086e063c4f653a7871e1bfca01869306464384255974107565d0c36e86a72bea5c04b10963b0c9a224444b8a7124fe211c2b193a724dd5c06191970116795d0e87084ab09ce136cba195f5086e1b74191962105a2224444b89dd24fe211c2478563274d5d0e1688a02ae831ffcb93d1852c415c1e0e181810ac6498ab7dc32f1da95b9624f854cabcb433c3d7922e909f16c4427558183ce0e7c3ae547f83861594191908b229e1ffc400853122a6211c38596fb03c15016326855f108e1c3c29691fc909f02e40f1844ba2a61ffc906406b80d6213c2d7844b0b96156c2e8885510ae216443090df1dde461442388072e4a50145f68c1906d25604afa8aaca80b0e7c19186dd248a490c1d2870b186e1c441b386ef0349112e427806b0dd20e7c1af9293182e2fb40e783691dae50141938aad2516300c2258399183150165f6973f0ffe4a5e8c295d8a5271b747714cab86ce0692427c06b0dd20e7c1af871b8db63b8a36fc3690daf0e6476b406bae8201aa318c36d252507361cf913a80d732ac0e685af0dae070c36f8c17180625744b0844b18320e3c37f9403098619ec32686930d7e18c4438887910e628d48a991850f4e211c0f081e30e5a1cc40a980bd01661b4c36c87172e5e2ab40c081552c2a44f437a806b0edd112e2af895d0b5e1704379816906da1c4cb9295f12e8a2ab484b88a3114a1c142b685290a5e4614410940108961cc236fc6e9039a32ac36b83230dba3b4c19781751c4a056cb808ad08daf2cfc58d83232e0118c62d880b905a2078cb7288750f6105862d881c306461bcc1b694052e0e422c8c686d70dbe06140c387fd0ffe200438d8eef22a6211c39f81e103c61c343188161109d32ae0e686e9195605d42aa86db1c4a4a5cae3815d2e262a9a94bc6db2bca4a9c191933914e132ae2aa81cd0dd21b6c78792970386571c8b0915d02a65cec2b68cab28fd5c4e261883e995732ac654818f071e1bfc0db94030a9a450432086a7080551fe2248c0707aa063c77883ef036d4a5e37486db039a112494b8b1507aa3bc41f68621274b193478052978db641c6191832f1da5213e059876e842b15543709296839b4a2c10a85af20e2305c58d8aad12ba070c19381810ac605a48a78c1906ce1bfca0186930d4e19ec608843709625b8c32291bb146a139c866808b05ba05040e68ef71db6050c076884ea37702e49d294b09d4b3b8c783872d06ca0a547525071a51608540ba86e9073e0c8c36e8f0f1c4a3b8cb9d836520e2056cb93963b05a21af4ba189eea0e31b74771832314ee060433d962105aa3c1c752c29b28fd113e8dd958c842b4a2c0ba86db06661ba4224839f1c4a41c4af2815d22c2058c7718ab106ca0e3c37f94030cf61a4c783872d29360a7c14482950536224435386090c3a189c6bb8ea51d763a4493f8aab1e023bc422782150d7a124aaf2c44914d60c9c0c096c7163e0e3c37f867b1e0e1a34a4d82d5043251fc39650718db616a42aa95c7254e0c8caf28a7914f60e3c37f94030cf65884b93963b20e21a4ca6b88910d7a5c4c53a57458de60db4389918cae87139c77c573b873e5cea94bc1c3252d5d062d1855b0ba2215477797250dd20e7c2e5974122765b42ba0c39f0b965cec787573f86d20e92b9ec36921154cd62579334ae7744ec3af57398abe19343c354af8cf6157c32694aeaddb157cb76487b8f2a21eaa57d71b295d5aae37f838f2d555cd61ea9734a1a30db486857378a5a224493f926e907f16a41ea864d107d5c7621b971cae6b15542d48504a4671b341ac50d18de648cc29190d0ae671bfcb8bc38f280520fe2af883e8377063c19781baac4f0384b8b540586da1bccb1383a50a4650144005731865e090ab97c32f27d55cb62d79494ae470c8c0e783692e465cae291914eae5310dc071971cae470da40e783232116453cb9188008f0f1bcc0e7836f0e3a4aec9ad88a3114a1fc4423870705f20cda3b6c76d0f0d58ae1919234a62f15ac26d85da905b20b4385483f8a0a20fc85c881b1102) (ReplayFast.packedGroup 6 0x1a9c32695f5155658fc25b83f923d21b0c4f1886f01c64d92059c3670dfe500c34992bd00fe02cc353864d16321c2425b83f928e102ce2d981c300d601fc95e83670dfe500ca578693073e1a9c38786e91dc60d94afa80b305aa060491b8ebb1d4a304435c86bb07f251c438440b39da64a1406880b28e1f070c87084ab09ca57d494281810c9a1e9438783f914654a164f19285155552be34986a70c9a302425b83f928e21c24a3ec327271551c643f888124fe4614247857d278b15c439752bd80fe01ac95e83272716495cafa9636a71757d455452bd86ce1bfca01807f257a495c3538c01162a495c0e19285145e55448f48aa70aca48dc60152bd86ce1bfca01807f00d62ffc3538c09162e45762b581c3250a28c427390e1181615548ae888502a62aa495ac18f25794a1616880e307561ff440090df108e20b40f552718aea1742867c6e90b2e162ca0483e924e101fe867807f274d49c6312847ea29f1c4490f51338b4a1742867c07f039941c62ad947095af0e3caf946d784a60afa0ccc181278901feafa807f0dba5c8c035839f03322c9492b86d6959f057c90e40b389ca0b8c77c80b31d751b5e1af8b231dc6199e3269411211a3b720ccc07f0dba5c8c191806b073e5c1c1af8ab71dc6495ca08908d29d62ad203fc6dd03321ba4838807e8833201c421425d8dfe0c7203fc1990dd201fc566836700d61bfca0184190d261b7419181751c4a097492b86d714e2277435384d10ccd1b5e0c0815f167e44cc5024667a98a29dc53a8a7113ba16ac1fc866688330e7c19186dd03321ba47698ee300fe01ac1b2817505c6389475d825d09ca034477c80b382861af4059425d968e057c5394199959a0d9c0cc928b0aca438427c85c70dfe063c24c9403218e190420191412bed066636b856521c201fc3918acd06ce1b74191806b219e2b3c92b8a730ac64a3c0a9958b22420f34315841907ce1b9c30186cd0d92431c0cc90f9220e09741ac4acf8646438456b8acea19f1e843d18779230a2004445872d075632ae35c870895af06042558acd06ce0c8c37f94030d265c6426b8ad705a21e941d58b3d0ffa437c93f8bc295af158c2da8565064627fc501864d280a0fe44008831219e0eac2478153059215f42b8947c959f438425585b50aca1c8c4ee8a7105a25c1432694050d2621cc36146d78dae2b3636e8323074a2004423882d2c6a15d48a7482d8a464e2a36bd0e109ce137c27284ab00fe01ac1b385b50aca0c8c37f94030d262cec5a286d7280a0fe42b8963a8daf0c8c59d8b45280a0fe441888970dae123a03fc6dd064601ac1cf95d12e0e01fc3748ee31da60d944168acd0dba41c2566c9ef05a20b5475d482d905a213e2b695f8905b2b6492b84e501a20b8c56881430c9a02ce11c8f0080ff16cc0e18323256a070c1b380b300fd1f96a0282d124e112662e386ff031e500c24c854c8daf15f4921466781c61b7419186d7092a14c441640b38b661c8c36e832306124a2c05943098d4e5c12059c56509f2171c37f818f28061534320840322820c24942407f86ce0c8c36e81c32e0e16cc03f80b30cce1bfca0146dfa80a2002333d0e1095616cc19197070d261a9c33385230a3e157c36b8ad724ae2b3a36bc0e32e061252333c4ab0b6a159419197070dba199c2708ad705a20eac3fe880121be49fc423938b1785199e19197070dba0b441d587fd1002437c93f8847280a1c2c5678531178502ce87084ab13d6495c26b89e92e6e27b203fd0e1095616d427290cd09be02cc1c790e10b6a433427286ff031e01fc99d830982a6078418e87af05d21fa418440b3959a5cdc56b406b80d602ccba44439873e0d7c36b406b80d6213c059843913f22c441689630887302cc1cf835f00d6213c36f8449073e28ac05c867b05a235acb7f8edf052e3ab219bc5692bf101aea57884f0b5e01ac58e855b0ba2215442b90df0fde461465581cf06d21c643339183234a596419b8339087210ec0c286d3040a1f941264cab909e01ac0598b1080d702cc1cf835f295e1b7c059839f06be32540e185af109e01ac2e08bef0ab61744a1b86ff10aa215c430815322a6461440381e3296a1c446559291074a2a8c18f923ea96b16bc40984510e6152be03590e109ce137c42780b30b5e52d45888b19295e2c52a5ac0b3073e0d7c03590e109ce1594427974b296a0c9c22497011dba19ecb528edea96b0da40e190e109ce1594b9f914d229e5c0440085230a6252d2ba5c44917ce19ec3268edf2d4a3b72ba4c39f00d65bbcb95c75f2ad30e7ca3fc35f1dc94e9e1cf93a699570e7c65551298a2a44a48e653a786be48b2427c0b3073e0d7c42752b5ae5651fa427c4490dba3b8cb4d867b1dbd02ce427839f00d65bbc9d385af01662c742ad85d110aa3bbcb928b1e8167213c1cf806b2dde1d7c9d38ee506ca098c77281c30b5e0ccc95a855b0ba2215c8a98825230a131c33d81e323de3c2439687310166185c144829b0e2e3a9c7499569049d4ad63188c1a909f073442793a7256a01aab8cc6a709d54ad633d90e109561c8cb8c89f905a25d0c43892b50d815d0e412918523de5bdc39657198cf6438425585b50e46137c8668b19162a4aae21b83f90c9a4aaa427d3a700d6213c0e656ab830207aa427c1c30b5e43842b284ab109e1b4489095b702a6))) (q (ReplayFast.packedGroup 6 0x211c42b91851dde169403587652472131c5fe8efb1fb61374b8648958ab644cc42b918500d6225456195d915652256ba985670ab65964899831f00d6060444a81532ea25c6460f92dd0da24734baec58b03495d563688518a96b215c8a981c30b821c64a5a9460acb301ac589445b8ace16940358a6f29c2215c8c2882510aa437c0c081cf262a59640f58b390dda03840d282d92d8a162c09c814116661454056845aaea75d54ba9575b966a4d2c5975755863e156c03586dd2eaa5d66b8392d725ba2b2c89d8ab2aeaf038409f57558dba16940358b3114de2cbc26094e120e2215c37991851672491489d8b20aea70c7c0358b13154a2fd45f980f12ea21d9491c91fb0de62ff2ba8c85722a62c4c0e185c106be2f9438c9461192a52d2ba7c5f30d110d4e3328352a2cf4d1c8b38caaae9b226c8df8b56ae971a4c9b955f38cfa57cc2e657498c9a1c22ba2c6731b3209bc13a8f7aae7f0fac240509d830242740f557378db64b72b79c53b11d9449e2d596f280cb01948935723913646fc2e651ed8b4a47b222dc3d30956116a8f2c5a523c95c660c08c1f262a312aa26c55528995c3e36d9712ae07193453852a3874e4a8c0f157018056084ab7fd2312ba54c4ea42935a841f083c88c9312ad9757d43ae56c789ca4382b1dc5b12c755a362c490a4ac7702fc0f144798b3606920b3c16708f2030a3f9c1cf0fe558de2d596358db646923b8c1470ee158c63b28ed4ac53133c09341a58dfe0e640d25627887e1364242562582a651b2b0ec55b226619f436d95f3ae1e215aaeec2d51d7952d642a8857230a52d2ac2c807074d560616883a6a9d719f477e47b190361ec23b8c7710fcd52be16583a6a8fb16ac36d95f0a8e31a9c0cc5369816e078a77ccef926d23bd29f8c17d06394e2e33d86db26cb3c24b468f0ea6630b341d552eb8cfa1cb295ec43301ad0f9e22c96f70e55013e1f3914508661e5c0275285863e0c4a8dad1b503d949c633d85b30172132c0f187b10f6a20a444e9624a47b12b49f847e382ce1f8c10250dba3565c12476c6ff07320c6a38ad28f23724baa0b4d0f9063901fe2ad836d0de60604b0e958510aa49c484b406b8e2a01fc1cf88ed2e4a22a48df806b0ebe2d5c0b486e92d9505a6b9288a9237e2d5c4b28169155e228c8a99745063e48fc58e815325d52d5e2ad913280d723b438a807f00d60e7c5ab90db22bb16dc77450db8ada5c9445191532e8a0c7c0c781b902a64bac58b4ecd82a632ae2d5923c96af1c5403f839f2dde2d5c36d91612d8e29aa5abc95d02d22ab2476c71500fe01ac1cf8c0f11da28e45ab875f18363b342ad913310b21e8c6558ab121b60c7c91f80b3163d436e03f871500d6303c4768a39073e2d5c3af8ecd1836156c89988590f4632acb7d8ab099570c9c0c0913d2a0601bc0a9913f180d2d5e03f839f2dde1d7476648ed80fe1c541cf88ed0ebe306c2ad85a52266215442b885910c2437c8a987a3100e2d5c5588ecd163e32aca1b831f1dd7054c91f4ecd8dd25b447874cab80fe1c544768c1b0ab644cc4308807073e1d7c76a85a510aa437c42b915310b21e8c5ab832f15612d5e1938181227a019c58f81c303c607ac1d580ad2c4d23b603f806b0e2a303c1cf95512dde2ac460c83270302484c58f471580fe0e7c766875f0e2a0c8cb7d47158dba01fc1cf8ecd0ebe0c8c56697451dca5c8c1b38cab0e2a06042b1970706be2d5c1b29133243e094c16a88550b024cc415f47158dba0c8c57488ed157e27cc2ad9133243e215c42c88610e2a3a648c28847100e1cb438496290c1618ccac08aa099571b7403f839f1d9a1d7c1918acd06ce3b94ba28cab0302158cb83835f16ae0d94899921f04a621542c093312dcd32ae574855b22660b7442b88591d7a46144238cab0e593b3603f839f2dde1ba47664ee98eba556a766c39f0dba1d747874ea587c210b26f7c70917ff0c54396494f8b56469221cc0d1028502ce0a9943680ff02cc03f93a6833316dc26b95dd266d01fe035807f0166066421c41cd85a2038cae7419986d22fa492b85b717ce066487085dd0dd22fb429b81cd0db63be20e6c4d1096e28ac2538bea833312ac27284d714562fac0cc95f5154502ce05981cc8f4b135c2ee470f89ce438236fc56d0bb902ce36f86db0da20e3c37f9403016601fc03587a50d4a0c9c382938b1dd2495c32995f512a62ab236fc0b3071e3bac37490e128221bfca01807f0d4e1b7c92b84e5211a3ba43268c01145e0b440718eaf056a37ba36fc38f0dfe500c35380b31dd61ba403f806b18122c5ca3e90e1095616d42b2915d074a1b7c5ff40b3839a02cc36d86d106ce01fc0358ea5063e0c9c1d0938b24ae1c8c37f86cf28061c3c4a74ea586ce02cc3d2c7230da21bfc36794030db601fc03586a50d4e1e9492b894f0c9a3a94afa9257129e1a9c7668aad182228d425b81989d9b16dc2b295b7079a0fa48d583c9803e0f22752d25723d213942b28c11096e3b3477a96eb046a08e477b81430cfa03445d8494f929e254460191ab12a70fa4adb47a58dfe500c35387230da21b3c34986db12a625546058c09235643842b285b52b6e12ac1f286210c4e436c275864d280a0fe477e88312a0e125412980e12dcd02ce95e836700fe01ac37f9403295e02cc18f832707421c3e37f94030d26) (q (ReplayFast.packedGroup 6 0x1bf60a9929a82775544628855b09c602242b78efb027612ec0708c4d03d64c140be85310c8a48ac18f870c88231ec402c806b158e5b1c02c806b16062b042af87b10b722b2453785a5038644cc42a885710b2216c86f927f1dde454c9618875238a1d9432684cd1e063bec26c8ac507f24e7c95084111596019c1e9909f0d260b7409c8ebd01c21abc0f78f0906ce5bac37e875496071ec42dc805900d644fc8668153159250dc537490590ae24068a992e48f7703b40a047b18f76213c3d848378dfe0e3c18e47b1906e01640358a6f0f622b1a41fcbff0e0d1ec655287b125ce49da41bc7bb00b201ac41b883f158520de03580590f7620dc41fc5652bf120de87084ab09ce137c41b85af15825c9c56248378b5e1b4436e95b707a62fcc5fb867b0abe193421b97208f7701ac3dd88371892314436d87650cf64d9241bc7bb00d6156c41b8b31188e571c5fa483780b21eec41f87650ab601ac2e08901038644cc65694b5106e15bcafc48378ab644cc42b85a5106e48e448286db269211343898c42920b4f6461f49018b4a156c59a975b011215bc26385cf265a215c42c81532172211c0db81b5063e4c6241fc76500d62b0c9c58ac6906f308c9a58c1c904f1d7c77247bb80d61d943dd8c4917f619ec36e8f092d363c3a3ddc05900d6156c8998857230a0cdc3d8cac32c422a922c1c6270c4a4702293d23f02a64b92253c6dd1e1d116e18f88ec887720dc3e081ea82af019c950405980b210eca59875d02ae0c7cb7991e882af01ac0c0815700b210ec8f485652e0e484c5fc443b82ae070c91b806b08760c945fc832500b201ac87096ef0956139c26f845b094e2fcc5fa864d064a2fdc1c786ff086e0fe4a0186930eed129e33d8bf488b7016487084df09ce12acb77832502ae158c0c0806b094e116c293864d17ee19ec87084ab0b6610dc1fc971b0eee2f2434983d32b6e1b4439587112e09149e33d90e109be139c25585b30386170460e8c3d0e320b8c21b95d92e8622443dc96e1283a07ac0f6869319423254070836705120b1222dc5631876307c622864d07f2116c992889b0f66207494d819f0829129e37683610cfa2c0a21dc15700b201acb83843b17f2055cb8381c300b2060403590e10aca16d425584e709be129c5fa8bf317ee19ec3269405086e0fe43dd877726c607b434980e106ce42a2253d0e109561bb49d18bf4887716cc0e18563030210ec6238c230cf61c6439888951122226c37690df0f661e9c0f594610352038405680672c6110ee2b190e10aca16d425584e709be129c21d8153239a1b449928897280a30ec33d8526894f5c1c5f2445b8aca1b4438291212b6e054c1e9929b0f62104221dd29b23724a3a1ecc4b72541055e02c806b02ae47a4a59925709ca14dc2b2875d07b21b6c597864d1df212dc2538b3287b347a42b28b3482af01ac598806b02ae2cd49538b1282af01ac02c815716424384b7784ab09ce137c3918b310cf62cbc9558b3282af01ac02c81570956139c1ec8b350db62cc441f8b2e87b301640ab84df09ce12ac38c81cf00d60f64192965887b32cc42da85650ac606042e085af0cf624144808b2f16661934a02843707f25b8c41393630b060f5c34d869708b2039407384f509ee0f643b7415780d601648708b3502ae2cc436d85ab09e61c640e781810b8219ec22695a725661ee44408817033e10d421b81eb2d522ccc0709359165d055e36d85ab09e61c640e7806b0ac6060408685c1243a2cc433d9339089a241448092b30f721e8421d81eb0352014c0ab405980b2158c0c0806b0b821d9465695b308b613642718c4f18820fe4a3f923918aa1bcca0a939e88b7016422d876500d6465491c96cdad9a31528cad5b300b2116c2d981c30eca01ac0c08c250e323b941b080d105c63bec09f8ebd01c21aec0f591950e6156ce02c845b0eca01ac624867b1e121a34ad996cd22763152b66d37717f556ce33d8f09195a16cc0e18181184a21f4aec8ee518aa224414a828921be50740f581ed086e03841b38c4f0d4e0b129d1c0bf0d024bfe44a963b27464bfa44ac5b30d0258ec3c2d2470e61116e0358b3680b3172c3b2805900d622540e180f110ae454c434818110aa437c0f580e11dde4a441b3923905ba0b1cba58bfc80b3172c44a845b0eca070c2d380f110ae454c8e284490302215486f81eb10b21e8c2b18d790126038408682dd1d3204e402c8067043a068c3e781590f0a3b94061945184c60d8222dc06b0b96066c22d889501e2215c8a981c310d22fd244ac5cb0ac6066c0359133112a2154a288765195a56cc91c8b38ab673bbc2b181810b824e7c3798b33108a136421f83f72b6551460358b210ac644cc42b91850b4a4914589445b912a156c899885722a6116ca2887651daa022c68f819f25c958c61718138a8a322542ad913310ae454c0e1886900d61d945f993d98cf6193478496a51e05225622d806b14de5964192963088b7156c035831f112a1b74bac9753112a022c36e831f0b4a156c0358b3114de53848f292a710aa21640a98b3524fe211c2b3845b0e121c2c59086450dde14b4379930516722ccc1c7971f27b1225618f855b00d61704b2c81c32266215c44a945115862b1cb66844d15661c4c89d8acaa8a30604a288bf8912b2254ba9806b17ea156c899885910aa) (ReplayFast.packedGroup 6 0x54caa6566b821257829abc67b0b661c4c8d491e1105d1f1e93f90df038659aa07cc4df01f1013e044856f0b720f8489f84e3009e10ac0b687c701924d5aafdc4b12bf55f5ebeb830105f63ff2bebce5f05ea395abeace2705f63b1a81fcd41081a40faafec4b12bf95f4e0a581daaf5f0de4bd74741831e1d02be8c5a10b46169c5a357cf876a3c22abfd57f042151be2ad946ea90316bca4049058ab624128d1c1c32345520621b84af0cf652042e95157af5654940924249a2ae5c5210fc21f04915f36858929aaf973b2c74e83351d7d45462ad864d0b9a4544383405d837a06e402e803d01455f269f580870f3208eabe3c4ff09f205e2be2c601001e0bcc0bc93f3062d4266b1e94bd2f8a4262a5ec18b29795f1600980fcac7b15a40b7963caf87485424a48838b5e02e44419460af831834111977f87b620343e7553baa765dfabdfc5230a5e10520cec5610a5e067420a57bd8f6a22748a357bba00a3d1c17a9018a32f55748cb95d2913f1c4c1b681c3236a0e9c298889ea45749fc777922aaf73158c193870a960716cc8a9918525362c0c8d257b78f56224494d93251607054c58154f38ad216e4a798516af6b1d640f357b385020d0cbd182f30032582abd8c093018538b671682ff1e6d54eebd8953b04e2373abd8c27704e636aabbfcf432efe54eabd7c2d706b60eeabd6d27f21be57328d3c4d5234d5eae2d184c90ba54fd62de85a327e95ea673d902b06023d62bc0c14b02e15dc627c975aabb70e7c02c53818dfe1d5a915c495092614b49c040f981f2576c2c4858d094615249844741865a48aa24bc4bd2f0e2154bb8978083e307c40f7852f0a6215fc2c08497242a1d02bd3c18b03f55e96391874eaf47002c0048343050209842fd82f2af4310341ed579f9daa3aac1db8ec8af3b0b4442e945eaf37154c8c054438302510abccc5a70ba15e5e3ac83beaf2b054cbc9c19f26c15e460418022af1f4f1cbc6c57728015e2e06d9206af13073c1b481eeac9b05f42a4964ca3af475c86d5787a4fe437cb8d57818ba60bac2b89780a7270db4977c4bd25de21549c9578590ae4614bc1c5a52ea105460eb81508d9f1bec3674c5d8ab6317250fc4b9143d50062af9400a16716f485953fb8abe4feaa12c38b28494f9625f93e4a363045c8d853078abe4c1a727c4f91c9d4d4e2a99352a71b158c9c6515f8b4a457aa82c4b92a0959762d2965d22655a762d2880eab3f073c77790df0e3a567aa42c36d0d3a1cfa9c9c0e3097a521417585750ae2147c0f793932d395e06291843aaee315d42e9443b81c610ec249559b8ba64214bb84bc381c612f4a4285d306ce21543ab90df24fe1a4c5e15585ab0a2182a42c4bd0ba64bbc42a489391261ffa44fc89f0ff91cfe86f8eef0e7a1cfc2c0959a911f0db43fe8805111e3bbc8df94850a555dfe13a8d82aefb1b8c975577b867a0c6abbcc67304a60b64153577787a20f3424356b585de5ad2700c7130e6135366a6811b1c0159662669658a3cb15748f252efa4fe437c07181f103de14bc977519989a64662bbac6ff07323be486d5199a3320baab25c4dd2c955aa62ad96a884bf0e2c16e94e304760c4c12182bf05de188c12f57738b4a4912bb8c4bb14b550b627d942caedf1bfc28b83e90a763be48eb4c2b978e30aabb6c4d305d55dae26684d314855da678d8f5704de362abb3c18f065e0c62bb2c5ef0c021baabb1c07b03755d862d29146aebf0cbcac3575b89fa1baa0a8c2ed02a15d6607d84d9094b10fc25257538e321694899880fa15e1cc23cdc79b101d5d4638c972f8cfa1cc2902c32324094b4619292d0a49b171492653dba4fe437c2c0857d27b50fae1f58514ae4f038c9ea57218ab6193495384cd10b25894983571f809208eab8cc47708d612825e1d719097a2f0ab8dc0e32e354c2e037930aae372f0cb8cc52f09295c3633e86c5859e1b12914d2290e0d5c1e36d8706ade710fc26a92ecadd30e4c35056e386fe2efab54c325251d47e6303872723f1529637f94a4acd710dcae6c0e327b5489e3709277244e1c22482c5a7120a173aaafc64d2b9950362d3940d2abd507ea0f8506acb312ec61e50bba176421284ac6a7189907ce84a81f2ac631a74599470d8e1a1c1c18281e0ab670e2c18e54b582ba141a954c181064a4aa298cc0e12631507605080dc8277022c171813aa82b130c8d4869d086e0fe441893c70af214ca9ecc5a102be1b84b2753a385ba08ea9c5c26d1d3d4d960158615042532568c68c9507494d660a6934b809205e29a4c06708294ce631d82c0a6331a4cb745313859a0e9a982c323064e29aa963c2771d6d4aae3db83a6a54f133417552138c9a4b1a8e2c153237946e60708693071659aa8cad40b100942a61b683a50ab642a2027c56f02de013a890d22f239942a63fe88051dde46fc989509f85da05e277cc20b063932563ff915324f5310e15a970497ff1edc1d24b038da25c521d0c3a11d591fb658f815f16a91ec63538b4c8eab082c104835088730c24619413b89c610e202cc7b100b255443b2813b0db61404a4f44118bce0ca63f6832880b301ac02c8a6f02760cde2aa95c7154904ee3d8806b0822554419b8c51166a156c2d281c32266215442b885921be3bbc8a98847238a1d9409d8c3f099a3bec26c8c4d273e314c91c972f1846))))) (q (q (q (ReplayFast.packedGroup 6 0x4c94448889b112e227486f91bf108e201c42f882d18ce0e948c1836717365d7c56e856324c6303abafc32f106d2a560c7975e8f83201c906473f86da1cfa3d6c5a7039202dc3d647bd8f8222ac3de883301c62a52a1ac56b09b650d4976581f865a0f0a3e5c61b07ba01b63e58210800b01b40025509809a5422c0ed2af0b364ea2c0dc0f72bc1606619686ff063548c61b69230b02f0fe425c8494aca310dcb2852fb8aaa1b6c37992fa8e77070c8da83a70a621ff43ff8eef22a649ec39d54958b665252c0ac36d2521604e36d9328b02306040e1836d212d03ae07b80eb0866451409c40a7a10e0e54391854b014e07e2bbcd2e90e615cb6b1d85812e5959e60569778869f16cc0ad9678869b0d341a754b58b5a52d2ac6c327105a563299ec83d0b024cf23b3c0af0ece202c1ef580f82a60772c06c5ad02ba077a9b0d36102a606840d187050339457e0e1915eb017491c97158098ed61e34074541b83860db40f187ab21be3bbca0d85312689601e92381e4b00b0d9c16f83c290cb062c43248498e3213cc36d88491136253ac01c7c70f555e863538752ac5301bcb1451eda34a224444d90df237e460c291913287c7073c8f640cf8b32163427183e3019e1202a86c4712a1920de0c5883690a7082c18945e58c1a5e82126c6370cba0932110c7d121d608842f28852a13b070c071909c9a0700b468158018c3a1a1abffc3e12ffa120432f829f0d115ff62dc83e108fd5fee1ce81090eae165c2cd84a90a9207f292dc3230de61b8492d57f98b561b6c91052318e2648c49ad57c381fa0adc0c852c1a58217428cdd19b01e15d3e08781a2ae5f13b428984eeae030bd480456718c66196488155c589fa0bca8bec15322f9566e357872ca987205440b927f230a12442b892449a2335940878d10935f171c4d7548da91a3a02789c26f1e25523e2f4974ea91b3a6c1358d64a8171b6c295441f883e018420146198c325c029a1c6db0dba2dca98ac4770d214bd63799222a5cf0d847564f439e86523ca468f7c9e873c847a182691e2d484636d932520bf4b9c6554e59a0be39627fbcff705f20c0c7954ff79e660bf47fb505fa5ea40627a7c023220e59c2531c4bf2f0d29861a182f294b7185413b95548c27296c7a786131e95296e30d861520bd29560c595c48e07157c25c92c30f464a84381920e94931a74be1939e947b16cc05c8e0111361ecc4159210946b1a7425f8713268621bc502d27f1dde49bc296873893df1bcc8a848bf87720c4a295ca3d0a56298c45f92388a5728d445f852b1492281438986dd26ee16cc39789ef11223bbc9a38367065a3fea512c32b2f5d1e962db87a4942f16ccb9748bf8a5629241958a35117e27bc1928a0502ea056c70f48c18dba3b4a45fca051182298c3798a350dba14ac5248a3d2baa285c19681c30b6622fc8a38a611122226caa68eef0f66054cbd7938f273e28943498a5b2a2a066452a48c18a56292451a875914c2281445fc5b30a56292451e95d5142e070c36e832d06ee230445f855b24aa1744389885714c6454c8c286ff2292078c39682ed015a19cc33e8a2506b60b841558217054e43d412c80228e6711749748732a15f42bca885201831e0dfc8aad5d703f6017429c831a947b455450b8a3d146a528c51a8a61240227bc0c0940b262a298aa05ca3513de0c942958a490eb21ba436e937f865640aa900ca610a5629249008a630eb25a5c2c5955aa4031b743799169140945562958a49118222fc0cb838122aa29848ec8a6324024ac61968836a403281451a937713dd455651e8a35140a07242d3920113de056c8aa52018a5629241c091cb832e0cb40c896c8a1271c6484951958ab64802736d195074d293e290940a8a57293c53183750a55293e1ba8a610b4a39b451e8a4f10ae46149228a34978b0e6437f8bc4949f174c2e6959b098e293c35396f314a939b63918375073e06921bac37500d6285a432d2b12ab5129626b84a4814f029c3ab437586ea476c1cf8a350dd20d7c94948378ada4dfcbd3437593de0c9c1ba8a3d246a472c531437593de28141cf94c314c61c8c1c691d303aa0ccc4f78a05032e07a446088bf10ca20dc17682ef01fa436c51a86e902ea0d9401282170c121b740ad82631cda38c41ba8d230cde1fe2a61d37714694dfe02e81f6a3970ccc1cf8a052bea27bc51a835f02ea1ba40ad94c28a5729842d2852b265628f2295ca610b4a472c2958a04a3970db450b91d32a96038452d959b0d3a12ec91588548a571c4c8e590df1dde1cf4295869d2836296caa58a16a657156c99595d2911f1ff444787b71dde14849bf57f7864e48d28d9c36d0e7e46ca99dc5b5228a4ceabfac0cb01a6008abf9c4af2a224fd442a57f18eaa1c8c37f835721ea441a426c3c710995fbe76b83a11d915fb61bc8260a207440c42957eb9c423b8c1828ec8afd315b42f1468b84c61a2abf3ced7066a3a7ab47c6212d1d093e04a8659049d55beab78212a00b035404e93089ca339447178f4705fe3caa728d0051ca20bf47345005860e0bec80257e582263592bf1d7e3006a00e473057e39c5e00dc79e46c78d8e0812bf0c619060e00d4109557f805a55fc03957df8c1e084a126c22500060932beed50d2a1610aabedcee51dda0eb475e45db8ad6176a907c561241d52ae1c294aaafb3) (ReplayFast.packedGroup 6 0x1c4c700869d140a224249ac7130de612c421b939f0d3a24d49e34a2381c60dbc0e78a229443208c22e4a0ba942576249ad6fd11451cfe49a8bd314161bb422a873f177224dc168884f14411cfe51e8bcb126a2f4c50584550e7e1bcc02c8b5f2286295407c836701c257ec5e6473f97961bb4582873f06462eaa51ec93517a6282c3768b0508aa15b42db95510bba288425584d705a22f3449b8bb923ba2d7c0e1836d01c6288e3de81ee926f0dacb7f493594161bb45828935126e11540358b5f25be2ee4511889d100e28f45e5955114420b4490683a7063e0d9c41b4a3d88aa282c376806b16be4b7c1b0844916b9282e22a8b05126a24dc5058b5f23b2062caea8bd31772288c4488eef268e0d9c9584a238b6649145d54a0b88aa282c5e987592f6a556c5e785b70db62f2c346867b0dd241fa505c4550ada282c5e68a23095612c42ee85b71795282e5828455147a2884aa6815310762f3c87084d714162f2a51ec4550e26554426f8bcb21c219ec5e797d92b4d288e3898b050386170422a939f0d3a228c45388a910661efcb8d8a212aa22f2c22694fd179d07c634e87bd01c607c22ebc67b099628f222ac5d714462d7c22a806b0dd9288e2eb845514461bb451082d1152e464c95795e10b36310c9734a9788aa1bb42eb8a2314422a5c5e982d1064e5864c234a238bae11543768a2317965b1c5e78a971bb62c12511c5d717762d7cc0d8a229777288c22a80589447175c33d84490d1a2884b3d84eb1e12175c22a86ed00d61d745af88358d4e607239fc4490dda288406d82d1017220d46b245d788aa1bb42eb9257153229a42d8868d0cf6288c2738bbb15423804448873f14fa03e40cb8a9b0962508a39fc89f0e7e1ad477b4bbb946a4be48664a2394d22a6406d920713c1175e92b84550bae43345ea868d01b62eec511867b2e812eee34686ed22ee0c9c0358ddb241a1ffc5b08bd716062eea5eac68d0dda036c58389f705a219ec6b98eb7064e3b4411a822704663bf47478e971a3a1924aaa9119044520d66b48835046a2f543078d7097ab359441a8235046635c46b08cfb04464464aab45d788aa1bb45ea92570d1a16d42eb8f090cf6429a2ebcbd50dda495c34685b50bae036c85b867b240e376c1ba50b78dda16d485345d797aa1bb42da92570bae429e6ed8bd68baf175c5ea86ed24ae1a342da85890cf63bdc258928117ba376e1938c6697ab495c3468589160e19ec78485d72cf627dc77b84b125022c2251ac06b14f911568bc8a3517aa16c492b868d08aa476433d90a715421c4c37990b701b6278405c84cb2842376c26d8a9aa16f19ec27380f9153612c477b50a7a4ae1a348ec90a70cf6495c06d9207306e28a2853d55321992f5651a845524ae2a648ec925717b642dc9cf937317aa1a4c26d90a6a16f495c4518eef217248ec5eb97b71777464c5dd4a35a4ae2c1c22a91d9161e28d45b1c58d234128d6379867b0e2616bc2b595e70bba433458484ab13ee19a69cf84370d3a508451a88a702224dd222ac45515d6495c5838a690cd227dca5d870f0eb22c2c5879505107519a692b86690eb21a3458784cb0cf63bdc26d8b0901c64e7c3de88a710664f52334d2572605115692b8455153219a44f08a0b8d1a4c8a334d4bb0e1e1d6454e8aa1107605945484455a4ae282c22a8b6722ea1d64c1c4455a4ae070c5b198390eb21a345ed867b1452139c3878ef717c2057485b86db1c4611543348f0696c7495c5b187590d1a2f6c991c67b2f152d8e92b810d01b6079c6bc80b926462f5a505d58916c6282ac1cd25729761a349808a2296c72d8cc1bd37714392d8e38781c326ee48dc5d84a0b94161c3c9bc8b62ab13495cc1b9175821a036cac48b610d1a45d2c1bc1c324ae16cc389983729621ed444e94acb06f4ddc5d65179952e2c14c1c8a2122f22d7c9918bcf2f6a60dc5e95179960a47645e9917926f22f3a8bcd1d917a62c14c1c8a2121c261249cf8bcd09ae45e45e55849960a3bbcbdb9847a3262ee2c1ccb0530722d7c8ec80f917a62f349cf88a3217248ec5e794fd2d8e2f2aaa9c58d2aa560e658281c3307216d491b8bceb0732c14c1c8bd3272e5ed45dc9333179d60e65829837a6ee2eaaa82d839306d15eea8285330af62f02c01d803249d47ce2b091f2b08b1e5ca4358438ac201bc9de58418c9a2d7abc5c10d2f1550c60e18884898350c451184c1144160fe85894b0837f06fc1ac583d86f20f0ac1dc37f07854e7601e939c8bcb00b42f2501d8cf64072c1bd83715fd50b600e802103b650b2c1cc15b02ba2ec2931c1c30302498a84dc1c3213560de0af815b161501c603884d100e900a60cf802900e960d609a847101b560ce2b491c08cff1034016867f2f8154262dc950882d743f401b850302d54e2e9c58edeb0633a7c1358e86b05f60bc05d80bf13b960be4f580b714e54fb678393ed1df960b678187051da960ae36e89f89cff5a7c3474d639cfe358c1328d5e9cff09c41338e7eb05335ac1338e9eb047608cc13c2630d191e6e13180da82d71e6c0b55825880a023ac11c2631d36036cc104e9bb04609d41378e9ab0473a8c1338eb6b04335946b982691ac55efe40092c30f464876bdf920e937726ec5a54c6782ba48724ddcc0f06461b7463389bb1861319e0359193173526ee4de89bb0392)) (q (ReplayFast.packedGroup 6 0xb4449b800f0bfa00742f78c5d129e4a1c470444b864e112c9654849922e22c425f82d10b7a31ec48684370b524eac424891b03824abc4de49a78b42269c4898917079a33a6b6c95b6934f16841b08c7d0e2a003c2fe801d0bde269c29589d105a212fc63d8c5d136d31ee2b583cd001e0f441e7801d0b6e13842408429085611fc06a8237053e3f2262ec5b30392112405c867b135a035c3438c7a934f16841b08715001e00744d388c50eca12fc62e86d10a265cbc4dc80d70172377262ec1c9264a22ac44d81530f6644fca5889b8934f0f344d2d58b2b6e25460a986d11155253e4ed8f37137516861b085a1129e169c42f885722a646f40a9918512a2528c4b14951879a159c28c86d12649253e2ad891311625db442b91852bb216948d286d10a2624322d0c7150b4212ec2e98857230a58d249dd439259522ae2d9929b0f6a22748d244efaa1e4f7491e43618c0217bc1b08c7d0eca22ac37296d709de54a4ad689d089df1c5463e83610eca22ac25d8c5d2dae0f341e887190b4a173c42a88571dde4614ae995d9234a1cc4ba886db0ce624ec4d489d9136e193483684ef01a25d7424348ab879a253c45585b926461c644d288e91cea25424d2c5b310be4b7442b86d122a6471428d48ab83925b5c38a84e92a4e33a483695290c9a269438c88aa929f5b5c4a785b9122e54dc4d384e920d9253e4a795ab1195253eb6b894e9ceb5b5c36e96d920fa487ca944951864e25a4b908950929f0c9c38a8917121654dc25a906d2e4216e4274436198fa0f34007802106c24e2c4a781712b15253eb6b86010bde1b944a78e75217a239c36d8f009ceb39d43268ddb135139d630085ef0dca56fc780494faa6e232c48983270db658e44a74a0b879a42f4473907d1cea140c83249ad8e3216f421b8a0a86c331f42fe85f70d525b5c1998715079a1d749eb89ad096e1934836906520a20d849f288c709d60b442db8fed052a0a4cbbb53e5a966079cac753d78d3a3c326a1c08f00de350a9eacf571bca09ac7da53ababa6228c8c283cd001e008400e80172bd216bc8a396f50cf14dd61338d78a1cf16cc38c83cd07a24c9439886db0ce6439c4e853238b7256aa967c4fb079e15a44d752c989f60f3c8bdc56f135d42de36d899698fb31f445d981b216d449eac594892b6d42de02c892498fb31f485b938b11ba241c38c83cd039216cc91b89972b1656dc0a986d122f64a6a877c72f230a4b3a85bcc7d216e57d446e50b7933e1c5425f89070b4e564c4a64c7d8e2a12fc4d1871d0d3a4dc445491bf18fa55744cf4c7d8e2a268c34e871d26e2229496188a7106621d47168989114617f42fb86a9021a16f4007801d120e072479b898b01ae10dc05c85b118fa208279bc75d214138b625f855f0c9a0fe485b4e2b801e008400e80170cf2564c4b14bd39e6e38ac17c82fd1c5927267fb97ba938b0c0475f49bd839e0724479451d897626f438c891b03924fd4aec851d215d263e1c295d692f70604b164927921a554445840c38e3216cca30929b0e6200bc04a80c321de55f2487c5b52859238e1b587ea915712bc9fa88552ab91fae38e869d0e791c5648788ab11c6249c96487eb131e1c544bd8327079a4a6c63387af138a211c3d195b70da2563238ad3231156238c2b187eb131e0c9c493890f25921c524e3c6db228d256e2ab9126924f256c4e488ab11c61fac4c789c7121e03c4c0a8855124e3bbc5e9919312f52f4e3f595d3131d256e3f584790fd6263c03589269157243c4ad87eb131e4eac4e488ab124e0db49ba89c7079a08545e9970b138922ae9d589c90fd6263c8c9897b2ba622ac403836b2116256a9d5d375138e4e2e2b69286a6eb1fac4c7890f10be2154777937512f6574cafa89c8a6eb243c42f8859108e215c85c88551dde156c2e59375124e256c3f5898f240a49dc37789c50ad24b9a9bac7eb131e5c9489d89c88fd7243c9ba885721721fac4e2927712b51fae9ba8857230a243c3f589c70b4a13ec1e7895b0dba0d3c47191470ad226bc4e45375921e1fac42f89c6a63b156cc0947eb921e1fac98e88e312b64984991d193124d4c768be9303801e00840bc954ca2fb16d4ad547eb92b625ec30085ef0fd6271437383cd2b6e528c4e347eb8aaa008430082f312f616ac38c930322fa1404bb286e11e6e083448781650fd6527419289c72a9a238a79bce2b2b4a0bdc17d8f36a60725ec38c8555065a449c47152f9a7163a1a973c5c9032e5822964c3cd02a60574ac589c4a56315649645165864a4592930c563064a498a903c181308545e61ad868c94b302fc05b8a58a2ef1bfc3b151758cc2472230cc3030c314466078815b27ad1eb614083432c150fee26987ac80d30fe41fd80688aa7154c3269706a16f4f949504cfb822233ea858d1bf2ab9429eaa28e5a83a7074c98e4effa37e03c274bc69d1409087e319821e9ae31a4c07084a49ac30fe425b869d2a024dc2444c06f0c9a13448fe88871112206c3d3921c9a3b229c9b847f38e3a1fca64ac64d1dfd2f561cb975e97a71bcc1918c94979b0d9493044798736065c23c81f697971bec17783169777063cc0c4bb98ce64eaa5d5d83f2f552d7e05c97ab216207725aec32f247d2a5e19693fc8e7f1744291918283e312fc0f844558e7e4a2c22a41f186da07c251ec4b10cf6) (q (ReplayFast.packedGroup 6 0x24ce8ec898722fa55344c181531075238646688e106c224ccaea8a0b177225dc2b791a111fe169c2c6818b0e2a56ac4c186db097641c49968ce9863e4412505d5d506c21bcc5058986977324ccaea855b06c21c54a5e838501c2575c47f858d0382169c2e8885510ae49fcae1954f12f215f45dc49338e2a24cc1b09193065623644bb84b511fe47d442c92c3001e005cc0d82db116e023c121806f0c8a4ac2499c93319d256fa499c93319d3159c4d5c3cd001e00840b896d90a3124ce49989ab122631ee2d3911912c526ae2ad892127b223ea499c8cb1263239c2ad95c711ad24860ae932891c323342ad83610e2a0f341e7919312ea248446c8327126224cc03389ab0ba2216463d86d111c2260c2b3842f0a321914b1248e1a3260d844ba88d90ab60c9c4d585d110b21e8c42b915311fe482c0be88ff11b20e5c0fb81c111c131ee2ad8361064e26ac2e88859108e17241e797b9105a1bbc0cb910d13064a9447f49ab8b4e23fa499c8ff064e156c1e685a710be4b0442c815302ba211c3d18983227a159cbaa882c926325d446c89770c9a0c9c47f84b52a7e2164a36815b12892486466919306c22484afa8986924323fc42f8857230a169c38992431289247636d89a891e71b6c39648cd919a1c544d589310976156c1b08921247224cc2d2863f273d233647989ab126231ec466834f123931ee4d58a3dabea1d6a4dec31f2c7d26ae1e6800f004226acac5917d02e126ae4d58925137a0c8c48e49bd9356249449788f31bb623342b692d5250e24ca4d5c3cd135633a449749ab86c2248438a89ab0a0218042f786e50db60d8449085fd0bee49243548f0a93571a4c4d5869d126526ae3ac966092ab56c463d89548b4723fc05c89788a4316bc51e44af895e168c290852d0b9e4f7493749a7838621a24aac3cd07a213942db84808a3b480c42b43618e2a0d8428e84bb0ab616942e78857230a5dcc47d48e18b4e49aa28ec3610b4e1c542ad84bb0b9e215c8c2851d2ee656f4992451d8e2a0d8428e85a70ab612ec2e78857230a269caec895511c1269e25d85b90b4e156c2e78857230a072438c97511356269c39888d1115a19cc06897768a3b1c541b085a70ab612ec2e788551dde31f442b9185137a147499293230b4126f61b087151a864b3c2d3855b0976173c42b83cd137a33d26a1d3230b4e156c25d85cf10ae4614adf932499eb5cdc4db4c9d8ade0f341e7808d085531f638e938894170e240cb9818935703c45dc885686c326ac1b08715001e008400e80171416327463e856319ea19e4bda83cd2b6e1b442da856512361bcc9cf88a5108e1774a7e8707121a1384a9b4cf58e2a0d845058c9d18fa0f3467a91d9134a24bc930896299eb1c640e483cd134a16cc2de89d9273e24d445189b70b6e2ee264ec5bd22fa244c0e485b3193a276434e939f126a229445389b7258620cc43a955124ae14ac71689a8993b1d64aad85b7195a26b44db4c7d879a239c4d288ca94170d8438a800f0c0200842f784f30a0231f40b985ab0e321b6c3728c9d1196072499289ad11222384777938911de1d6485096d71415327628086010bde1b9436d8c7d06c21c542fe85f7266633d43ac8c9c99eb17f42f78ca1121a1a1c8f14ca19196003c00b90a12dae242ca9b84b720da13946a188b098fb140430085ef06c21b9436d8c7d29521b6c38a85fd0bee3276354891b0d3a3c2a63ed7d9242126ae38a8917039226ac38c85b318fa57d44ed4c7d8b7a4e7c49a88a313724614991872f18bb1b6c4e849ab8e2a0d8462e88e9122e0f341e88719266627442dc89ab18fa226c3d99461253602b40a994e7090131f648b85b30e321cbc87386d12e5d26ae1e683d10bfa17bc4d5847f090231ee0688688935716cc25584e32dae54a44d58c7b01a211dca75893e98f7158c1e683d1090e19cc398889b103a594c9504bb98b660f341e89153230a078c5dc873098bb245c0e485fd0bde26e42d886870cf632844d649558b4e215c8a9925112a926f68c291530b4e072438c94612fe61cc422b8c9c934f169c2ad85cf10ae46148a983cd07a21c64441946111c21cc405685b927d1253e1c495d68b431b6c4ec444b8db643ba1b0c36118fa1c5427d83cf089616844a784bb134e232c2b789af232e246a4d3c00f00421c5463e8361089616844a7801d002e12ec2ad83cf05d6465c42a891b21be171c37f91b711e6065c8868679272223ea4a7c55b0392217c42b9153129e492c96585a70392217c42b915303c2054c46b856f2569253e2d3932b09f60f3c4a789a722f627624d3c5a7129e239c25d8e2a929f169c0e4885f10ae454c0f08153079a159c28c86d125b9168663e8361089656bc38a8917039216844e8856729be138c4dc84370b62253c96788e92db626f4498494f98fa1c542de85fd0bee1aa44ed87630e3a574c34e88a319ea20822d0c917039216f427985ad0b42276c38e95d32fee228c47488212b2a212621b89b88b43245c0e485a10ade23a444286e112d116862d0928711d116861e683cf18b9112e1b08c7d0e2a0f341e785a1134e21240e4844b118a15ac4a79287115a317619392cb02ba4afc3d7946d00ce4e1a4a7c5bd118e3cdc38e95d32c0222f2225c849129e0b44225893711d24b244ed49bd8dfe4b9a4a7c56b10920b4425f8c7b0896) (ReplayFast.packedGroup 6 0x18fe2d2855b0c7e4dca7f6c6db2e69049616781249e6f126c77d43dd881a0f72447c36d111d3c2e39196e8917f0ec445f4883805a5f02264c4c91105255601c89549de3009cabc49218aa2248245ac5af11693ae62d98e008f9700e43e54e758aca4cea715c2712aa90f7e30d83de9c2f0a1487f47adaf461eb270ac65f2391340e0338d029bef04b4a864df58aae52d26f9c6c9262135d6ada817286a70a241a94d5ba5b205ca6aac3cd2edd354e2af930a9a87214c87b4cf58b7e5052676c4cd260d329e25f972699431554a0f4499871e126264ac5bd2dc13246258961298f708e4b034ad78ac64f424edc559254d271638095b2935301240b843df80720f7a4c3c739242a605a414c4c922ad1e162d888290afe15f43c294b0905316c405c845d237620a42c088990e6126160e193688a470b448da83a70a4646624bcc1cf0b4a4aaa4bbc03b280d25d6558815d163d1b3e39286ce92ab186ca6c82108003000c000956d1a45053e1a2814f21c9253613982751abd1a8e17d82ff1eb10fae2dc83ea82071a8c7fa40a5841206440528c91002e040c0ca4931aa3a38ca052c209001200740528194923b4694596490facc627c42628ad2810b08ec11e80850ca523866aa8d5b05f2354a463c6152aad22d6259965090933ae442486af0d663bf2424ceb70d563ad23dec2bb2bc11c5617d89c48b47065cb6445a19e1a3bec3568f0887ab169c8d143758d4e5fea1b0d5d90185077e27295e280ef05e4011818d00ed058e1c18bba816b16b405a816303bd05ce3de85290e2a168c1ea81c302e60dd442f885521be16841b0806b0b9644ec42f8857230a156c4d187132fe6262c99189970db65d823dec3d506ea168c38a81730386217c42a90df1782016403588ba8b43016403588dd2d1622ea1bac5a307aa05cc1ba88e111ba49844a643758b460f540b98375133e243c4ed836d159a25a21bac7150b460f540b981e90c0200742f7801722fa1b9402c810b06ea265c45d86db01c637d21bac05922fa16841ba82151169168607186010bde45f4372856d03e24a1c3ae85a11c2d05ce2d183d50e2a05cc3de88c710912416196818f0ad24f9a456c1532a2921260e1884910be215477796d9115a4e7c4b848ad90be215c8a983cd21764954389927b115a2762424d6d90b7a276c4b485b30e26574436e89d1228e329c99188911092204a46fc75b077d231e48287bc915b15a489b47bd82e6168c1ea87bd084e56fc45688c718f62742463c921255225a2456c93111d120e60aa876a8f7b0d843de837d0e4605cc1e6800f004217bcb6c81711356146c29c85670b1a16e4a4d84e92a4e51a449c8ef68f7b05cc2fe83cd001e00842fb85ef0eb61aa4b6c81711356146c2b385b92dae13a4a93868720da41cc355907482e718042f786e702e514be0718a490f7a14bc5e044958b6624d20b9c7150b460d841ea8173092a1b6c00b81e9003a56bc08583cd2b6e17f42fb924926061aa445688c7107223ba456c6db11be4de445648df81c61a7470a4495ab5e0f34adb81c30a5612fc924930313b2239c3de968a82e70f34adb83d526060f34adb800f004205cc24a88df123a26a40ae8e24892b0f34adb95bf092922de2fe85ef12a91256b6b93a487ab0f3445b891707aa1b4436d95b712250f564ba890b092a22dc48b890d079a003c3008021003a17bc00b86e72b6e3bc41ea867892eb22dc48b8495121a168c0f487150bfa00742f780170d0e56bc33d810b1162038c6f948b78e2a1254486855b2cee215c8c2867b0e5a12d636e88fa892b25d424a89170b4612d41b08b5710b21e8c465832b2c7e23ec4d595912d5112d64ba8495122e1c540078021003a005c9918679116e565448584b5265a249e0a988d9865a4faa45bc017003a008400786790db6245c2d1871511622d5c07184bd10aa4f6c90f4495889225d41b085a30e2a16dc45b892724ae4e5c0718494916f25d42d187150bfa17dc4658ca10ac606043ac891b0d521c4c9c488b7114e22a4ad788330f7e22c425f88d892eb2384483494586560eea487d2cf12d208544e8490595ae0d82092c0b702492366b9388b0916f5b5c2de95371236242c34e86f307f2282c676853286c3180446c85fd0e520d844c388b70b4607a438a85f70eb61aa434e85c3121e18042f789830dca1b6c78548d986c2168c45b89050eb225d446c88ff24c225124bac8ff130a251485d92cf130524ce3799810920b0d844ba88e180d6168a45bc36112660d8447f88e102a6168c1b087150386241485095af12f222dc2599802920b168c470815306c21c544c284bb120923861b088e1130a1c5425d8efb12ee24cc27185fd0bde25e4343930092ef168c0f483610e2a007400b810b116e038c6fb493392ee5b5ca5c48e186c20f34ac589830c0217bc37288cd8db63c3a2d1c361126623342d188e1130a32544c388ff11b24ddc4a24c95a3b225d447f88d9064e319c4c18bb98aca26aa499d1931199125648d890b0d3a0fe49b988a7106612dc24a45a3919a4774466818b11c217241b089850ada582437f8361130e1c542d185b70a4225e22d1c71506c2261c34e85fd0bee1aa44998975079a2ee42d188ff2b16260c4a285ad02ca496a5dcc18b276d168e2d189772dae3252505c831114a35822d1d0cd24ae22dc97885a31ae9)))) (q (q (ReplayFast.packedGroup 6 0x11fc3a387790e9a07823a3c47f07ca113413e871f0b1616cc92295d111361ecc928929b158e1d0e0a9929288ff11fc3a3874307ca11340e485b304fa1c7c391858b154a48dc5fc894f0aca4a4c0a996c103c21ed444e93250da253bc0c9831c929f1d9423f477982b64954564474d8f6a2274922447f8e4651fa226c3e50b6609f438f87230e22162c2268be50dba1cbc44d87b3108249dc611847f23ea2de223fcbe50b6649840e19187156511361f285b30e46166c2cb87110b161de48a78bef0b76156c8a5894f16d2070cbcc885510ae216486f90b9230a211c50b8ba70e9a2fb436d8505089a1cac1e98be90ce611fc24384ab01a228ac8e18beb0d4e1354b268be708b64c3a8e1d0df2f0e2f0429892288e9b156c391859b129e2da4bcc885703861d328a5c7230ef2453c5f783e50b362a8c0788857217248ec5f6914b16d20e248e1853b03ed470e391871f0b1644a4b609202a2971c8c3bc83e5229e2fbc55181c301e2215c85c923b17da21643d192c3230a454c2ad85b30e22162c0f0914b0e5e159c5f39721099a067c9b0514f8e460f942c587592592079c55181750dd22fb436d815d1cf51de61f285b30e3e1c8c2cd87110b16453c3bc894f25922e0436e81c30e5e226c3d9884124ee30d48c3d22f24dd1de68a785b30e461c4436e872f1136225c3d987a71082211c93b8779230e46b60ad938ca30f2af48ec8a808ef316cc38f87230b1649840e18abd157648bc94943e58e46470c588877907ca29b48d68b2b0e3e1c441c1832d22925b048c38bc71645461e36e85a5230e17328e1c7790706470c5dd8778a3870f9453591ad294629e28d6c7790eb2162caad83e514d61b74bda949ea15b063c18e47798ef21d1c3a1827d07ca42b4537477984fa2c4c36e872307ca29bc1af871f0b161de4b60926f23851de613e83e514de0cbc13e83e5235a29ba1f2c27d0e3e1c8c3bc8b130dfe0e0c953827d0ef22c4c9358b1d0eb2529437f88fb11f2066c38f858b0b8e509c8d592a90aca4a4c1f292c12c924a22954c6e916361b6c9bf528986564a223bcc779251f1c8c1c186ff0e3e222e19596908ef349ac13e871f0e46162c1af8b370dba158c19292a92526054c95f8af1251e1e843bc918511164bac39687090dda1ae416a8eaca57f1c8c38f858b257d4aa60cd817525524b560af8b34a4d709f4391926b1642528c589526b8e3e1c8c2c592d5229e1bfc1c191f515da4a9cb9091e5162a054c93552038706480a8a7c6dd229d4b6619588eca5ab1ba496a8b1b25b21b6c1958ed2a5b31c8c1c186ff0e3e4a9a96ac72329464f6459452cb864a057c3708e5ca5931d64aad52c18c42187c8e052bfa5265b0490552b5832e0c721f2c5e90b26162ca7791c1002605241f29418a5531ba495452ab864a540a954c35f2c2239a27dfc5a71f7d4a9e18f9690a54b1bfca13526b8ace44a213ed1f504f940c61cf84789d831b6c58d427d84fa3b048188aed2db657d453550319d8216cc818827d0e2249ac8a987f1230a424cb1a872f254a066c8de94610ee3051c01787710d8d4a962d991852c6a01ac53f8b73064e466c5818b74a4d71c8c13e8ec12bea215c42f86ff0e3e162c1cc806b16ea49ac53f4ec18e4609f476050318e4609f4760872304fa0d9c37f90310e3e162c1b48aed24d657d453f526b864e376c5b98565160644a43d081532d824fc4a8150318e464e9a760c06b16d11d362b4914a84fb1c8c1cf835f04fa0c8c1d287ff230a1b743968801108e1d341cc86dd06461c24355903084fb166c95792ab0e4601ac36e8aef24d64a9c38f92a92d82054c9528367073e0d7c39085970e22162c76092431dca3b8cbf385af0e8a143428886e715ea160c30f848704fa2122955c06b0b661c8c95481530b364abc93587112556490e36e92431136225c3d3884727194aae54086dd11554aa6952859b255e49ac391839f06be1c449548e212556056c035925515194aae2cd92af254a4aa4391806b15de528c57d52a98e3e162c94952a58b364abc9358723073e0d7c0ba92a50dd24aa2952d2a529962a2c1b48abaa5531b8c734816502be4a9e536836914cd4a96594836915f14a4e2b29128a4d71c8c1cf835f0e3e162c93596c124de1ba4949526f8ad244a2935c18f0dfe0d9c18e502fa05e400292dc5b30392601c9925215880a1f2a449c8932419452e2d987110b16454c8c281e122961cba3a6c74d0e8a40ca905c39b2407065c12e51f58b364aba8ddc4ff2b8946361cb8836949f19ecae595d8900b1c741b583a5231a293c40251b597ba1a745f043ef88460fba672cc8b19e2140c67251a38b2213e42c393e10f3a108424244fb841213f427d86650c52181a8ccc7890fcd1db63b69560a31318ec3118606a2f714fc2a082b90635455e32f912ca26f14fc2a08318a23313f427c9482a22313e429e8535085e10c423893e0902313e427f934a8f931f2440890fc91071034441510d86da3062882c0432f8d31be644819f18dd3f3613182690f32353a6d5cfcd1b5609bc7be4d99ae8a36641338f8e9e335d147e14d879b0e09c413a82671e31361e6bd8d8704ca36826bdc26904e635ea87fc3032e0143de4dd8c4aa1cf155c9e550bd8c4a5dc283ac56f011a462272cce592ab238bc1818e68a0e31bec8885065ad3a0baa6b1cd632919) (q (ReplayFast.packedGroup 6 0x5184398815902aa02bc33a81830db2585429886f5000a44f20c1c6490c8e1dbc0028183227921a60d08759136e311a3b3cc65168e26cc8628ad88343263c56c81a1274231920d0c703172e06845b1947e8343421c2a5939882ff4834401879110021e8c168806f10d2483c0d081272616192c0bf818302b21d9a5b1c703172e2f5c5b185e097af1c0c5cb8385292603dc08484eb0b0a518a4c7c703172e556c2c6898f0e062e5caad858d03164c2407b8c470e062e5caad858d031607dc984852b05a20acc75e49b38e0622845cb47038e0626cc5eb868d212719f478449b3a1262b6438189b3188e0b5c1bf981e8e0726cc623875918ca1bcc381942d06b62d1c6168c0b28731b748b4542d9366311c8498ad926c70b5cb6947039366311c381852b17ae1a3433e82cf27563b7a502d78f14151c0e849884f15b115ee07181810b82158403784b907f24d8c381857a8af315e45025427a9fe282a4dbd427136d2176168885ca84f2d1c4d98c63284631941b692751815508e849941fabea2b624d9c9b315b2424e8498b46936726ccafa8c649367462c4d9527980b214aa849d261181526dec0d8b9693672b64a0f88a1865e26cc4db918c8fc715b454b88a1007a55323b8c1c9212616cc992929b28c249e43b84147828e1f8aa0fc06b172d4e868628b46a6d7606c29550c5a6ee302a434c06f2f7e0eaa29bc5b709ae177429b90c501c2495c62f843f0c9a4dac07c8ba303864d343dc915310d230629b5c19b0a5601bc2688d191dea4e84212936aa83b16cc0e1889b0f660784a58852b00b2054caa68e49183141ce83696a520e550561559415054150661a18312a82b160cb5353f786fe0c4a8f3c14902e143b6505869d07f25e3a502c577278d0f9638796c70b6a208c87084df0aca13e42e195f907ca4a22411c5b50aca504c96091e687cf1a7438985af0cf610dc502882311220f9a1f2d0ed0f2e0f94ac595b70bf61b2c22353f5a542019c54b53f18be25b748f353ef8aca5a6c2c191e6a5ab501444b9620836f15b40c581b6a1ff16dc926406d80da0f7a7fed58b08e2448a3a3c74725aa29ba7acc141007604fa796d7d10ba1362627c8433283935fe6c48d7f04e643fa6c4c2f505f2362278ecf591ffa3cc4181900c9aff35fc78e82751e594fae78783071c4d3d667ac8f3905fa40aa9f4c2671f2d4f9e20687cca7b73a7c1328eac89430f3c1e884a102e53e0e04f8f8284c3027c130530d8072186cab74f998dc22d526b9cd7317d936ae6d5930d1f32099c6e74f999f324c3613a82691b354b1e00c800b01b942d62fa87012c453ee65d98bb515fe2e9c95c8b589e3f003400f81789e2b059493b90b52a2906ce78a8f1e835b06ccbe381ac9e533ee479482731ff1470633e8ed09ef705940ad8aba832b03f40ca4f1f9ef63c7a857c043008a2f4a802c18f06265b2418d814d27e53de633e8ea31ef23ada7c1c03b01b93a8e33e8ea29ef309947474d7396e6306443b8c16929b3de44a68e8f04e235ca7bcce81258e35926c3c03b12ee40126becd871af93c9e0848172930f1a744c34e4982ca056c5734da384ea3de26accf831b4609d47d94d519aa2099c1378e489aa335441348d589e334c34bd1821a9b33366478c4f23b08a4702789c26504e236926cad3db1e4d35f67918d7d04ee3c4a6becd7d04da365278ad5991e2a09a479a50a784e65514b4490a69c675f5c8578e32a7cb09cc6dc82f51b8139161398e789c5338a49f28e4505f63ee29f2c30105ea390a714cf1f2a8e38a29eec019001603529edcf8504d636ca9eccff304ee36ca72ac0091ca944d604f91349b17362c79382671e3532e613a8cb8a7af09d479a4e39860e39141328e389cbf5ea472f8303060a38ca72fce5f060e3ce2986c5eb0bda4c3413047998c461e629e8c62d27bd3deeacb8f7aa797017c86353b78592048408a8d4ca7630b24a8d827304e237929b3c5e926cd111e23f9781088d4eae78483b71d6d4e9e26b85e0a74b16dc36f539b8e3e1b243ab421f87065e5a000c001043d38867648e87060238829c8c89b0f6607729c5c75d0bc14e1e0b28506a6ff1694aec84c727ed090e04382e72f9208ec3118242a6f319ec2d79684a6db132c33d92f0a58b10fc962527da71e49f435f444f8b66113a7c0c72306b13c8e6c38f231f0209ac6d752d38b561c4c19386f325a54d462d984cb017219ec97894b0a697193426886c29eb30bd417c8f58a67f53d47564e9b9d366082792d33f26963ef417a8f24a6970c0c17c8f1ca67f3f1478f82fd1f712ffe0e7836917fd4cee0cb839727dd4cb62d9933ea3cf56dc8f39714a6530ed475e530b8ac24b0c3d193b108254c1e7598d19023635ba981c22908de1e7411584308f9b009c3e652f18afe1604bbc845ca5cf0724938528f89be4d4213ed28f04f93bfe0e48885264a305c77f889a8e431c7c39091ab29c94afe29d92d8a5532abc9998c16945f054c51784cd2f265c82953c4cd2f2a5c82935c1c90b665d1c992524b9cb25b044e447cb881a1f2a901c56529dd470e10482c0a30f001c9cd514f955e5cdc556514bac724c92857cf3905ee3cc24a7c4c7215e57623bcc779177609f23bcc38704f90d86bc183608e9b1544925474782ca056c563447f80124db21f2d6492d7d09f6afa83e5089a07242d9827d0e22) (ReplayFast.packedGroup 6 0xb9419596548f6f595c5aa479595f22a2c9bb8ba28d8f14ac36381750dd20cacbf546c78892049460b8c19155a21f45b9838124ae300c3798889063e59f2092c12502b2528c58d461189a6465a194c32d0702062c489891122a9097e1bf954882b304940ac825f0d8e172c19487650ef244e2194c3290b4e4caca518c1886530ca42f3c5cb08f10ca638c89951322066c2d38c53303614ac269870d10ae46148a387310c2219d437994a30c7e1b4c34c86ab0bce0ca4a37473f832203f40fd473d8e963b82386c5a728bd1b1e092815904be57d436343d58392169c1b487b7074e1c340f1811f02220f52386c7ab22a6437c42b873e8d8f169c363870d26560c8c60c470d97fe20145d146c797124ae4629425f82b2058c092815904be148e0c5832d070207ec429810902e6480212fc0af04be1c64b68921e87f707248de870d02a614b49a481b484bf07242d3871d2572156c379885f10aa215c42c8eef22a6211c9b893890d262e74b798b910c9a1c345b941598b96056412f8479024a05641fd80f110aa437c7df8bf9236e2dca12fc3fb01e2218440388551dde04940ac80af0a461b1c12f8c530e3a4e24b358c4c8d8f2e8c5c4871d06d6238c39e9581173a1a4cbac852a84bf169c995825e8a4703c442a90df257246dc62943fb82b204940e485cb0f2a11e45638a8b06d2576c291852a82b3169c09281c907f62b64078885722a61bfc8c288550fde437c7df83870b9609f477f938103c25d44353815902aa3044363852b17862dcc4aec19725b11b1e38c895d12c20724086981b01862dcc19d934d252a1b1a56cd4a315590fee12f85a707f603c442b915315b214ac4ed88551dde3efc19985cb0e3a35cc1bf8bb126e24e2416b86930eea304256ccfbf0b4e0ccc2e5981b1ae50fee573871d25722a2c1c2981b0a560fec42f8a9d10aa0b5c777937127121a4c3ba8ade93b707249b448e590aa215c3f791530ee346143b847958b4e2b1c9958ae684bf30647df8ae684b3239457341258b9602bc12c81251652097c59a855b0f2a14acbb688551dde44ec5aa9725273e2be4aa58b4c8f2b172c59a91dd15f21e5442a8eef22765c945aa4795aaba276c25d8b3f235e2d3212fc259024a02bc594818f04be14ac2ad976d10aa216486f927f108e1e5496c8b548f2b575457c86f3194e2d343ca87070dba2c6a3cac6450c9a2b6459f425f865a1d04bd78b3f16362c2c2d286dd2be5049612c812504be1e5461185a716c614ac168945f17772184403860b17d92d8e8af981b16fd097e12f8795abea30da12fc5a7040614ac26985d310b2211c42b918510aa3bbc2ad8fdb0dba2fb2101c73706fe0cb42e582df0eb60f0a0d0c2d12b0a517a092c259024a080c8ee85a71712097c29581a116e5097e497892b07160cbcb1f82dd0626021c176825f2e3e06ea305c3230755080e09287950386169c2e5913b0ebe1ba42ad885f10ae21644309153230a211c4038b63064649d40f183ab06da275c90296d10dea1bc482d872d0e120d9430582750406094c7db4b9781a21a141524b63a2be30623cac5cb2276314c389925517f1049612c80af024a57545b992552bea1c4c5d141258f2a14ac196818f16c60d6c96c812496c71e54295832d06ee063c2e592d90eb60ef40924795865a0ddc2e582df07862eec3ad44a9895205ca092c1c30b4e217c42b9153024a4da45f0412590be216c43a88610f2a2164423885722a6215493f90df0ab6169c5b18bb109a6329c05b82cf024a3044a06812701c210fc0a9806721564f8c601864d23612d8e37981c30e1a19149b48ca70c9a2f7456c8bce968f012484f4ad989aa41d24d3d153230a078c39880ad2cdd1ec6858889a84b3096459481a9232629dc59a8af900fe01645aa852b2e661a4c24b87b0835329dc2ae913310ae21648c288470f46269c5aa8b1b035214c456b49a78de6237e56b8b1a83530ddc48986e916361b7419292eb0e1206a4585864500ce0d6c19582e1048a409410b8e172fe109662e585a704b2237c4d38c23064e217c42a885710c23bbc8c28807136a0eac23c8c371c0226de3579372936b308c4d9c06b16fd191e1b3864703c1269e46f8259232603c442b9153069e269c0358b72934f2fe44d38b889363314c5d18c190642498a4c7c4bb2455237e46f839491cf1a0c12b82a691bf464c46f48e5869e306246fc25901e2215c8a9885521be0e7c1a7896112ba2dcc948934d11be23941b997330ff21a9c60880e701ca4b9441cc1591071237e078834f10ae46142e587370e260cac46f835b142e2ec246fc37711bd23965d189a7183122860848c3284b32aec12c9193158e21a60358a8a84b32aec8c98aad1516070c2d385cb24aa1c443898ae70dfe5ccc213979910ae454c8c2837711ce239436e81e325d61cb40568a9d0ce60d6c17082a705560cac87a866b04b2085c10c91072d6a0d52064c0c925591d9e2a4936e8e074da42c08a168c9311c41554647838207da1cacb2915760d3c5f640af872a31940578c630e2649546054395872a508c5cb4395a83e02bc6318183185a2d1c7df8c0a83430c8cbce4183872a4642057c703172e02bc4508ad8815f06843b38759188e2d1c3818b97136226d4434852b000a464c6164005864e483440087a3108e1ffc8c291530b661c6444986d3237a))) (q (ReplayFast.packedGroup 6 0x29dc0d48b3f00de111424a8b550c9a1bcc96d832516350e5629580af161602ec1ca444581de2cfc10f80af09961e3a1bec0ef03e62ca457c82df01de06a41be8b3f219a16342c5858909ce087c057867b250251a45ee8b4c86fb03bc53b8181043e02bc07784c314ee15840d4924916aa19ec1bc864d0de633d493e8b4d0d26137c07d928f058a04fc7ac844504a603720f9c1f305be0df20f9c1f306fb14ac1be80ef14ee06a43ac88e286fb03bc57c80ef039e1c6410f80af0b5e29dc4bd8b4d10fa4a945aa41f3835203bc57c81cf043e02bc2d785c106fa52ec86687590b122d541b7893503e65be45a6437d843e02bc0778b3f098629dc2b0867b03520df45a684df01f604fc32690730eb22d541b792bb063e097c1bf869120b90df607781a9043e02bc195837f07861d646488b5481df03bc8c9837c8daf02e42d884370f8e2882077c37d0352087c077924915ce28943898a8b038602bc44a8a9c892b1d6424a40ef81de14ac10f85498fc602ba24ac6a72cc103be1be8bcf0f2a06a410f837d179e0b7c4e084951322137c07d8f59027e1b5c06e80ef0a92151cb2046d785be0de436b4495815e070c2e0849497bb12c43468ef6979f49240d44991973a498460848a1896632521bec1a906fa46840e08381032e07ec10f80af0b622f3c2df8991126a22824c8c21f132202ba5ebd2e70a552f3e8ec8c3713234b9c9b5437d93222a2c55d821f015e57644488eef2cae0df25a9c1c303922dfa4c8c37d0e6e1e5443e899086fb06a410f80af100a0df21cac0af0d1a036c33d8de486fb30dc5d1941d2bb106a61ca837d03522d4a5d8c7132d391f8e33d878589961e121bec37d23260e521bec37d0fc62ab410f80af084e5794bcc437d8fc60df40788857043e02bc3608395069e1d6c5d88b6386b60cac5d446c1a30a454cb96437d8fc60e541a7837d01e2216c43a885722a6157410f80af2e661a4c5b981c303024d04263867b0d8258ec07082c90dae2ec246fc27d264d0e5646f8427043e02bc4a7839491bf30d45a9821f03922b9405795d911361ecca58852b11be244ec0d8ba091bf498460b421f922616dc10f939724ae237c5b195510ada575429585dd17462e4426884d70c9a16fc379871321da2e725b1c8df1226087c2db939715a3464c3ca48df9226087c46f8a1f8ada55341968377152e00f40bc82ed0625237e489821f0b6e4e5c50f8a7716aa1bcc5689373114a211c46f4ad18d261a740cc8b4c943f244c92b94c5043e16dc9cb8a1f15ce2b44389864d0de628145564a1f9226087c2db9397143e47a42958b63038627043898ad896c749845128bb0943f14ec29c964093a316cc4c286dd2f7927362cb859928d127064e68ae68a5f12fc297499583862b6210fc9130b6e087c4ca856d2592177492b8c370956135c61485bf0e261bcc619864d21d9265610f8b2902ea2fb43748f7b0dba38924c8d26117d9244e224812516a6087c61a8913292216ccaea8ba1065a5ebc5ef92eb11361ecc4c2852b12bf58fcafc4913843e11240928c35232611240928b530fc72e8460b926115c914de3588fca87f71bcca489168843f244c29b85b7043e2744aa8856d2ab614aca3285dd075e495c25584d713220fec4af86f302e616cc36e924522d2224444d889924fe3bbc40e887518fa26544e087e292bf1bcc0b9856d1806257c608864d106e1a7450f8b7287f7317c60c96d10abe19342d993251136225c3d9881d108e0fea4e8c9130a6e495c4e88a7716aa2cfc38e94c50c9a2c6c3c383250dba2be490d8381032e1a74a6d81fa93a314dc489925713a22b44a628b6293a314dc4e8891324ae2f3c379925d0f2a087c1d78191076a0ccc2d14bcf98be3064b68864d064a452a4e8c5371226495c2db85df0bc252cc2a784ab09ae14ac4e88ad116c719345568ae70de61c64502c5b30dba43ba4e8c175297e30646018c110c9a01bcabd8a0a939b498460c49138a6e1d642db85df0a7209f48ac480584fa5a5a3c7c64d1009077e07b81de8d8f285c93687348a6f11240928b530b66305c29b818f248a224477795f518da4d741b3965718fa2e84634810903f514de2248125043e2b940ba8b53182e056c29b8c6d0dfe0e0c13e8751076a1ba4a48917e8a6f4ddc60b421f8d8e244c2db821f2aa215b4964852b0bba1c6492b84ab09ae264429b82cf016e15b4aa68a9702a6019c0ee878f024d2446196838110a61f8a29bc56d08aa2f848da8bdd0c9a1bcc2df83f91409087e48886c71226087c92b89d1139a14ac27294b30eb22b9c62f853718d612dc76d49d192221b1c489821f13a214acc0d87370f2a0dbc1bf8ed68f2b1e545b949d18e3a072456c421f953a27445f0832b043d27469bb8bb0939b07245b149119226495c59f89cd1dca24443ac8b54939b47640cb838116aa07ec38e86f301c2606c084852b130e2d32471c8e316a9244e3638449024a2f7c5a9891313a2273419687190b66285c44d87b32402097c5d089850a552d8e38c8ad98b66285c9239368932b2e445ce869d1c5926465aa8b3f169a16fc379864d14160fe4bc695ec8d8f4d8c3634961abea31b2363c6c70892049413e969712272d4c57281750dd2524460b815b1cd107ce53b8af90f6e06040e781f2922329dc471c87d15f1201653b8af9167e481c5a646c78d8e) (q (ReplayFast.packedGroup 6 0x1ff422ec60b182d116e49b863118690feeafa891307f631b2222d62b182d0feea48916087af001404483d707f62e240c5844518a61d74aad858d0b6e575c98480af06ce0384afe810918990fee00283d70ada02240e180590a561114629875d0a5e3134a9183fa888b57d400244398c9a1344939870887f749c405743d7811231443b28089024a156ca878857230a57646118859108e215477785b32472314cb088fda86eb12c4a6843298b661c0a12cd5d9043f12c464a8890800b001404485cb0eca04942e5842708923cb442b918526fe131c33d8eb920ca1c4410f923904b1087e0448c37227226d2002c089000a087c39b875d06520dd41eb919315150f5e1b68acd15590dd619487130e6e24cc568432986522aec1b595d31146454c3f8877086531c4c37997f7064e30d44998b7f303614ac2eb8889015e4284614421f958e4ddc5fc41bd80da418a0bfc4d114164b0c0774005811200140de821f0a560ca43ae8ae718da274c4eb832705a20eac3ff915326a202bc850817f18bd0ca6295806b065105fe268817e86530b44b99832915162ab48e986e90dba0ad475d4329ae661a9c0b9872301120c9c90687ff1002454c42387a326a202bc37486cf0652065cbba8bcd0d0a5ccc8e982bb056a1bfc1c781971df21a9c0b9831d05da03f410c80d305490ca65b993432359087e0de80050112087c5738563232626c2067c0cf220d087e04492390eca01ac10f80af23262a2cb9986930d4e2e740ba86e916e64d0c25895eb02b62e442738e6e843f022491c8765232601ac497838f0e4602240ef8a8b125605d43748b7326861b3c0ad90db1cd20d9416e825304322e5a0dec0050112314462981bd0a56152429597330dfe022410f8b89032e0e545e683d702ea1ba45fc96110e8e39ba10fc089158e14ac2b1818124ae30fc037864d09a24ef484a41bda3be06f45c440058112001410f8c230cf60ca43c2852a8653606c4d9421f800a2f5c0448005043e606caec889b0f6621a42d896db24a22dca10fc1c92bb2226c3d994b10a56087cc0d8b88843f0724a589278800b02bc0028c35186e0ca4295821f072a1bfc0448375186605d41af8bed097e3dec7314329b036087e04489b481df158c0379252800b02bc04480ef18a61d745738c6d13a6275c00294b30a5503be07780af043e0ca429586ff0e3207241fd85b708720e541ba84450b7a12fc0cb82d108ba116c906445d8736065c2d987fd0ffe454c8c281e30e6202b43398485086a165c2cc8813275207f415a8cbe888b2b7c4df89c3000910e65458929125a00121fdcae51396273c0024329811231445c4839506510f5e2db89971326134425f8c3f189a15ac1fe96f321564bdc07f810509fe13f4011869f01a64dec97e43958736065c37f85c709c24abcc0e81fb0b2a166c24f91390bb21532194c52b01121bfc5c48375189a12fc1af86e92c22411a10fc0af043e0ca4272981b01120d7c3749343208d0ca605785b724ae606c5c895df096e2e7210fc08908f22e82077c08901de314cb6d8ae681df022405780ef00d62b1c62881810ac6495c61f806f0c9a13449de9471189906f6563926117f103be29580590113022407781bd06522be2101c52d277506f61958203037a5ebc04483950a56087c057867b16161a3406d80bb1b9d0e562958089043e02bc33d835b22f22c2c1ca80db01760b3c1bec3b71b5d06f610181bd01de0d6c121420381122ca410f80af0e32022433d85af01de1cc44488eef2bea1eda0dec3792a9106a6196825e817b06340de4089817a06a43ad80ef143e02220d4c08901de0ddc196821f015e0f0c1df835b05be482429540bdabea03ba044c0890a4603ba044c21f015e02242958b5324e1022605e8089043e02bc33d80ef040630d42b687411852130c9ab8c3309be17742c486f30c9a4a3c349927c817b03bc10f80af0b6202f43a08b9106fa213c5d040bd811203bc42792b907f50226077808916a6087c05780bd16fe30dc33d92c90eb20e1c2c597e90ea606a4255869318661b5caf5852b0e8230a205ec0bd043e2f5c05741a9870e5e8205ec0ef043e1d0416f80bd09be021c9a740bd815e576444d882b112249fc33d85b1100a2e8c4e989d718d6317c21b89ad096248f49aa845d07ae13d427b86970d36039407380bd0edd022610f80890a5602bc5a992e7175630d2044c0ef05be087c0d4808901f6122c5a980af088a30dc3bc8438888b16c4222408981125b12222c719088a0e1c35382c5048e576444887ef06760ba41969148888b31b462f837dae4657620d4c0af035231a49bf8c3283e7063c47641a98e8202bc25882df16a613a40d48c351852156433d84ef1d663bdcb5286b31de906a605784b10b6210dc33d95d9135a22442928cd119ce49fc3489757092103be0f9919301de2ca40d481f323b22d5410f80af06fa14ac2228495169a52ac2c695e6892b1bcc265867b0e2616bc334444581de06a40f991d916aa087c0578b3f1922536caf0437db03607ce16d80ef15f20df429581f3165206a410f80af088a15ac24a875916aa1c4c195878f169a0ff426d879506b6094c4e690a525da5f74153908f2a851e5605784cb0cf62c2c34682cf1fbd1e3e265843701c64f249c4449586f203bc10f839506b62efa222c0ef15f20df429581f31652) (ReplayFast.packedGroup 6 0x35ea1eec60d07b9227e1439134910b04a44bb47bf872e531a398c61f2ee111463078e2a83df022459a41678ad222120a2c7130b660db49a388a3230a1cc451085c103861bcc84b85291042114444f88a90f7e07bc088915303c200bc13a80933022051456697f902cd2ab62af9360953b0084be243cb8b725ffa034c3cb00d12a2e1c797f0950b13446a94a218b66506a50fc32d240127563128e7e935f0824be144b98972481a4c2c5b31309190644b95d8893327540c781e721c2159427c839f0eba1264b9989af0c82107cafb49d5a326287cb63870f073e01644e7c5b527de208c4e7867b1dfa27548654a1fa326276639f806b13be012c50649d78dba28324e9c641083d27166848d11022a33ea3f2c5b50aca0aac151809f25791cfe1cf81e70eba57d43f2806b0b664384255873f1302271492b89d293030c8c1938a7e8e7f1f941cf835f0b6a15941e489ab03ce065c1cb95e1277e1cfc2cd9145086634546b5811b1d5a310c3ae47e58fca0e7c496d6cb03cd1f9603585b32326274c1cf81e70eba464c1c985b50aca0f244d5806b21c212ac92b898102d2504c3688153125a4cb43f288810f4256324eac04b21911f963f28a8493a71edc4e7cb6f00962a1a4e6c6cd24dd110e1c58168837f16d42b285c309f253c490186cf12a6075c0c981be82d316d42e1958b2e2a05a41f494112d3e07660ec844323f105a62da85652e2a4a4c1f586fb0d9a05a24e5c5b3228e4c945c149c5a41a1f943ff8b0316f5270e36e932c8fcb16d42b287e49383193426893fa937f0e6418949b5896232524d9c67d24ca4cc24d8c2d52ccd0f9e4f589ed07ce27ca416d31b224d113e16e823e80970c9c36e804b02b61604996844f110220b24c9c39d0d41029e0ea80a686ab1c8c1c98f8122620d524c8d2c10ca5260e93786cd215924b618f85b50aca0f24b9986a702e61bfc1c58313125a0bbc9494933926650924c0c6ff12a61b3c434431d87321bfc18e94f102a31b34892912881eb05b40a840c989ca16d427c843f21fe03d40eb80c92e7e441a124c5b322a64614c07824892ff05bc0c783970e7d25f62cb817323a607542b480fd02a20fac99d497b88661e5c15244ad886e12b24b1c3cf07a212a2390c46f20a91a8639086a092c30ad47f24935862658fca784795af3a152e18f8bc483f314e42a5879503ed03ae07b839d05ba07e42c680ea926745143cb823a837f271439381bf0c0d24be1069452925b11fca12914500920902083c107220e43fa495c2f91d5124a6779806d1d25238e471852a92271b448b648e397560562256c4ad26a9117e34080bf112a52542bf845e910b05bc1f548718d7e1ddc438857d23c121a61eb97168ecf0e440848767094520a693f971c900716cc3db8c0e8f8f5eac5af8bab0f8e215c0a9858107a64614baa872e8f8f02e484197aa81fb05b40b780fc8f6f02e49b692708f2b16340e091208cc713e42c186628f23128c0b9478fa636447a3c2d13f12a2144a3bcc209057d198633086888ee31c4c4ad476f82e6538a3a9c15311551cee19f8343062d1c0e05f8a568daf278c4f487132f351a7e19083aa87b3019c1ec469b82ca05744f14697ad1a4c5a348c4d7266d175e2d685d68cd302dc9c88a168baf221499e8df48b7b07541c894668b2f042452a454983824efa2a3c20704751496a3b850689ef15b4943818f0dfe58141cd883689eb1a14ab14329a2a6461419444ef8c4e10b2248c2351789122e1ce8835032205cc0ca43fb8a7214ec1fd445d88ce11d42ce43fb8ea2166c0fb43d78d4e05cc8d543a9ab8e28321b0ccd319ae1adc66d41f1873a1cfa0e6c1c906c21c6419d4161a48e1cb2092d1f52271030e13780c28203556c2c695d6809716cc0ad9242800b0014092816107ae213c29582d10716476c54a832f0dde0c4c1768101039a2dcc191860b0ffa1ffc4008eef22a6211c8fe8b91011a2f1c0a9817924f6012c9c49711173904061c5832f06260bb44298a950dde151cafa82d10ada0ea41918c1912c60db40f88c110e7646cc0a9869303765d8c08097908753070c19782d107521ffc4009153108e47f41fd836d1d950fee2b68c5f011a2f1ca588179015e012c270842a8753182c88683a882c304941eb8005109e14ac168816107f5116e6218eac888b16dc1ca85dc87f70cbc0e6893712fe260c8c68b7e839b0cbcafa8ba313aa27648c64161abea070c29582d102c202bc2d880b9039a30dc1b692a2839b070c1b492a282c3070c1688161186e0db40f88c33236635c4ae7416183860b441b489372b9e0e9c0e68c6b01c2200c25290ab10ea1a4c9a58c5e824b0f5c002812502c20fec29580b905a2111442f882910c20384403860b08b6474c5b9445b8b6202e442f885722a6516c1688bba888b0b445d08445186a474c07090890f22200c22e444585a224dc4b043fb8b620fecc0d8ba12bea2dfc9958ba282c3001409281610a5602e41eb82d101121124afa87631d7a35e406d82931dc9058600283d7024a05841fdc38b010e0b7454a832f0a720c4c11d8b4703750586afa83fb0ab607a42d8844512fa260461b81611ae5111642f8861100e07a4b9e8d7287f730d42228c6c824b0f5c0028089024a0fec29582d12bea31b43b18937186a116c5d0818b03aa0e440fe80e1021231a434e84bf2456)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c0418d404b83a60614193814510be2184403804b0d8602d4818404b828a0614193870302fa466c025960316ed05f642f8861100e0614193817d2662074c0c28ba72fee2ed2381c14510be218440381d3030a0c9c8c986c380964cc45ac464786ca209a025c04b03090f561c58934875343e4b3441d3816a0e7c3b2814510be218440388551dde0614193834f0756466c16483671dca0e7c1af83332472074c0f6d74b2ccd074e5f8919300d62dda0c3c6452c29051605a839f0eca051491c9568828b02d40c281452fee012c60d4145830a02d40258bef183605148c98b7482fb217c42b91530b4e0614193945d24ea056c0be8646830b1b0c42f88592586215c8a9885521be169c2ad81d30f2a0ea40f692b907aa0da4a2d91bd23065e24736802f02a606140c382c92bea024c4b7896b14721dac3b48bc70e061e343be8c070c8a03a477892b083db0ea43ca87170d86217c42a81d312862504afa8bf106da585ca4281c310be215486f81ed030e061442b91530b4e50dc0f181a1005e024cc0443a98f2a1c5c361885f10aa3bbc1d481d316d2574c426d5f516ed1e56361927506ce217c42b90b924ee1c5c0e98005031e0cbc1898b5d029a5b2238bc1d30e2e0cbc54a86c303a602cc9f9473fa9f638ca38bc0b5073e44ec1d487170d86217c42b918510aa3bbc5bb8713232a4dcc1b38693142e26c45ac4717816a0e7c89d832303a602d41cf875f2df51c0e04397308d8701ac05a83a916ea0c8c38186f30e6e074c1cf875f0b664b5c36e855f22d62e4c1b3836b065e0c4c5c086c320560bbc16a908f0dcd1c0e03580b50752074cafa8ba48753074cafa91dd07511b0e1b2875f203518c6131826504ce3a1c9ff8d6a8c1702dc381458581b616e472743a9816a0e7cb9542cb8b72145ca7986fb13050b1e268940483f316cc92241d385960e7c0e9871700b207e453e885f10c2201c4c0933083a70b2c0fc80f707520b749df83972dce074c16345498e26285a1d4d1df05970ea42a482cb10be2184403858526260db419489de8b0b0ea416580b50b4e4cac1cf87370ec615240fc8a7d0c622a4a1d4c58510be218440383a9059a182c4f1832990be0ca442b43a9875207e451a4585875202d40358a8c87530ea42d3885f10ae21848a988070b0a4cc4989831f06ce065c0fb81c126d223b44f945858752169c0fc8aa10f2a27821d4c0b5073e11e457442cb8a9202d40fc8a9f13e22a3405b82cb03860db495194af0ae60ea22a4c1f90b0a169c42f932b10ae454c8c98a9313ca15249b44585816a07e454f89f105961b0a0fcc1f90e2e156c2d3932b109a1cfcaed858515011cfe05a839f0e2e07e42d3932b0e6e1d8c39f884d0e2e156c0fc858587161612426c1f90de61c5c2d3932b0e6e21340cb93bf072e477c16c80f70b320744b7382c7216a095c55186a90646473c8fd8ab491271a744c7484d83f21c5c2d3932b016a1cdc1cf876323261cfe4f282d12bb91c5e05a87170e7e576c546473f8e2e02d40fc91df157a58ac5574717816a07e439b839f0ec627c41688937157a1c5c3188a8c8e2f02d40fc89f105a21b0e49b91931579161605a839f0e6e1d7c776836d14fe260496b4355883a194a0fcc1f90b0a02d41cf806b0eca1b0c5468a8110be4dfc96e973710ae2a1c368800511ca454c2dc878506ce1bfc94d83552d0e1d440a9863b1aaa146a361c0b5073e11e40fcc585016a1b0c5478abf15d2217c9df858d072e169c42b9153237a054c8c28859032e57648d2963713761b44002913f03f22b54676831f2705161603585848d8702d41cf8abf15d20f5402c89f28b0b161491c8677a3262a3a2c2c0b52e7507c61cb885303e1149625b84f78c9a13da1d4d6b30ff90d568658f0283e35e9c7938836816b0ea40a283a9016a149438985b30de60d540f88b730aaa1b6c21c90ef02a62f1c864452587521cdc1cf83970a0b161477444398aaa1b6c29243a980d60ea4afa80b58d86376c05a835513c6606c53f43a9816a0d541d4884f14710ea63618ddb016a27ccc0d83a882c319f40b08984816b01ac05a44198dd20d7c82d40b58d861cfcafa8ddb06aa29fc05a8ddb0db616b41aa8aa30e32152c44940b59bb616b41aa82d1032e1bfc46987b7016a0c7cac340b58db616b42aa84190756224c37786f50de21ffc2c0871723a2454c85c9185016a1a4c28288f3087219dc426473f8d8607c41cf86db0eba527a20cd2830e150ea66ed8a8e86ab07c41aa821500090d560f880050aaa10641aa873f109e0ea239fc6e90dc20c8c1cf91db06be0cbc80c435583e21ba40029277107a225c19192270c8a1b840b28419073e05d4734836506aa1cfc1718e73139f19cc396473f8aaa0ea21aac39f03e21ba400286e102ca05d473d875d1cd20d7c19185550b5a515417481d506a9106619181f1000a483420c92768d8707c400244f78d3a1b0c4378499a4fe3bbc6b0448f896e0fe49aa9447091d0c769ce8e7483e3079c39f8565073e01ac0f8831f06460c743ae84f72bf228320f8c4990e7e159418e81f12bf201ac4eb8a0f229619349458a1283e30c742da818f2c7a45f40f3839f0eba0e6c37f8ef903e10c7603585650b6a0c744ec90cd23d2273a4ecc9d9063b065c0f384990aca16d41cf831d0eb925e61b4897894430ecc994497784ea) (ReplayFast.packedGroup 6 0x533c0448bb30dba4b8c4be889b0b721ecca588bd883db199c0a280570e5e02240f681c3042a0ce2397c667028a015c0f6877d065a1df40e1872f0673306c5f786f30e3a0dbcb2b88a30fe20ce4123886301c20dfc16b82be8fcb1bcca1c8a3e8e5f1f942b495f903861cbc1b787f305d24fda397ca3f0b661c4c36e872f12fa226c2dc87b3296230ba3f2cc390dba3bac455477d95d22af41b78185155d07b633381450efa07b23a1c5690e85110e19682e508851df61ad832d12dd1d0e4e691cc83db199c0a28ae9155e061436e836725c6224416b8eef03d9199e0a2805700961bb40b4c04b17f6012c62a8713030a1b7437983670efa5b7a0a2c057126e05140b48667011255340a988f28ccf16d42b685c300ae199c22a84052a9a054c0c785b309f2070c0f087b5113a4b8c368983326364a2431e90dc88870d6cae04169926e110c54885b30e261bcc0b480890dd251242aa86db112243bc8b48eef15464dcc1ad82d70d663f420b4c1c30b6a15941f288ed15460dfc16b825306b60d440b482ef29e25a04a7c87e4888724dc0e18743119e23442d98713030a1b74397836f11362a4c3d9884124ee02241f289e12962078454c815308851d0e3a188ef127f02240b288f38b5a10e2477c5b50aca0f940c2836706de27941ad82d70f2b094c1a882ef29e25a04a7c82a28e87070ca6780890b6a16cc47687430dba0614971836711361ecca5881e1156e054c9499715227e1b3455a855f250a4b5a3a1c1c3299e02241ad8377038616cc2da86dd25c6226c12987b306a20784177874282d316cc2da8565079226ac0df86d125c6226c3d981e102a605a20a2c057126e0514558866717691e4eaa883e50e82303c044970f180d051602b8937028a1e543c9808902ca15b4196954d152e00f40bc814d22c657e49088a408f270f9436e8a29065a55340a988ab14821e4c49f479580ae070c2bc856d0b8613e42da86670b661edc5ed87a506620b6c1bf81c5031e02d480283bb062605b41778a61068a430416046678f2a23ca0a2c937154205144f983e501121ba40ba8e49282e48441ad8abe828b1b7408695d1011215940a28667157e07e43c288ab1136225c56a8153103a211c4e048eb8c9a4fea333c5b509f223ac477835b06ee06fc4bf84d7219e4934333913f07fa4df4bc0497f821a07a457180e3097e199c89f84e108fe461c0858e068ccf199c56a4937809624dc552804b03860164516897f24e22fd24bfcbfd00b228b42b6875d2a4614bc5fb4937926e1d744bf498382ca10e24bfc5b30e261b74397889b108249dc0f3800486830d041a2831692fb16cc0c286dd06ce4b8c0e2889b02a6467249bc75d009657440f38c5291db567cbdb43758d3a0dd23a9c19b11d90746192832b2035048e21f97fc80af015c3a98123126e2dd41958bb303a225be3ad8ba883a32ecc1ad81d092d7064407a493f86ee59f21dcc3b91dc924de37d805691db02240ba88e582ba39aa469c35b28551e4e514835b1481048e09186fb16ee16cc3c9945701111e4e37987130b66158c2b283e5141a1e4c3db8b6f0a260f8489f86d102a64cb487788a30c8a4e7c8d38b708f270f9450685650b662db43db817f16de1e945b8476b8b6a480c1c281908ea7015c02587532d991da69bb8c548ea7012cb7780052c22175a37dc6dd02b64cb444087a1271915e6a67808889ef424407a44158c9a157c26886f3130e282c1fc84f72586045420a41f1865e07c2282c04b1342268c5ea41d38de61a740e983f90af1074e37985bf0c9a282c1fc940080af012c02b86ed03a624fc54f893d143e2d920e9c05703a61154202850516b22d9c379855f0e266104502450580961bb420cd1db0d85074e02586ed14fa048e1c280b98322464c07a40578a0a015c05c8123151a2dd45c081f911360cb44209277011248fc5ba8b810dba1d4a0e2c569031e49bc8e686fb0d9a0c5a091c38523960e1416b8ae9157a2abc38981c903f222443f78eef26e61a4c19596b081eb0e140e940b980962e2c564804b17f63094c0d8a4b06be267c4cd875f0dba10644bf82d51fa649ac08f81112092384408494e680af141402b82d701722e944698b748173141402b82d72baa2ba44698aae80af012c5fd8ac918aa012c5c5954b189e474c070981b149607544cf89991336267419986dd030a5744971837118a2224444d87f912fa03d493f87b30f26312499d80b9296212ccb8e8025024607140e380570ed514163b4850506fe074447688e4926b417c4e548f386fe23b6196900491cb2a0453f81f91136210493b80890b6a1ecc1bf929b02a65c5494986cd2cc9141602585051506012c5b58b7903f2226c4209277171216d43d9929b02a65c5494986fb0d9a5d9a282c3970a0a0e5c0258ab300962a940fc889b108249dc56385b50f664a6c0a9971525261bec36692b48ed31da416b91930f2a2a3c53f88d38de61c4c1c586dd25c6224477787390d26599a3cac32d2f5d1da61c5804b0ed22dac5c687130de61b743bed2e311223bbc39c869313611da602591db2a962a945658ac50dba4b8c38bc8911dde4e7a381c55f0c9a281224dc6a909360afa02ec5692b560172361c32d031e0e04488917d153907468d0838103a2074e19585a2830b1b740bec5b3244105164f987e315b9012e035804a816b)) (q (ReplayFast.packedGroup 6 0x71c13cc9830111071e19680b70ad24c8c91f8153038e0cb40c286dd06ce496c42982151701071e196923f02a616cc05b804b0666061436e92e31122226c44c8eef0f661f749b981e5038e0dc43fb87d70cfa0b3c34a825104f107760e18713112a2744606417d8ad24c6cc22983282d302940b48adb155e041c0a2805713e21c4ca4a889b105622d4570884111223bbc05b937324ee1a4c044949511361ecc34085b108be22540ee83d325e2054c255890f25da159c2c4851482d302944f8814500ae02dc0528aaf020e1b74971889b108249dc04486dd25c6226c3d987130de607740a9913f0e062b4a083c0a500ae098c32340a5828a015c19c80a5020e070c2d98713142e226c3d9922f2a99041e0e181070e2605a444a8aa882d31bcc38985b302d2022436d944907aa45a444b89e31546211c8f489bd289905a60e183e515b2278a083c17d020e02240ba86e90a09041e0be82630b6a0f9406d81e70d1a19f40b4810713d6579ca7e89ec82fb070c2bc83e524ae2744083c9e90de61c4c38140a5820e02940be83b104c61a34a8380890dd210649a18b6f017e5c3c6f18b6d0e82036a1d8c0a5127d05f6052856d0b6e554492b87a50bba12ac49f817d02e62442052c2630b6a0f940f3882d07ce036c34680a507622834a838168876316d40f38263105a0f941f380db0d1a029487087130cfa285c4488eef02d21bcc38193891426136c50a4169816e0b3c0b440a584c6062caea963d06c654eca8f83b1014905f60be8a0c87cf0f9487084ab24ae15b43d28713142e224477784a502fa4e2450a417d8e26285c44c88750d8e5c3434e864d171d041e08380890b5a05d413186e907ce1a3428288d511ae29fc55495070e261bcc36d855502fa02fcb8790ef28420d9c6f18aa70c8a2aac0c880db2c9610f2282c2630d1a059436e867d1ced0f9e04485ad24ae0f9c55387130de61b6c2aa84998c9a43ba1f3c08924ae1ba40ba81650dba39ec73483b71c960b3c36b91e90a9e50f2083c3e504c6041c346849921c212ac13180db105a0b24167953b13be0f9caa5836289330f9408382630d1a60bc06d867d05b636ba1e4c2f51b4d09268c98362820f0f942b2810713c61c4c92b87a5154e1054555410787ca159408386dd25c6495c3d2889113d212644f64107816e098c416856507ca16d408392570f4a177c3b594112d3e504c89686a910920edc6b592f90866430a083c0b70aca26ac2da83c909f21c4c12486690dba228c0a9926b27124a4c1f58a8115121c9408343d5b016261219cc0572dde098c02583652c221ba477142479e8a37441358f9a82c354eca45858321d1051602b814502c2091c57442438662090a123cc1b0096315402b824714ca0ce4025890518a905861ea85050cce19dc3c996d102c228e233bc3390ccf15b40e183e521c212ac3338a39130a200c56c87ab0f4a15f4bd68c148ccf16d42b681c304c6199c36e85b30cfa4bac44d87b303ca054c3a1926f2e2a0cc42fd9845225a5512333d0e109560f942b680b714b2495c3d286dd25d6294452f889b0abe193440e93f48a0b2ac41ea86dd06720f940b089f287ab012c5fe8059149a091e36e8160828b015c0a28c1b15622ddc0258bfd2baa2fc4131836303161e4c51c80b7048e022437496d12422374c0a98d87036d091e0258bfd12e2062c4b685b52131051602b8145009631545d2852315d108560c591f0828b08540a2824701120f5437081650d8624d21eac16524222afa123c215028a0f5413183630b6a0f942b285c3094a2e0c50d86dd03f202dc33e82cf24b622640a987dd24de5c5413c85ed0bf61b2cc2282470d121614a8f44a5a2fa24421eac14507ca15942da821504c62afc4f980b706c61b740fc925b1132054c3ee867d059e5c54894827b2d3e1b3417d912d20050df69789514842b051410a833981121b8c0b28cab107a091644b92ea842b05141f286772baa438450d84ab0dba02dc33e82cf25d622643ee887504f65c3410686450c9a0cc416d8245011a2e520b4c37d1b9d05160258acb009614145c6405780ae05140b4821526ee21f45d3937703862ecc38985b300961bb40cd85630de648dc04485b50aca0cac16d83d50da2611411e864521dd08569308bb482d305a402b8145042a0ce4252887d17de0d6c0e185b30e260b5c12989a70f72228c9a691b926e512960e185b30cce12940f0888d0f560d9c86f8eef269a4dcc16b9446894b06040e1815302ba02241f288ed2e2a28ac36892e31122226c86f8eef0f664d345e09373296203845f58693094a2fa2333c1c30b66199c0f0888d0f560d9c86f8eef269a038416b82532e960b12333c35b02a6057404485b52e2a4a4c36886cd25c6224486f961b296d0ce602b814502d2085416b815b03020c9437992ab06721e7c3d0836721be3bbc8a9934d24f603849908738842b05a402b8145042a306c0c0819b038648dc04485b50aca0f9451c872f0efa2fc4bdb90df1782199c60a477d85ae0ddc3ca472f87ca28e40e1835b17e25edc86f8bc1182a0f9451c86678aca1e9440142158df605120b4c057028a08540b443398302070c446909b0ae64ada10ac1c30096498491b96ef17f107b6b2d8896828b199c0a2805703da2f8c54f8bb3042a1d045e8855f2bf215a4a1e8088842b0cb45d981c3144e) (q (ReplayFast.packedGroup 6 0x1bcc02b8b1314de2364598431580ae2c4c0f7831510760c7c0a9918e91cb1c4c37996332409236636e8ad70b5e51d2468c18f2bed233e2d780ae918b012c4fa89f906da2b3218ac71325ea0c5444e48c38232047c67c48bf823a352245acb311fda2cba456c04b00d6299a455c00503dd22762d594489133012c50489dd25a614aa44ac04b111b01ac57548638b561b6c2aa92689087131c5224803830215749a0429788ee0a5a3bec77d100520868ea851887bb00b41ee47e58fca2452409c30120251ca6353817304121ca2401d0411a6e103481a457998ae15e23f9cd8f1b9a34044418dc88fe33e5c1358f408fcb012c4cd4791879e0f443c847dd9aae37242818dd28f733cec7c8826b1b8d1ed6c188d6a8e431b24b244115822a1c8469547a18f4234523d7c3e121b91eae0378d148e431c847e447a19ad6043c6f6479f84c603523cacd151ad6047476d458b8b164eba3a3c74715491e4e6378cc6895318041e883d709511df63be9037081e34d23bec407081234e23b4c76920951dae6908d3b04da349a3a1c74320851cbe3978f6e8ed33d041368f968ea737e41368dfc8ea33cf41368f928e873e541368f3e8e5f3c441368f5c8e530ae43504721822e37fa381c5b925811b5e26a8652822b045469b81191a191b1e87c831880c7042c03190fa804f009c03946c38db60222031c063021519de0908eda8cdb337c667850319110936875824c8cd309cc8254667880a13aa254c3cf0951196e206895487e310141f841158242045470346478c3600e402a84092efe5592074c053022e03a231cc2631c29182e20296ea852f04d414b80da844308843e1821089df1a1cc0084ee8b83446c108405b8c72016c11245bfac622ce22d6c58d0b160e742d645b1a07e41422d6d3c10ea115e662c8c5b098631822a7c64d15e514160e789ac898b1b6c0f744a58db658e222fc5af1c01071e21b81c6889719f45db443d8cf62d2220cc67d0cf62f621f3c56d07ce1e940b943e78ada20dc3d285f887ab17b42fd8688878319b4394437d8de61c4c22541e58b5a32ac421883d0f6a225c0f2858128910ce633e8e22849315b40d441d18db6308a0e3c5c110421ee441795cc8353062c0dc418582e25e04b5741698cfa3b7a052cead1ad609c474340699b7e3ccc1358f8a80af071c0e880a502d202643a9805703520f9460d82df030a2dd443e806917dd06160c283c08353066c1318249146e02dc6ea80db067206a489f4339946e066c602806f1a8200ec9af80d48493098c891882d1e920ce423f93851baa09dc135824920aa3e7cadb866522590ce6131882d1e92448cac582491baa3ff406d4249816e02fc13b8721146107460e38169013202940cd804b17f6079c0ba88e517f1071e0e380a5013205a40e841c7814a066c04c816902b639ac0e3804b0ed1071e0f38174830b012c1c28bfa82d3015c05280990eb6066c3ae816907ca06120b4c75d033605a40c2c175299202220b4c26303361d740b4847f270a20b42b285b504c63a1c6b5827730623b7c33285830d1105a6131882d0aca16d42e1971522525a7c36586cd225a393c45f953a828304245fb4099814a015c04c814104c60d94044815d033605d47134141814a015c1318365013202240ae85ad02d2050421c8c1a8283098c1b286e9076e02240ae85ad0aae066c0ba83631c363894167940b23264d0c0e1818103c21eac3d790df0f464d340d180e100ce050409c84e5262a541c7114099830a015c131836306ca05a405281e718360924034c71316ea070c44a8c0d06ee01a416f832b038d01a637985630e262dd40e18895181a06042d985bf12ca28dc65683d5130a1b4436986d90f56144c86f8eef10262114602934d26e6026432d80688493098c124418580ae098c1b1836523260ed41d783b702d202940c28c1b16ea1c4c0e18895181a071e0e185b3038e054c0f087ab21be3bbc9a6931926e5071e2dc963f06260bbc894418584c60d941db83630b8616d42b283e5105a438419c8585262a0d2c7bc416982d20cac02b826306c6464c0528169030a4ddc0e34185830a02240cd81750dd24b2a0c2c32503090ce627c82631ac625341a482798b0619820eec2751ad1071e9308ba4835311fc9c2418584c60d8c2da856528ca20b427c85c304c65e7c742826504e609c474e8ed11ad20d2c1a491170d1905a688e8056828b09c49eb410784c60d8a052c107014a061455785b302d20514afc88d90ad2054c21c8088830b05a408381850352015c13181c706c506160e38169014a051455e981b151a0dbc0c2416184c605820e3c10702d205140e385b3120a09e20e3c0a5028a05a48ef8a8d03861c4c02b81c7112a2b6a0e3c6dd25c6224477793730d265d649cf8ae082d305a408380a5028a015c0e383390e26070c0ee8a3714ae525478a889b01121ecc19688ad247d0ce60a28713014a071c2d980570c1605a4083852316ea28641968b990d02525444d87b3108249dc9458089172648fc262815306f9071e0b48107014a05140e38a37030a1b741b392e311223bbc9b9869306721f94196831305b60ec6b8483ba867305a408380a5038e28dc0a286dd25c6226c4209277011215a446288c3042a28620e3c05702d205143898995020e02940e38b7512d2259c50f41c78b66015c08380a5028a) (ReplayFast.packedGroup 6 0x9163ac83b5076e0ebc05c85cb048a0264414835b0a0a1e1caeb824903165e9c0c8858d007a05e4af393f100b91e1e2b68787163e2d2c36e9621112e4a2c423974916851e1e3c385b521c2579c255882327de21f45918af316760dbc80e487da80a19344529023136e3f02282c1730f6e14141248f1f106d141604484f30f0e2d445a58afd165a16bc28247b78f6e4382414c68d08963b423dbc08d09d51e1e4318088848b15b43ac83b5076e0ebc05c80670b9616dc92b87a507ce17742558099048a0d6c3c38b1f14122bf45968b4316a2038c2af864d07f2530c950478791b21cd458a8af313fe2cf41b780e328e6147c52447358abe074c3268b190f0e2bda122c56d0bba12ac39a8b1f161e28245a186dd120a091239ac56d0de603b433e864114062cf416796ec8c83074c9cf89ff114e21d439a40ed8ada11540e98b08819f20a44f340c98e26105205cc0cf063e03243db80b916260c940f68a6e817302e4067875907ca022407686408fdb0014b0894308f6f21f43db80b9019e032445b919300b21fb245bc7b706bd21f605c981b0f6e02e406780c9063e07b402c8a829063172c02b47b78b961d6402b41bf8c9a0df205cc0cf017206fc2a5875c837f02e406481bf1626033c3ae83252bea29ba0dfc0b9019e03240df87ed0f6e20a61928a2c8fdb0c945b547b783361f8c192833717ea159492b87a517e615ec5fb41bf8172172c04c80cf063e03243db81bf03e62a0a3dbc5cb0132033c18f80c903e6279a0dfc0b90b9602641af80cf0192070c938831f01da237446d8ac3066e495c1c781bf28260904143d681062503b618f81ec81730ebc05c8759076e0ebc06780ed0f6e172c02b828706b620b418f823a850f12941b18287064a2c4443e8aec850f0c7c4ee8a6714da0dbc143829904751ede0768565152d03b60448759019e03b4320c5cb00ae16ac2aa86db094a0df48a38645089e2244b178eef273e29d42ebc3251631129658f832514f5113eb81864d064a2c52163c4a511390a1e7578d6d0236345a13cc4f904f1033e06480cf089e175c320835f014f29bc2b18b130dba170c3db84f90b6a0a1c4fe82c7165e495caf38b31014e2ccc2d7867b2c422bc407194d7112214b441442c7a1c212ac2da85650dba19341638709112e221cb10881b166203bc3d28b328f6f29bc5898acf11551906067875c8baf033cb65444f8192033c2e58099089e175c1af8641066d1c3e37d8b6a8c8316d42b284f90b860164b63870f21c2029c5c284ab16d64b545c345d786be172c04c955125be01645b58b870dba588444d88971082211c93b8709000a19343878b84889f033c2e5809906be032432087ed0b665ccc3499193066e15942da844f0df62a0c3db8ac324ae1e945608ac5058e038c4189816889f16cc5528b6b0f6e158c5fa844f0f4a42745fb4337ac2200142eb83368c830cbc320484fa30a2272320c0cf019207b432087ed945a1bec4f346418b661edc689844f0df61b745618ed324ae2b04a098ece889f2fd4552925700de2fca0f6c56d27f9033e2e583b50eb2015c06783e501121ba4076819582ea054643196d114f61fb472e40cf8eb20ed41db83af0b96015c07680cf163e282436e815106b62c3c167867d089d05462e5805714f62c7c36e8363165a1c644ad80890aca16d40ca81511da5033e07685cb00ae033c0f681910c820d6c1bd80f30a76158c43180890b6a4384a7786d127a653a4440869d230a1cb433e9429089519062e5805701da033c4b581ed8de62bb4533864110c61b7456b856306b60224a7488810aca1a748c28af70f4a259a067c84f06b603cc2b180cf305627dc0f692ea819f5e7c0678d12909f1bcc765836f162229b436e8ad70ac62204a74979f230a566a320caed13ea2bac33e86dd059e113e7e28fc32d3e44b2201c05915e10ea6b2583a885c756a491d42878b6a159427c85c300b21c3c87096c715e22cbc2558b31014e50143208b20832b3aac68997cb02360a1c6b4418783220652079ca6913ba19f41678fc30d1a523c92b96eb2e063f02076c56d152d033e16789348193012c4b681872aa24c141cf896d00b20e7c3ae896d12de061c1af838f2e661bfc0258aed2aa2299c478836501a209f445b84e50b6e2b3c57c8565019206fc1719411027a03cc07682bb019e2644201844f218e085c87c418792de25b41cf804b030e0c8c02c8aec830f0e7c3ae896d12de0d7cb99869300b2012c5768af50dba588444b8847109e1c2453386450a9e58bc2b584e7085a061c57b83d321e1033e45680cf24664c424b7d81b12db0e7c3ae896f12da57d41fb48ad89c23a921fbc04b00d622b44fa82d100960c9c03583ab24ae200457992c30f460fda4b7c39f0eba25b4025896f12e301ac4fa496fabea24de025806b13022bd43ffd20d0ffe461402584cb2c42587c49b8ec092db0e7c8c9835e92cf2bd4aec8aee92cb012c16682d113ed24fe0258b4b162e2804190920d0ffa474caa580e111de2d1249bc67b2e85244621b8910926b01bc22a491587a62092488d2e908b12096412918523dd243e07088ee8e6b1a7425f873488bf19ec22f4905908e193426894051f321c22479c3931f0123be25f931e91db4c2c40048d9965a2c8c59386f3284d0fde193864d00de134490e418787ee14b40c384309077)))) (q (q (ReplayFast.packedGroup 6 0x12c0ae8746814f172c02b805d03ce09240d480a700ba022418a94bb03de2d2cb878b42862b28244fc83150ee22772124c05d014e06a41d883f703ce02e4201824900b22bf2124d4bb00b209221fbca09118a27f21d8c1a93036029c5008a0913fa27e41af85af2bfe23941b38563228627720f7c39f03de1b6c05c8713228e218c448831f1dde60149ad4337981e2b749308b9a835301740f381a90dd201744668088862b0174aad859f2fb210e20d4c1a9062a2ce405387e318950c560d4805d014e0c5489186f30b96015c5988b130e2616bc36e914711223bbc9b98337165e157c24c433789b616fa18ac0a703520c542e5961100ae2cc40f785a928ee22d218ac1a9066e15b42e5808d062906a602e81e7035109260258af315da157c47241a9849206a405389bb00962d0cb878b548353029c19b81a90492012c1d885550b525c3c4728b148763012c59f85af0abe239458d424980960cdc1248b550db6029c4dd961f113621047668bc6849309241af437ba52e228a124c04b066e0dec8ed824906da2b3458d437b814e0cdc02e81a905a2132c8ed837b0d2e136c4b0943486f71484025947d15ed06a6025856d015e02e436d843910c657c40a9831f03522bd219bc35f066e029c2e5883b01322ce219bc04b021a029c19b89370ffe24fc539433780964c12053c5b700ba556c02e94b3014d080e1cc86a0837f23b4906419d80de15841938202814f029c2db805d274d029e0538805033a172c04c419d833a029c4ee8a75037e201453d41bf80ba42840648a70833b029c40280a7066e158c2db81bf14065304504864d07f212dc379869d14161c4c9cf93c7108e4b0c454857723fa06743b941bf80ba06fc1bd8b510de6175c444437b8c9a05fc25c8afc837f158c2f081e70bbe12ac044853b0b560dec1d881bf16a10ec636d85ab00de4d4c0bf889712390cde02e90a1167a0cdc5a191d915e60ec40f38088876306042d586db22ca2c5219bc6f3273e22944238ad71629029e053835e8407134490688890c9a080c40040a7814e017491c40a78b6e01749d380a70b960cdc02b8b38866f029c02e85cb066e079c45543378e2616aca2488911dde4dcc02b85be814f16dc02e93a700ba428419b84ab014e012c5a18a7b14122d4407783270f82207a053c0a700ba079a053c05d2142029a19bc05d0b6e1782053c04b0de6226405392d3064e222459f40b98b56233a030c565228a023c02fc05f00c2431a053c04b14ee29ac191886280bb029c20d83b1066e017405c835f23260c9c0258aed0dba0fdc57a9621112e211c045844687ef012c1fb96c715f10fde0258aed064e2b3a1d8c05d06be029c19b83b1232605441fb89368837029c02583370762299c8c9805d06bd029e1d8805d0eba106c0538a6e8837017419b83b106be106c8c9870e8837464c54142e38db60b8a1bed4d904250cde03583b100ba0cdc537837d014f0d7c5898325014d0cde05c805d0762070c19b85630fda060402c806721c2106c2d9831d28b2108cb854337866e01644f387e31586106e92b939d0835111e2a7870887cf12ac0e943b1abea0df602e875c86df012c48642499712012c57c424580962bba0caca3b009627ea0a8ca11009627d2079cb8500962bca076ca43009627fa02ec759076a0edc05c85cb00ba0f9404480990dd203b40438b1f14f605d496540ed8dd2155438985ab0db60df444e864d11223bbc9b993890d661ac47f184df09ce2cf202ec7590172019c2e580f30132017458f8a090dba12940468b430abe193426880ed1696588444d8897103a211c92040ed8eb201742e5809901e6129405c8a09076a0ebc0338195161e0d6c802405d8eb2172c04c83b5076e0ebc05c871301da05441ad805d088e022437485ab0aaa1b6c44e837d11223bbc9b986b31d75017602e824513f627d4c158a0106de4de202ec56d2bae09240c597a70322163401e81790bba1edc02e84db27e10916033808d0de61c4c12284cb08be224444d8eef103a0ec4591965715e50ec62d7855f0c9a5c3c87784172dee0222122cb17164a2bd4b9c8b3a82a303b438987590b96026407983b5076e0ebc05c83630d1a036c22586f3048a0ec40a88325162e5aec4fc43b181b60f9cc158a012c86224477793730d260ec418943e788961a3416796bb162e1b747f8954d011a504ca44823c848b2bfc22a8b070dba157c32685af21dd03b638987590b96026407983b5076e0ebc05c925701da0d6c122939d0836113a122d2570b6e15b41f387a50bba12ac12289fb0e6a27fa122c713048a2c8c5798a231679091639a8415164d03b692b871301da09149ce8505089f02242d585550db61bcc22790ee848b19f492b85b70ada1e942ee84ab0de6190458c8b3d0dba157c326883e81db2bfc076832514d10656167867d24ae2d0c2af864d09a25c3440c887316a24d4c3d28565011105464ee96bb14e503b62b685b70bba12ac3d280ec81e71d641da80b90b96091404c80f306b6054422380890dd20652223c5c309f20c742b285b521c24514af384232b6e562cb4f9699088d054692b939d0836022437481508837495c2db856507d65c54ac592930f4a023ca08841b0d924f2a079c7590b96026412283b5076e02e441480f324ae4e7428280890dd24b2c4318b1e8a0b20b4b8a94130479) (q (ReplayFast.packedGroup 6 0x2242a885a70ba221644238857230a215477780f526863f6a0a0c447028203f42d3837f02f609f437f82cba7022f0c3538bea82f7111c0a082cb0111050604485510b4e174442b918501ea05049a1932482bb02242a880fd02f642140ae844310ae454c4c28a9106b61ba438d444382f603f404485510b9642140ae914f1545057642c87a310ae454c42a90df038605740c0934d2e9e60320bdc0f5011229fc9a1892081fb03f4044940b22de022407e940b16ae215c374844302f6058c51c444382ea1a6c712442786ee607a12dc17b176903f607e89270112512c21340fd8112109cad08089084e421442b8901088603f437486cf0112109c8428857230a454c0e185a702ba25d446a88d72e661b6c2a78a9106b60b940f1872d1fa202b433986b9054e0aac827825b2311110e07e8089084e421442b8901210a215c8c291530386169c0ae854915220d6c0f196791c01109e213874101fa110c044855101ea169c9a184ad02ca141c41e8897287a058c25444ad81ea169c5ac95f316d9109e0ba80fd011203d43749343124229fc2139417107a0d6c44b92eb14f912a65bb977d16cd0e062f784a88597421442b81c30e9a2fc40bdd1850b4e271a07ec089088e05ec07e81c30e9a28ac493931c81fb03d45078b6902ca45cc26680fc82f705040e1874d288a2a8a0a0c0f521762da207fc92725c903f63a08b7a81eb03d4afa80ff0702012c4d080fc81ff05040bd80f509a6165c07f4167871a1d5207fc5a70ba621540bd8737070203d402580fd131a2954070889281fb03fc1c080f50096050407e8c2716ae215c8a981670ad22ff492a927b020a0e340a982cb21ed059e1c0804b01fa314cae88bfc81fb05040b3817b01ea29542cb817301fa03840ea8569070217240258b5724b2215493f8bf7095a2fcc89f810517e912b627c84ad2a9e2fd421a85b929e61c942ce417b870203fc025925917c9059e1c0804b24b22fe438984ce828303d48ee838101fe606c0ca41058b4e1f1a07fd81b020a156c1c080f50b4e012c0a0800501fe173c42b9153238a2f1a07fc4d309ee44fc0b3816d01fd0506c0d8105039203d4280817b178d04162d3855b00960e04c0d976b0b9e215c8c280f5248a0cbc42a8eef0666062cafa839717fa5b2463e8141212103fe45c84bb09ee03fc5238105215503fe25584d3097613dc64e8a47004603fc85544f789a6210a0bdc1530b4e07840bd88e2899358f424544b994420ee21c2d5191d8d061e1c28186800f001c0098076877b1aac7f043818a4603d20fec3810322168a07ac1fd01ea464c1a7804b29462aca0fec0f50b9611e407a804b17fa03d40258aa501e22154c0d8a2d2cd657844878bf681eb25740fe834f01e90dc61ad83bc81eb03d425c833303fa07a42e591d32a9603843ad837106522d8c5da437181e221644238857230a21542ae85a7009646541b887f71dde4dcc4498fdb0d2a1a644ab89590da61b6442544b983fa0d3c0fe80f110aa606c51c91d32a9603844498a3281eb07f41a7851b03fa03c442b918510b2157407a8bf109924c942698c0f09725b4207ac51b03fa03c442c884710ae461442a8eef0aba07a42d3804b01ea15dc4a18941107d03d60fe944501120e1407888550aba054c27b8197070a0384084832b01ea0c4c18d82f10a7244a42dc88ef109d146e0fe981b069e03c442c87a32586215c8c2855d145615dc99295d9127628c404487850b7228ba25cc5b90f464b0c36885130972301a0fed19303f9133e387885e882f1ec422f41fd92ba146c2678abf082e606c0cb838113ca169c3ba81c10afe16040fe953d02122ae23bac85f10ae454c2d38bab03c22adc0a98775227e2ad23bac6f313de0c148fd451ba946105a267c4172176022220bd81b1546278c43180890eea09f41c492dd16ae156c368885710b2216c2bb84c922a64b0c43a81531552518428b85b90f0a14e428d8aa70eae0f4c26786932426193408d84168eeb2ac4c0d89e31546169c1c0951310aa215c777915313b62a4416b86f30e3a1ce43498c7d0eea2aaa431d7371545213e5f5894f1811109e2d385cb0112109c36e9386907f46541b887f926e63f6c34c86950db21b4c433483baa4a58a21dcc3b91d5910e62d28438905b12c474b4829864a2b3a3fec2750ff9207e02e8ec8903301743b2407780ee05c20ecc01b03b1203e1648d7e900316d49f741ad807a06b22bac57525e11ffe1818e388ffb3f344bb47ed86fe222a3e0c05d1d5903be26880ee8f6f4c0c9f047878b6a4a4a2b9c36d0ae50f061e0859c8ee7245c025899e8ee32bf40258b8c8e8f012c5964735876e358a387c84f10ad1a5e9d893d92a3519066ca8f131b1517866d282771e35175e5c5804b15f516b699093728ae71ff444790df1dde15d42b9959c8a9f070c2a74577af9a44ca2a7c67d0a0a1cb48b881588a4316948ad45058cfa02fc26392fe8407080c18a8172897301bc55644a580b22e2a24ccb3700d62bea227c05d2275111eb9b80888873203c5ab441b8cbe4e021fbc4d100de211c96187a307ed100e953819f23ee45421fdcb5725ba133c037885925861e8c55643f7955a2a12053d78501e1017602e8805014d0ec62d7891080bb01741af43158d4e5bc2124cef308ae3c220f7c39d0b5a0fec2ef405d80ba48e405341a98a02) (ReplayFast.packedGroup 6 0x214c0ae835b00ba07341728afb14f22cac58e81cf244a1b7419287190112087c5a0864d0e1221fc440927f230a58848d2872d1692167c2b8867301a2589c2478b4e843f245c09d80e5087a2d245a7872d0b5e087a042c15d02c60d6c02e8027010a09f41c193810d260cac42986ff06b60734a5188ff06e1021647d8084870f16e4c194381896220b434e886f0d7d0de60058021029a1b1a1b9c0fb0edd07ae26e94de810b09f41c193810656214c37f81cd05ca2bb458e8a6b16222d5c0c081cf10aa437c0f580e10d4a1fb496c85ed2c1e085c04243718ab6528c2d286dd16ae29b4b27885910520c940a9884701124c3c3858b2301ca44fc59384af16490cee58f80f518350cde50080f514ad0ca63cb84330555048e26a812285a71b7416942e18dee0cec9c742d3864a40620afc6e302be439a0e6c1cd00ba0572165c6b71f9502f603d80bc83fb1d6cb7141cd83fa0b2c0e682cb05c21d6c1b842cb83fa0b2c4ae8027070609f437f875705a62dd451b8bef0fc63034afa8aaf25521e14602857b0d4e304a169c027070609f437f87572bea068c16986930b661bec9228a8d1122298cab542cb85c20b2a169c33713e1072eb22977282ab072c0aa41fd865628940fe82d285af0cac3ad983a85a70b4c3ad82e1065660ea169ca2506560e1cafa82d305ae0ca413e92d906264e040c990e50d261a9c1b98b1d064a23021b9c497164e528c58c43718656234a19dc6350a650cde37d8a3686532bec57694a315dd0ba6269955c85af27ec50394a313f10b4e5368a79294629aa165c32b06b60f1212dc723220e0d5a102cedb03c71af476e41cd804e015a0e5c5a529462c7c43b8aec838b03d402b41a3957a1bec5f7415594da2cb49688b10828f11bc32440ff8aae141a053c01d0022002400c80a681cf12ec2698a02818716bcadc40b3a9e24404a7740a78eaa3d3a027c55d03021ea4a70402f82e603ec1c04027805e1c64013804f01ea528c21c867b16dd00be013804f01ea2df407a8b692bca2d5a013c02f004e078c07e402f804e4ae40e1804f01ea172c2ad8b5725ba528c2bb885510ae1b4c86f87ef22a646140538aa9066e00bc9a686ff07060434b4580e12c8e3022053d37f004d00bea30802f1552029c0aa934d039a5ec48cc8204804f009c0b1804f004e02cc5ab8859108e215c8c2915310aa3bbc2ad80fd0ad2070c2d380c301ce1c4c92c86f326e628ac91484c70cf603fc92740e7820a2902061c0c316ad02ce5f4925902c630c2013c04f038602cc42f8857230a5884551929106ce250c4a086c10b4e012c073873704fa1bfc1b993810ff21fd435387e117d62f0c01340e788be2fc2072c4dd07fa4df41d440278efe19ec42a90df269a06042ae88590f46169c025948101ca039c41c82d30346557c01340ff8da2054c48a851881e3131c20b40b397d203c455b404f828e03fc17481c3009e072c078814704fa03fc174804f01fa16e42d386ff07062f0c3ab825b065a02cc0e2425b8d4e2ae20e5c27d0b4e1bfc1c182ca828f0ba40e180ff009e051c07880fd24b22afc42f86dd09a615a442b8859265a211c961815311d630aa0a3c0ff05d2070c02780f50b4e172c0258bf11282250c379871309a60ca4297870d0ab618fc7dc8beb10ae216434986990d2a0b5c8c288472de6051c91481cb0db21b4c208417b9d060bdc74240ff81fa05eca5180fd0b72013c17492b90f0a03fc07e827d0f0a169c37f838317864e0419d8559257e096a19dc6a7180103fea518c0701fe2ac2174c0fd0b7203d41748b6910be0d3c36e925910ae2a04996833b17050ba6174817b01f90ba602780fd0b7203d43c294a316da0fec53f40ff8e1a0fdc42c40c390ae454c07f404f809e0ba4061433b82a60cb41c181c485d303f42ad979910ae454c1968526809f0ba406180f5141e03d407e891f009e2dec2b485a70b9a1934266885710b2211c96193fb02a6270c5b442e981fa030c0f1c55b0b4e5e6442b9153065a471491f417b8ad2156c12d414790be215486f934d01c24a441b38eef0b59030e17480c301fa078c0e1885f10b21e8c961885722a616e42d3833b028e05ea19dd29106ce44fc2898153224a4a148f241e385d2070c061885f10ae46148a9885524fe0de407e85b90b4e279413e8aa30dba49540f081e30e5a15f40a980ad0ce60e0c9c0913f2c4e1a4c0bd95c915710ba607a80c3150203d41a78b68828f100c97240c386e2156cbcc885521be215c8c291530fde07241bc844901fa140438c946104b6528c96e8577087200bc1c186d3028e4d340aa80c306760ba410287e70f125ec4083827507720ffa0a3c02f0e32215c8c2915310aa1fbc0e480c3028e0cea201c4cd0c9a5c842ad840286f30de42218a4124b228aa221c85f10aa3bbc221834f17e21bcc389873927121a4cbac8bea88872afc92c8aa286f3156c1b892b92f3221643d192c30ab603f42dc87192946487c3c2857715624a9c60343718e32156c07e85b901ea217ca51921f0f0a15dc42c8a7f16da4b0c3d192a684b75974489857682f72f9c55a80f18a3a03c20aec32b2d41050601e823a81fb022407a80fd02ca56849a1886c81fb0574afa80890aa2169c07e81410ba2215c8a9817b130a05742e5875b06f202242a885a70ba2215c196837104b505ee0ae80f5109a))) (q (ReplayFast.packedGroup 6 0x3ae58680eb01f3000437640eb93ee2c3458484bd2aba215477780f9161e03acae98b0081d72c244fb8b0d01d6464c57540f9961227dc58680eb15d660741cf919306ba065c1ce896503f60ad475640eb892e4e4c9778693161e0da4b998b0081870a1c0c3856503ce030c07c83e502e61bb43ae804b11ea03aa061c0c305ae1bb402589f685af030c2e591d900ae27da0c3c2870186115444a855f0dda0f94bda89f71452193438986f3140a2872061c0c3030e2bac0c382d7018616d402586ed25922d9c22a87130de619342af8a0516b1061e16b85b5031658f40c392c90dda012c47a848a830f0b5c2da818b2c7a56ac2e582e50dda015c47a818685cb11542af839f009645745878b070b5e239457f42d788aa030c16b82e523b20ba49248b5a85d3030c16b82e523b229f4575875900de1014086805d134a35049d686ff00bd0b96376804b14d2067437642d781860b9453e966b05ad0b96172806f0c9a1014086831d1046346a172c5650f4a0b9458486fb175d0b960bf8b0f0df62ed216bcaa101922a6a061c06b0dda20144188b0f0de61c4c2b284550c9a2bfc2af84150dba2c2438387a51102112c0618b06850f0224376804b16150966624804b1691087e0258b44842b252402588f883fb1c042fa831b06320cf4b6041f983f207f47ee8fe70d5a3fa20fec1fd0d6e1ac47f741fd877a3f7a0fcc1f920d61ad435d907883f31ae435986bd20dd07669ba8ea683270bf4742417d9d265f6c1328ea682ab115c03640f186063c3a000c001011203f404280f1210a215c85c815514d24ed457f4155800203f404280f102aa57d45874155800202248428857230a03f40428aff0dc65d82078c0012c3a0222027c26f1f0900060008197009e4b6407840e58ad24b3c10a404fa3260002013c5c704f2160c2cd841b0d11000600085a5010a009c0728aff15d629a45ab86dd064a013c42c8067108e510438440e58656039209dc37710a64b6418993a303260d0c04083732dcd039609d82e701ca03c41c1808506c60eea078c08506c6172c0fe40e582760004b1f8154804f009c195963f010a00040be885f10ae454c09d82e70656009c1bb81d9043e217c42b918501ca587c36e80f11769076604285b9034e07640a9913f0a2e504c94441d9a5ca49ec92a8b5881cb039410f885f10ae454c8c281d902a6587c368851907a61b74a8384c7104907662d2927b295903964d586ff0b8e214c2dc80e528225a7c0fc912907d617b45e581d921f107e62dc89ab0dfe09620ebd31b050e14644d4814d062505f619580272c7e009c09d800102ab02141bb832b10a6055417383bb02fa4c6c0d385b903ae4f4441041d7a8323a6a0d3d31b1e4505f61bb832b077650647bc41558d1a16e44d583d5291e53e42c194f129de181c39381d70cca0d6209dc13b02aa1bfc1c185a5010a09f49c0817d004e0cacb1f8085034e4c6c00082e502a9069e195815507065ab404280010276009c0aa83830656214c13e938111be1bfc2e383b72c7e069c4d58585020a087c2dc81f9227e096623f893283f307e411e421f96c22eb49308a9883f3172c31d90dd0ca6504c3818519098213c49ce9306834f27841a78a1c827705541c1800105ae04ec42d887506560ba4195838304fa4e0434988df0dfe171c27c81a70a76159c0fc83bb04b20b2418541f9810a087c1b141a784fa172c0d383bb010a171c2c281f88617484c58a41a7810a069c1b142d782aa0e0c000832b05ae0ba6244808526360b96195838325b20c4c0c996811352146216bc32b004e055413e85cb2c7e069a12cd1eb0a1a388210fc3b70e760d047bc9823222e358a0d3c5c7010a161416d81a683f30ac43da41a7810a0f144a68d6322f20d242dc827882ab172c3ad800103f2069c0aa41f98b961d6c01381a786ee0cac7fd40018ad257e40b1800082fb2bac4fb8bc30d4e2c22000c1a7010a000457f9259161d00060008569031e0cb404285cb004e0ddc5e581f902fa4c6cb24878f0436188c2dc808d279d07e616d8001011a0cb411d41cd85620abc4b140018b961d6c0d3818f065a02140fc802700020ddc5e581cc83f3169457f8b0f160a1b744f741cd8ad2172c0be96490f1e086c31185b9098213c4810906d0e0a41da000c569034e172c3ad837706660cb49fe8427077e3a4c11b8f0306263a64307834300023a9a0d3c5692bf2058c2e5875b010a069c1b196e2834f172c3ad8569034e0cb49fe8427046e60b20d3c5cb0eb60cb40c78377179615a427c808503724ff46588427077e3c3c11494f90a1e0c4c0ae83471ea9068e33e82cf2abd05767498f0904ee35e20add68129f235f209dc5a505d253844ee40e5a9de53c40c98316810b07340ae808500ba0b9416b4085839a606c0ae827d07064e04349832b10a61bfc0b1835b00ba0734042821f0346056c95480e5180a1a9c3f692d90626304c366853b29e257ac2dc8c0c81cb01744b48719039216cc09d80e5181a0964609415b80ba0d6c0d181cd05ca0cac1b8815b0b6607e436e83250ac6226c44b914b24ce1e9c3f486450a62069c497830a86e301741ad838303461c640e485b304fa4e04349832b10a61bfc0e682e503f2224444d881d108249dc044837115a6157c32686a50d4e2b841ec90d486e323a409d80e515b626d4570421f8656) (q (ReplayFast.packedGroup 6 0x36406a41238dfe082c1cd92b481b3017400b8603040e007c00685f10416085406c81710dce394206cd5f5002e05740b2812301aa03640b3804b11e2005c10a82c900ba081c105832328d643420b9c2d500fd059e00b821500960174164816711fa0c8c1d14165802e0592091c017024605964d0804b1231048e06a80170246057602b890282470824105805d06ce0d44025836b11f903f6351893081b3005c3f2805d011e081c104802101fa3c7c2b285b501b103f602e8017042a081c10596dd1ca103662ff85f10bba11dc34340d5802e1f92047c209040e5adca45807e80430a8c7a1807e8037085400bc00f0bfe007c00b8021076a003400d85f10c060ebc6a1401d84120072010c00f0bfe007c00b80210766003400d85f10c060eb46a14021865602141e18367040e01fc104817c803b17e407d82be802f021403f85ff0412081c2f8868925f100465fd804b1639001e0078011000d003e00b80d502e617f42fb85ef0d0e003c0108653003a26244c584c30c9a19ec834808f20f5007602585ef0bee003c0108653002e17f434380d502e6243433d890b003a4364047c4df0ec9008601081eb02e500762fb85ef0ca654dc83d400f8bde005c2fe868701aa0084300808f22fa1d94007804b121a12d433d86e720fd003e06a8021011e45f43b282d7001e007400b80d70bde17f4343898b272a241a047c021177217bc00b85fd0d0e03543b2808f0096005c1e6800f003a035c48682491af1023e06a87650bde005c2fe86872602262a00bc02102e6005c2b287a4802f008499180d505ca16e40b983cd001e0f442fb80170ee60364091848109b213543b282d72dd6023c6bc8f031a3e043c07e95368247036406a877300424c8c172856302e60f3c23b97190f221a4c07080fd2266215477793730d4e246a07ec04b01ea200c49240d981aa00842dc932302e60f342fb85ef02464b14bbb87650ca602b478181912a6e0b2402582d281ab0354000808500fe003c2fe85ef0d1e54ac06c891713721a0405f8de51b9e0edc1da8363054e36bc6e096d912d2086c1a1880e81b300841e6805d224e073206ac085004205cc1e6800f0bfa00742f785b901b2035434492c481b300842fe85ef0b720a1a017c08500fe0ba41db815c8043008401785ef0bfa1a1c18581e4804300bc6ad802101fa5b5a010c0d9005e356c02585ef02e650bc485802f1ab6059406c804b001e008400e801703465c4c33c416586de036606c86c3216e036606c802f0c0217bc37285fd02ca35d40f2898b0d0e22f4042807f059e24e416d8ff083cb00bc0b985fd0bde16dc6ad84d70d1202149c54165805e0c2c06c802f0c0217bc37285fd13161a1c0428759127241fa06cc449005e017430085ef0dca17f434380fd01b2021449c905281fb17bc2fe8687005e01740b983cd001e0f4400e95af2e22136c852942f09420ad415d81ef0462597a06cc9972e1e2622017c02f01fa265c36d80d9131618042f786e50bfa1a1c3b291e281fb00bc3b285ef01b217f434386010dca05cc1e880fd02ca3fd483f82d10d7219ec83e88bd2bde5b5a0b2c04b034503f616a802f0eca17bc06c85fd0d0e1804372893902c9036622480fd0346036436d81588347003c010801d002e1b6c33c40fd805e1d9430085ef0dca3c3a06cc773005f03f448b808500fe19f406c80850bfa17bc344860503ca00bc3ad40d9810a17f42f7868901fa01fc007801d01b203542d28173079a120c26a88b10346242a06cc085003a003c06c85fd0bde1a2407e807f05b60aa20f2c6010bde1b940b2d5bf20fd03f6042807f01fa317404486010bde1b94007802102f225a410d927702ca20f471881e5112e09dc396430b82e6180430283cf0bde0f5c34842d985b201fa174c085129a01fa153c0850bfa17bca95868f054d0b9646e804b11950b5e458804b11750b4e45d88dd133e262441d8d84855322c4b5e890c854f021403f800f0bde086c6be42878d125dda0e6c07f02c60734a9d41ef9b560a9c03f41919ab605cc75e8f090322012c45d899f09a61ae477d8f0309aa5b5a0c8c90705a222c20c3c67d1dbe3a7c3188eac82c70aa4a8f807e81f316948f640eb8ae60db484540e5afaa3a4a061c73d1dc901fe03f80c300ae01fc02586ed04fa5a5c06180e500fe2ecc9308a9f0096058c37640e5818601fc02b80c300fe012c376827d01d60394b4b8b6481cb030c03f804b0dda47641c4893d23261b745de8363264a226c4209277050e03941958191153e0b4c87293b281d72ecc8ec8b58818701fc02580f880ff01fc061807f00022c3402e832b04bd03262d28bfe8187030cc0d8aea8187016403fc07f161e03ac18a80c880ff03ac0618b0d030e2bac00086ed00fe29a41978ed506462bfa0c3c0c3161a27dc00091930dda184458040eb81d6030c1cf876481d7030c07c8b0c818703240758b0f0e26030c37984552e1e154c583887f03323bbc9e640eb819203ac376875901861154b878b070b6e4e9a075c0c900d62bac0758835161d03ae0c38b0106d603aa0c3c06b15d6552c06440ebaff2030a064c0c90dda223406486ed01d601744fb88f711ea11540c3875d073a497c58080c30c9a1c64163819d063e20dc534418781d607bc58780eb0e261154584841513ed03260758b0913ee201422a80c9161d) (ReplayFast.packedGroup 6 0xc56042807f0a320c520f2c1e508ee54c218ac2fd01110c2e33e8e8e849b1f4412642fd9c8e1f7413a8e672072140c82942739dbe3a1c1398eac85d309b418d400f801e5fd2173c00f23ad0b9600786c685bf003c4c942d7801e24ca16ac00f09e90b4e00786a08553003c8384077801e01da153c00f135d0a8e0078f0a850f003c5454277801e436a138c00f23f109b600790f88147003c051425b801e441a129c00f0ca1092600792188487003c3034023801e008a10ad3d52ed209b42f041fd86620b9c042807f03fa041cb2a41fd8662257a0f5c00f04b507967a086691f950776129807e83b32e1c0258af4836b596462084b7189d05060da8141000e0d9414d88190e7d05ee0ec871502f5076670e8e1f05ea38620dac141000e0d9414d88191cbd063e312943282830504003836505360a5411e4141800e0d9414f861d031e18ec32f9543036a1aa421f81410b721ebc24084d52dd505060da805d000e1d841b2829b052a1ba478e814d028205e20dac007089e0d7a0c7c00706be01740ec8df3031e1d94bd2418f800e0d9414d818f2cfe076402e87610d9a11242fa8263211a44ac2028385036907660c780070d9e0d7a0dacf3912aa407a0d9c7652145063e003836505360d7c02e97330ec2063c19e94f91e39068e6668cb505ea33120c7c00706be5ccc02e80070ec20d9414d835f031e5a6c078ced501e23a4a0c7c00f0536098c00b844909ea07f418985410a8a063c1a2834708d205d4280892882cf0174a4840078346021402e83630eb6001c31486890cbe5cca003c1a3010a059c003873500fd059e042836301bf068c1d79418800f068c1d780bf00ba11f4235800706a6037c1a581670eb6171ca01917b0b39059e29f8543222d001ea3d80bf08f611dc16d8085036a44b48e486890c12001c05f8449010a01fc0d98eb11d023acc75581d91c963fac180816683b31ffc0b38eb4836702fc224808500fe06cc0ec82651d42077435e8f8c83bb09940ee8e3b1c7e1ffc0b341dd80720c040b382130f923eba0ecce8b0d7a3a320d9c1b31e9a1af47a541b384ca3e8c35e8fa0800f068c02e800704fa1d6a003c00f010a0d8c882804328f602fc23e82db002e06cc7aa9117000e441a0e6ccbd25e6321a0dac1a3075e0b6c32f82c083670214646807e8347021416d983d06c506867db8e410a063e9a0c8c1d91d7905f66478cc304ce32020b3c61b0072101ca6c97de817f05f405f414583ba3aaa09cc139028a0bdc3fe8e36828b368c6cb41399aa209a413782f71b4d036e6cc80db05ee059a06ec13901ba3fe417f902681bb04e418282f72011036e7dd8db904ce3e2205fc0eb1e120ed4768808500fe0d8c1db80bf028a03ac06d93d129123a6c711834305ee3b0a06dc08500fe0d8c1db80bf01d63c1c18282f91c463b0c06d83431d35036e0a28049010a1e641d783b5076e4c6c02e80db2a724a6406e91d5010e10043dd84e9058a1a9c3ad417d810a01740be41679aa238f209cce771ca60be472d40bf82ce021403f9507028a03ac02e81b3017e1b44a449487065600fc0c882cf036a5a544f18aaf155204e439680fb01c2224444d8aab24fe46fc99a851f2a1d06460429507275502fe07580852a0e06cc75b80eb028a059c0c883b5034207340d181e5046202fa0f2c0852d9d02fe042807f2a0e0514075879904865a5455480bf14d507360c883b5010a01fca838ddf04621e64b4a81b50399068e042807f059e28c405f89f88343191404280eb03220ed4a8393ec83230214a838f0882cf03ac0429507028a4f449ef862306564fb20a2c0eb005e03ac0a2816703420644042807f034602b4042807f2a0e47540e696931f063de20e6c05d155e29ac55484c70aea14120d9c2c9275506860a280eb02ce0214a838ed082cf0514042950701d65f3a0a2c0eb00ba02140918191028a059c0bec0010831059e042807f02fa059c1da81a082cf1a5c7f982651f6a0d0c44f81671e5d05f679a83b51ead05160a2819101d6021403f831f02fa068e7bc889f1f0606d20a2c19101d6021403f894d010a01fc0758123032206cc0e681450686068c8ea8e1905ee3a0a0e6c0eb0322072e0428f7900fd06ce075808500fe0ed484941a38322048c075808500fe06cc0a28e84834356640a2c3430289064616f80eb010a036c017417d81d600ba0b3c2fb1c8a39320a2c145113e059c0be8277079236a20becfbb05ea3f0a0b3c27127c905168538e28824702141b140f99e4a203c79481451b860bf46c040eb810a1a3206cca5d01b212ec25f8a5681b3297452984d318c103567ad82751b19006e7bf8d9c802f005c00d80d51292036446d8325120603d4a6a892281b3005c00d894901aa57d492c89a0819316942ad88e4803b3a9c749826b1af1006e00b821501aa169400d804b002e23f406c88c90aba0c842e8979d10aa218445790df100e0eac1d282c906ce1de400e80e101ee032447881c12d55036602580d923ba23c206cc04b0b9644ec07589188193082410588f28037032409180c901aa006c06c804b0396246206cc04b06d6048c48c40c981aa005c103820b01b20da40b385a512f20324164831f01f223540d088b3010e151a07cc0c9063e0ccc07c835f1fed059e1b483e301a905967498ec705fa3c3a0aec85d2ed9036602588f081ab))))) (q (q (q (ReplayFast.packedGroup 6 0xc3c6588354840718ec36b86a8837b005c151835e81b302141af820301fa0af418b844901b20a6c00b808510320a8c18c8f530dd244ac28081bc84070af418d831701b20a2414d829f052a005c042835f06660d1419e83470406206499c82d509fa33ac7a98ddd1f563f9423488090b82418a101c35f0666080c3ae8f531bba3eac7f2906d08a2446c404420386be005c12482ef10d103f6042881901f9075e23991c681fb0af418d831705120a6c14a80170022021418380fd03ae43cc72f821f0bea080c186849a843f0af418b8085053603f40eb90f3002e0f5c10f41d7802e080c0eb40fd857a0c5c14d8011010a0ce407e86e70d921b2c3a781d686730a2414d829500220cec366833886770af418b828905360a5400886e706730cdc72f4307857a0c5c06c829b00223d4c738830705f641dc8799006866f0c34160431980221d74a4c42bd857a0a6c008808510325a6c0b242e182ca00420b3c29b002202141af844f0eba059207ec0fd1e62059c80642bd836a5a8c1a3833d01b20a2414a805d010a0afc160865f0eca069479b86a8843f00443ae81f3a7d63a4a0a0c141002106d6042835e82cf0c1c72b413b9d6635bc0888df081b302141af80d9052a5ccc3ae8f0d0d6a3af206cc0d90276059c255829f052a134c266967300ba021407681b502a201ac4fe8a4506760c5c21f83ca836b513c19b40d98276021406c81670956015c02e835f04b22cdc21f806b0ece175a09dc16701b2131c26584c300ba021404c813b166e2d0403595ef0822175a0b3c0d902ce02140da81e9898e12ec10f82e0836b017412c809909622d3a0b3c08509560a7c14a8167057a07a409e808b00ba06d20f4c1e907220d7a0b3c0d900ba021418c81f30096105432f86a9010a01740f9804b0ec20a7c14a80112822144c19c81671bce3fd408f8a068673134c25d80c914bd07a602e81f300d607a426984bb14290c661448295057e0214255829f01ee0c64045814281b30ce406c41f383e6313c25f8a4a83e7134c25d8a4683d307cc25f81e886770044ad08158836b06d402584148673021440c42e1898e12ec62240d98d4e197c255805d06720c5c17085790116036219cc01704050c6602e81b500d6017418c81f3096e2e4a18cc4cd09762e3a170c31709de15e20f9c05d173e01ac62741e980ba28640358a4a83af004402e876101c905b6182833882bb012c4ee413b80ba281a091d77b063104161918ed480b705b40114059809629ea008c05900ba004402c805d010a19f458e805b155e048c02b82e3182e04141da83af074e28dc09d963f03ad041602c805d163a237c02b405b80ba01640fe83a7146d01660ae800103e600040ae82e117fa1c4c90f96110da22d5c42b915300b228b419d81e900b615a43678b1325ca04140a994f317e90b860ae800103e600040ae842680b300041d580f500b20b821d5c15d07550e9e04282cf0cfa12e400393aa8677048c19d815d17ca05741d38bfd084f09f4b8286930d4e2fdc24b805914590e9e0ae92b916250cee0ae81f385c203d4589415d80960e7c02e81f306be057417090a922762c7a0aec39f06be012c0f9855b23be05744fc41f383e6012c1d3833b13f10e9ec0d81f3864e0c7c02582e114d60e9c0f99195163d0e9e1b68327009629acafa8b1e86770b442ad976d10c2201c1d38367063e0cec07091d32122168a19dc327009629ac02e84272bea0cea213c55b2eda2154269804b073e465c4778b190b2e106a1d5c00116250b86170805d00022dd2170cb6b00962bb202dc55b0de6000402d9133232a215442c886106da3bbc423880714fe26049c796150d660eaa02dc6f30e6e156c2dd805d1296251c5b58aa50ebe1694389818129c232b4290843910aa216436986d91dde21149c782e10cae212c3e7805b1d31106e588804b17c910669db8d4d021e36b220bcc2500962caa1c6c38d06ad105620a8b4f096e2d0220ac4cd09762cf2208c5990f7d100e6ac8ff104de36c2176cdbd1aba0bfc6f342638f0e0bb4a78817129f25a04219816284c3098c130440184c63c62194c263221101fe194807e83af098c0eb402784c6009a0d3c263034d0feea66807e801f003c03f4147828e01fa053c0a700fd0216042807e87ef098ca47427984c609e21eac26307a90f96131938487b3098c6c443d184c616121e7c97b00fd0b5616a807e879b098c33043c98b7a01fa1e2c263258d0efe473807e877b098c7aa43bb84c61e621dcc26327a10ede131943e875b098c44243a984c64f721d2c26323910e8e13191568713098cb5c438384c645d21b9c26313a90dc6131983486df098c98d436584c64f7a1b1c2632fd90d76b33807e86b7098ca43435984c644b21a9c2632ce90d4613196c2869f098ca53434984c6501a1a0c263291102ae13180aa863b098c435431b8d0601fa14dc29b00fd0a7614e807e85230a4403f4217842e01fa10dc26304350a5614a807e851b0a3403f429f853e01fa14cc29900fd0a0e141807e851f0a3c03f4293852601fa145c28b00fd034e069807e85130a2403f4285850a01fa140c28100fd09fe13f807e84af095c03f425584aa01fa065c0cb00fd0aae155807e854b0a9403f43178d0a01fa10cc21900fd0a86150807e818f031c03f40cd819a01fa0b0c161282a01fa068c0d100fd) (ReplayFast.packedGroup 6 0x4ccc29590e10dfa0a1a144c9fd10be292a0dac333020e1c6422481b50a564a2c5218801104647fa143c4ab2e2a562c36883d327f21164076843709b6291a0dac9fd0aaa46045164107820e06d2142ce0b08a63812055c0ab07810a0680582ff1cf1026604c8a4d00962822129cf41206e413c73287c92fc1073609a879a83333f1c6958fcb11063d820bec66b0cbe00820aec04b073e0174199815b0e325b6c0a8817d02ba28220bec19700960e7c0ad833d12b614ac12e81778aca16d4a7886cd224a1e1a0aec36b0eba40ca0adc15b02ba27cc00089f10eb2017404283470cfa428482a89e9068a54820aec15d13ce021433e817702fa27b44488eef26e61a4cba6815d13ce27c4042809903320d1a0bec71702ef38042d989dc82b705744f340c580964cac4fd409981320314091c001223a06f2062c0990192004204cc05d0e6e026450340b58112308a03ec07d016a0dbc14c80d923460a34042805d018902d605a807d09f218bcbad40b5816a08bc05a822d00fa0134317837709f24f8429e8535086213842378227018b1d946778cf30d72330a05ac4f900fa4f8429e853502b602d4091808502ee444421880c509c21d94677870519ed05de0ad80b500fa108c1b0412386de01f205ac15b09f201f429e853f0a6a1edc05a812309f645ec32140b582b601f427c93e1226e081c27e8541010a0b5405a91bb071e1d74c168ca882b744dc27e84ff05e601f4026836f010a056c143875d195d056e14182852345048e27c8c8f02b60fd41e540c5810a13e403e93e10b22161c24284e10eca332a03ec4f90a6a05dc0be881100fa00fc062835b06a608b4091801105fa0c54002833c82470a2412981cd18e20c1463f40c582ee048c1408c8f01b2446402e88110189048e27e84f92906204403e84f9045a048c33688aa824704241918cc680fb0de429a853d085610bc408817700fa048c1c24379902205dc1bc805d01b20a0464780c50a6a14f421786232ee10de629a853d085e188c27e84f90dd6204429a853d085e08bc7ec8378870b14d429e842f0c4610ac408817709fa13e42a0821b18f642fc375837989f219b43c983848247188c29f8541043631ec05f812328a1094e1448c8b060a33c20e6c67304ea0a246438305198105f629e853502f903166398ca3193e115c06241778a7a14d40bb817d845608a4217417780fa14f429a8177010a0d94311842f01161e6a0bbd47b040e164c2c884fd0a7a14d40bb842f0c46094c1b28283053219c467084fd07ae1d720bbd47b00fa13f427c853d0a6a08c421481330f360a6410c86eb09f2335c65d81772c220b44a0541778d7233c203ec20709f213fc29e8535075605f4022947b07720d94311842f00fa08a4046802302ee027c64781cd01120de20e6cce504d207320bec3ab074e13842c8853d0b0e14d4243835306a200fc217822b18f60fac003817c87d70f2c647864f09f50f2e63b8267197505f670b876502f9031627c8c73193e32a4642809501890eae2c885870756121c06c8085074e13843b28ce087570a6464b43a78a7a14d4215823108510e160448ac7009629da1bfc11b27cd0de688e8c9686ef086c042434f8c4a53e4a049117069d061e04282db0396061a1b9c47d304d072e0e58363876a001a0e5c2db0395039e1b180e7097e2d3a1b1c0e7140d0d563a98e0a868f609c3cd982f0cfa373a1a2c3f72dd50cf60848b12867702245fc433988ee1e6a084c04b021201ac576433787160afa084c04b303627e41cb8197073e464c0fd841b01c2042458c84bf066e2c7c1b587eb0d3a4c7c45388551066124c97094d10ae22c5458b945f24ae2c7219bc197072e07dc2cd81fb0096606c4fc82d10022116a030c5b500c1006600c8378863312e4bcf430da23a0362183c40105010c0e6be82a485af0d6406c42a1a9160a82105c20b0d9a090a15ed63f05ad071e25981c680ef005c03b42abaa760aaa10fcc3d00962cf20adcc8f197609a466d4159800a2ca209dc05d1cb227240ba814d29ed04e602b89fc823f015c5974119827604646a3811f1bd5046608c97e482434bec67491668227048468c8113043e342a090c1590241036e09c82bd063e0ee41ad83412d021ba4b4f911d020e036c1b983eb06ee0ffa06dd11d063e002400880db06c60c4a09cc139057a0d6c00487ad063e0c4c19f837f28a104e633982bd077200441a0862d02721b340ad42bd81aa4472151c2230fa61e0402a840d11065af4039429f8cfe364a14acda504d2379206ac29507720ed406a829b9af23c2413a8ebc852b0ee406a81451da10a2663a8cb91991087e9db88c281ab0f54b24401b84d2035400d8d9f0cfe33f207aca4b01ea27f2101c20306060bd476242039d220be474141bd80ba02141af8765247200440de90bb000a004492c8b570dba1bec5658857265a054c5ae41bd8022496459c4193870a3b520b8c50d0dd1059e7198010822704640898cfe82b3045c20c41219a9a048445f4141a92e348a07eced303263afa062c033010a43f428187fb0f160314025815918a103660a080fd02ce06c401e82bd01b211bc2248289053602141af817502e25e04280814d11e61d74494416782ce0a6c14a823e82cf0af404283170636050440c81bd01b20a2414a8203043e0cdc0b3421f903242f46f994110582)) (q (ReplayFast.packedGroup 6 0xdc056821b01be190410a8233000d097e06c82a482e305c4784421b815a08a401f804f01b208c406f803704363ec47da86b91f09013e1a9804e843708a401b8ebd0462099c10d86b901b200dc784421b806e3c0a027c0df006e09a47f9804f1b65068e85e834e81bf037c0d141418062050206fc0df28a20b6c88e810706560cfc01b83c281bf44c419580df226107f601b82e083eb3f2429b8fce83c717c42ff86870411076e008802b1c0e55bc7b541cb83ea076a0dec665225d05ee2b285b500ba07741fd82ef04c505c678186b91d7905be0b786bb059505be82086b91f91059e6e693e91f9503ae0b380eb05b600dc0b7832b006e02140b380eb013e0b6c139825f076d05beac1894481d7059c16d8085006e05a4075847b08ee3ab49ed8e871db63b640b78d150462078a0b7c0371db619dc01684091d2a01543bd807282cf0b6c0428037028a00dc04282db0142385c0524145b0523ab2050cedf1d5a09d46b54077a7c2495c3ce40498cca0d6201bc819009200dc40c83b5075e0c4a024c0a110320b6c04283b5000e0514024881905b6021406d836f076a02fc1d7816707ca01dc0fe814d02dd059e23f83871ca9051606d80111d36059c0a2416f82ea0ffc0b840bd80b615a405e40a190320ed40038819076a0b6c0428011014200dc0bd40a18022036c33e80a1238105160b781bd04ea05146b382f91aed06f67618f0705f23b420d1c1dd020d061e02e849882df3aec4958eaa82db1d24b72416786860c1a050c16d1e0d006e050801b01e303c4008405b82de016a050c01b0022187c87981a302ce1ba42878df328125dc408380d9002e05cc05082bc82cf006c0088e5f030e006c0b34087810e534a0d3c0450c46086a0d2c27d04ed061e36693108143028418182a481fb09243ab40f982e60afa06ec323064a29ba00dc01b103100be02e81bd166d006e07c8011010a0ed416d810706c600bc1a1803707760d9406d8d990036069201bc1070686072a017c363020e0ebc16d83b5010a004401b931101b600bc0e5809f02f6010c1f2807702922f2a017c08501b600ba01bc36305b60ed404280f9002203f41dd836501ba00dc13a81a7063100de01b88e081fb00441da80fc81f30044311861d0c3e09b41408819010a0ebc083818706862f4c07c83ff113e42bc04f87030f3e07f40ba4281876a206207ec20301fa0042136c2db103109a616493b104da0a546f28dd50022036c1b78de704d2376410d85ed0c465ecc6f08dbd05f23714116829f1a0d09b6164827504ce41547da801101b641fc13680492f460a02136c27520aa0dbc83382c901b641fc00882671f6a086c2f686232f6641ec80582f9205208b46a2837f1eed09a600880492f460bb2130c7130cf60e020d3c1a7060a0bdc7de41a79c960be472141a588060c146a88e36830b0044370808882e316e40d34037806e36ec17b8dc2806f0c1417f8db480370dbc06d801102e2006c6a882691bae378c01b83051b3208b46828d91054608bc6ef401b81b605c41b780111b4235646a783051b3208b4117801a82e3004413382751f66061471e83bb1f5a58341b781711f4906161b78fa5060a3e3c0b8c22d1a5200cc11782271f5a0a8c7af407f8dd2143c13e84f90b8e035403f8171030a02840218017034a00843168270834b0b743cf8172830b058c0f7834102e505c61cc969f002e189412494f90dd201fc0b885c727360b4c1d186870eca05cc0c2847721c1061627c80d5054208b41178049115a0afc24f854d035e479a03fc07f29f206141ce87bd2735061613e807f0c4a5a7c00b8249030a1ba428784f902e2171cb8283a304aa077434387652fa6075c2ee41858e521d3a03fc27d002e01fc1a0862d00920954138407f84fa0614b8281dd224a0954374850f02e2035400b82b1057201fc136825c830b09f4b82827d05ae1ba4287969f02e2171c06a82b105720aac02183d904c20614aa881a485af09f40b885c701aa1ba41e882d705550c0e05490d285af0ac4b824271873209dc13686cd04b90356b4f831f05ae0c541388085076603544a64271865a01743b283152d3e0b5c374850f282205c400b8107230e44741c5923903ba05cc1ae8303066e0f3c354849d0c5a028c2e28270862b0cb4374850f0a0244ac0b8805d222611fc18a83a9257a021414c84490eca24a218ac32d00865e04889969f05ae1ba428784f9282244ac18a8341223a0f141da83b3258a447408382d71ef232941a5845d0b424c9c8604315820e44ac02e808505260a640ee8765066e04a418a432d8dd244acb4f805d03620b5c198832d223a1d9414c83158dd2140477983151d264854a0943318a020cc4083833300ba44743b281dd1d4e3c247798d790baa1f5442843159d263bcc68f87cb1e050bf67ce826b1ba50bce001957e8413081c1048020838b11dcc1341b5966212c45994139897e134461e40f585e6292c52692591459033e4fe81c501ea14ac4fe813925be056c0678c66827328ec07a852b13fa04e4999815a81eb06d407a8a4c850f1cdc02b41b5850e27f207ac0f50aca065c2229087148a06d451d42f3906227f2144c15b149627f407a8a11288628b209cca3b0e3204e45259255145904e62e595f502710a1e39b81c4836b19ec2d789fd2bb2226c44b91bf0f6620ac14481b502b6) (q (ReplayFast.packedGroup 6 0x3ac10f431986da0c62246c4b7032500ee01d803f055501c6038838c889703ac22541f581d61d92003c00703e905be003816e828b001c0a240a1800e02820f1c00703c50a160038284890b001c99f4247800e091a0b3c00702cd0826003820880d3001c0344199800e0662129c00704a51206003902e85fb001c17e417d800e05f223fc0070fe5029600380a488d7001c3b54115800e0452234c0070ed1117e003874283cb001c0f2445d800e16c21e4c007079107ae00381ea8187001c061445b800e1eaa047c007011d1166003924a87f7001c1fd40b3800e02ca0a3c007028d029e00380a688af001c3dc4455800e1fc2229c0070f29114600387a0877f001c1df4161800e0582227c00723d5112e0038826888f001c7104445800e505a0f7c00703dd110e0039830887f001cbf1443d800e3962155c007055510e600397ee8863001c3aa4355800e0d52217c0072b4510a60038f86884f001ca974419800e53b2150c0070541105600390d68823001c6c74403800e3c42200c00718f10ffe0038c7687d7001c65b43e7800e37321ecc00719b10f460038cd6879f001c7b643cb800e3d021e2c0071ba50f0e0038f728783001c82343bb800e3d9a1dcc00720790ede0038dc8876b001c70243b3800e40421d7c00720590eae0038d34874f001c7c943a3800e3f1a1d0c0071ffd0e7e0038ed8871f001c81b438d800e3da21c3c00720690e160038e068703001c81d437f800e41121bdc0071f9d0de60038d3c86ef001c82b4373800e41321b7c0071ba10dae0038e0c86cb001c80b4363800e3b821b0c0071ee10d7e0038f2a86bb001c717435b800e3d121acc0071e2d0d5e0038d82869f001c79e4163800e058a1a5c0071d0d0d1e0038d208687001c7994021800e00821a0c0071aad0cfe0038e60866f001c6db4331800e4002196c00719a90cae0038d0e8633001c76b4315800e398a189c00719310c3600383568613001c69c4307800e3f2a182c007209d0bfe003901485f3001c7e842f7800e34fa177c0071e8d0bb60038ee285d7001c7b042e1800e3c8216dc0071f910b5e0038f6a85a7001c6e542cb800e35aa15fc0071e7d0af60038e64854b001c6fd42a3800e3d8a14fc0071d290a660038f64852b001c6924293800e3ab2146c0071c690a060038d1484eb001c8094273800e34aa136c0071c1d09a60038e0884cf001c6fc4265800e352a131c0071f29097e0038f5c849f001c7cb424b800e366a10ec0071ef9086e0038d0c842b001c7014205800e37b20fec0071b7d07ce0038d328383001c80741a7800e37fa0d1c00720a1068613a80e482d7001c7e940eb81d605aa0c9c0072081041e0038106830f001c76d4103800e039408188830ea1061600382a108ee00820b5c0072dc505a60038ce282cb001c3da4155800e41620a7c007192d053635b80e48247001c409410783aa0e32081c0070e5d03c60038d8f04de3d72076d5f501e903a60cf8071aaee1f4c3c0805500e1039e24680e881cb001c76f40df800e081206dc3730bb90366003922c8003281c000815b000e27f4503818302a25ccc349838f0aba1c8c2e383091406039c175885510c2437c93f88072166036406d82c90d3e0cf206dc00707424cc40ee82be81b3001c64d8ee7259a13b40e081d706ae11740ee82b1014103561cf806b08f20542064c04b1412476c0ca80c92ba6012c50091db06f60652064c04b141215b42db87a524ae1b7c50183e701d902fe00395328133001c3be4089800e32cc6678c8319ba4c3465b4085800e3382036c00719a501760039048809f0c140b54037800e3b7201ac007034e3b72017c00702d1007600382728037001c97c40119dca001e008981b000d004600d8085003a00440178af1030e00dc1af80c924721dc2017c01b010a0074035802e803b006c042800700ba012c252804b0245006e88e80bf0036055416d947b01a9006e01b909301be00dc16d8641009e036c1b783512a12022408181a104ce06146f340078036037c01b8d791d4e041c1998007003a3a4c06c8f09049e00d43ec4007806e006c6bc80071a3e041c036809902363af4072828c813300dc91c809881cb006c88e806d81be00dc04282db032100d63378a5a8037041c199801b01ca037c01b806d01b23a9c7498f09049600d2072d11d053101b688e801b810a0ea400d800700da545c2b48a9680db021401b8011212651ec0a69540803700dc00d806d053251ec849406d800e00dc68f8cb100223a4c0f980e5029e3a6402a821d0f9e1f1401a81a3212500d600380371a3e03644638f08803700dc008847f02ea44541f290810a020a642248e9302ca01b42888ef2800f001c0c98035003603c406c8293006e05c20c9c0f10532001e003911c81e303c401b8d7882ab00dc8494007800e00dc8498084800f00d4003414d8766035606f80371d4e05547494035845a035406f80371d4e389c7498035046608e475e8e991e0609940a6415584ca3af20a6c6332ae64cba06ac14d0362445411680d503f9053606f8037046608b4320825e81e3037c056821501b2086c1528233043600dc008819301e2085406c821b006e098c01e814d221605e42808ef31e1205547494263806e550400840f181be02b410a80d904360a94119821b006e03c210ac0370436037c0568215061a) (ReplayFast.packedGroup 6 0x554861800108d6117c08b834906a907a606c81cd08e201da0e6c1950f350176249805c838b0b7400041c184be09ac20840e986ba03a4201415582aa11bcc13415582aa0654229800083331144000419585ba028206dc5930b1e166c1e640a1814200bc06d815588f6609a012c025013104d60f482590962040e250804b169d036e06c802f0142071401783f7013200bc06d856b2dd5036e05080db005d028605081451c2e040c11f411b80ba1ad40aa41038cca0e92022c7c10087046c1654025847e04d41d481cd08ce11d4224829701ca0dc408182b121860094021804507b20c241e883cf06e60f2c15e82532aee18543e787c504260bec198834d21c9040e234810308d500d601a828f038a00ba06bc74505350116355837906c219fc1c04035806a070411f804505060a740728195060e0bac10e86330cb2440c0d3809b1bee066406b4195806a070411f829d032a03920e0c001059e07020ccc449033107063cd844908e2066201ac135025a08fc0e08215008a0d4c01a86b901c9085609a829283830a0c14e80e5032a0c1c175821d2ce2069a0cac6b9006d05ee1408037081a0e7a07ac27301ea0c1a0b6c269081a0ed209fc2ab0c4a032208cc13f023200020aec63329b9056e08b821482a3056c35d815082b70b6c357837e82a31ab41bd41098cf6127a07ac40d074503ae16d8307080e0e8a06ac379070210341b940cf852a0e3420683ce80ef438403b40c985565a9c15040c587fa03ca000c001019e12b423c833924c203ac0ad4001821203140ca804b000258ac5044001800203140ca95f502b65b6c0ae8150818b032402580c50de62822064c04b01aa032450486ff02122b5c54a815a819303d406a800102da03242959223021105b61c5815123160db40ad832f038103d6191810881ab012c0628a0901ea0db406a40f590fe3bbc9a240c583060c9a000c00101ea012c5048a070b4a031400080f5009628248c9838b0632054206ad19302a100060b681512bea056c06a804b140e00040ca836907c50356afa82888193012c45785b502f6065406a815b03161324064417b83aa17241c891db02f615942da8279005d0c9e025897081ab0c9c27480d509d20ccc0cd914d02a206540aec39b02b913a60259235141113562b580f2899f176c07944cd85760ad415040ed94e6012c24f40eb81d603b2064c0eb0191037607580dc80ff03ac03f41b581d606d2067c0eb019d03d607580f4898b03ac496428981d60a2219ec0eb0679105e075841683b303ac0ec41b381d606ca0f4c0eb03d1106e075841a84b303ac12c449981d61262260c0eb0b7d06a607581a8832b03ac0ca415181d6054225ec0eb22ed12ee0759610897303acaba44b581d63112259c0eb17e912be0758b86895b03ac50844a981d62cca252c0eb158912860758c4e893f03ac561449d81d62b2a24dc0eb1641125e0758c1e892303ac559448f81d62cda246c0eb166111e607589fc879303ac537436781d62ce219cc0eb14590b1e0758aa4853703ac3b1425d81d62bc210fc0eb16f107de0758b6a83bf03ac54141d181d6309a0e4c6f30db616ac38995bb271d065e104847b011d01f627c807d0f39026604c8191885a03ca05fc0eb0eca064414d8e17017d055e0758b2700963082046c08d01e504e692b80f280c303bc92b806082034bb407940ef81d616dc9c5406182da040407581c900c2606c067406182da20d40868061072a13aa030c0eb0392055c0b680f314de20d459980ef0dfe12dc32692c310e65c3440b9185102a49fc037810d073a04e438c8d1902e6018424784c52789055e0ab80f30272001438c864d0a960b1a0abc1d102da15941cd819702ad07460f3816c839305b4080804b039204e40b680f30c9a606c0ad84d105a2293c539839505b612440c941c9b0360e6c09c816d01e606740ae41b78c9a1232080c39b032e15b4080815782ae60720b6c0eb08f1055e2e381fb06ce07da09cc0eb0272606c0c18195082e0724590815715661bec5f2415781d616cc0ab88351841055e07580f30c9a13440c5856d12e6157c2e3839d10ca122caeb97a70b1a16542cd816d2c7a1d5c0e88c230dde1c1c650888702a6206c0ab81b6839303ac0c18139082e606c0ca85c701e6012c0cb839b033a29b42b688652bae126cbd3413981d6179a092c1ef054218a4343411f8cf60392079c0eb023e03cc035811f84ba03ac5218139024a2e1459785b301b2172c5f9811f106a09f410f83c927521b7460e8693234a072438c8891113622844208c3b24ee0e548708c3e827303ac0928b8501b204e433e80e5304e52cc90b81de827303ac5978a43016e04945c280d90b9619f407283d517e6015ca7c86dd106a0f1409c833907810976075812530362e12092c1252bea03ac06c85cb023d04960758ac1165e49845f9412182e60aaa06cc0eb01b103ce09080f301d6012c0928479168504960258b410b4a4cac8c98b22824303ac02585c304ba03cc59f849714e215b40c58121024a5784957849bb03a0d9e2ca816c8243062c2b6804b1686124c09083670201125e0258b3f009603ac414833c84bb097407585b5009629c448480f30316556cb1e848b09250976075825d01e5124e075875c84bb03ac0f3875d00960c9c0cd81970736097419e827d02ee1b744d983c8843f)))) (q (q (ReplayFast.packedGroup 6 0x12ac04e813d02ae10dc1fc855f0c9a02c405d85af0cf65c3c5e483d301ee035403580b52b6e5a6c072418bafd205f6afa849282df056c9d240f783160e7407b81fa82db02742ee4169818a128a086c10d3049050e08686668217043408540018286000207fc0ff000103c607880008117022c00040d181a200020adc4e50001055626c8000827b137c000412d825a0002097c12f000104de09b8000826704cc00040818102000207dc0fb000103de07b800082630b64000407980f20002094c1290001031e0638000819b0334000412b8b5e4ee200fc43103d5006600f8018824710141f6411d880a0fca079c42b01e5045e21080f28227108c079410f87c203ca07fc4e301e503c626e80f28117022c07940e9802e090a015c02b03bd039e24b804b1649036e248804b14d90356122821e819f12940258a7480b3016424e40bb8e8e0742058c4b703a5028602581f70df6077a04ec0f309ce000204bc4e101e502460b780e4810b044c03ac13d000100a621680f300ea02140148d2e810b101c2078d2c80eb10b40798fdd1a6210247eb4035897e132c01a804b096901ce18381a107cd01c6118802480db08a40124069856a0a4a031c4db01e5015612b802c80a7495c2e185650e065b52027c4bd05d100e62b780f2806b132c25f8b44805b05f41508021005a0b0ca8583ad063500b62fd85f30bd617fc173817d004208ec11f82c1061e0c44b75849302d205ac042841d023500ae0258a6680533f542068fdc804b0284012802902aa08ac01a8098804b00ac0128639005d00960148155004900ae0148155004a00a4015809f02aa02840ca8235005a0eac1a3837903e60a5401c861b055e086cab7830107ca0caa016c0a1032a00ac014815506c60d2c11a82af005a0a5c072829f2aee1f3c3e29365013e0f94223402d8002027c1f2802d01ca199430e868b0892014c08b8267009e0daa029c43f070e0afc16b837f070a0c5430d81232add00b6339802d00a60afc309837f03b60c0418a4053822e099c1b58285009f0ed432382a4805b056c13a402b86c60a04016802902aa0284029809900c6065401582350f361124027806906020e1c16b861b00aa324cab240698056013c180819f00e200ac30d840906f9018e017815500a6026430e802d00520e7c0ca806300d21e6c224847d0c8e004425c83eb051a036c1de4069870a0c5404d83e480c7000408b832d00da0c541f2879b013a11f41c14053805e00a414b80a0805b0d6c1858155069e0d1c01480a1005a0a5c04c402d805a0a5c15f402d805a0d64204805304ce04ac04d823506860f94074405380a6025c08b80e70f1a1dfc039404f84ea0ecc1b28647053100a601480cf00d2199402783a5048100a6034802900c60a040aa80a1032a000410e810f017608d4152888304d101a6031804f088500a603180cf050205540278d0301420abc26682b3048e115c03a8131000202ec014826b03820e9c44195770c3611543e782350f8a2034034861904260f7c17e82f50a02063c2144029817602c4681834f06b2100c32e8055110655dc22a87cf0fa608d43eb880d0f0201a41288333066a0d7c0148405068900a61ed80290c2e0d7489282ee80eb013c05082af00c60a04217811d0389018e05080d504ca0abc1258155076e013c1ab861b03fe0f1c1408d030822015403183e7081a18cc15a836f2aee11fc32e87cf0fa61f14406884b0f02084c1ee80750de251e2031c281009e0d5c2088055019e028406a8265055e092c0aa83b70c360ffc2008d030c3a13341b786370cba08943e787d30f8a1f5c3c08213056603c4000823503fa186418082f5078a0d0419b912506661064244973304a2024407f8427304e0f342258df303aa135c03140ff8996191a078c10d026201cc20482d281ab035408680e1033103560ca8000819f028416e804f039a058a027c0a1059208340788673009e09ec3ef88410502104402a820102aa0edc01683c70c5208ac11383e703fa11fc111840d0c66183422487cf0fa61a2c40687810caa0f7403a8029109616a436a80fe809f028414080f103d208ac0aa80a10132094c067804f026205b2027c1550142000403780b1016e02ec113825f071e085413482ff049e0ad415980d50cba55dc3e787d704a20ccc2408351063a0af4027830484bf055400080a1044e02c42068223043a0ed41d987cf074e0ad415987d701aa0ebc32e825106660cd41d0831d0e0a0ee2129c253044e000405d80b104de0e3415283cf05320ad415782b30bca0d8412f83bb10161974875825106660cd438282a3063a0f0a137c05504de09a417f82b506e655dc3e9878100520d4415e426f80aa000405d822311061f4c1d9878100520d4419f4253821a04c41da826927ce0a920f4c28103d2094c14f810f0f9a00da129c15502f503c6140815503d2028407280f102f6094c1db838d071e087408687cc84a7094c086826f006e4f9c14f426f87ce19fc20842538562094c1b786ab07cd094e1578001042a043c33f82a4843b000408782af07690856000810f055e09a20f4c22b014103c6050822b02aa039410a80f1050219fc0f44215876e09bc1d341e9849e09bc1f341cd83d202820aac1cd059605540e680a1032a07a600082af08a105560aa80e504de3a8a0e6c1e9014206540e68471008e) (q (ReplayFast.packedGroup 6 0x22c326805100961a9c249405181d606dc16681088097068c00cc0d9003205bc3398645008f058c06e86dd1bdd010609d8162805b05d4022401d8c3a44bc0de802c803300640e2801d00e2006606881310906004c1554017a2820432007c173007201440098055001e470c00b827d01f9005e01c8493023605aa007c03900a2004c007804b056e005c020842521c607e423d8118802f004c02582b7007208fc00b80532d1d005e01c80130556005c150400f8072004c007801901ce0adc02980848033004c00780390032005c0a8401985420b0c023809b2ae203ec87080f2802f0a2c15b8084801f00e40288013001e0324009800f05420954047803900a2015400380410472005c1548019004601ec8c340178472005c2dc8041239a0aa417294110415003e01c80510026015402b847b03f208e400780178a12142c022400f8472032c0cb804109f20aa41728017001e0c4c8a0401785e2005c1214057808200e402883f12a16022c0ab82c280a3189c31081f8809b464c02e40398072044c08b801302e608fa025c02107ea0a82022c43d02c500e606c8013007205cc0a380b30cf6039431383f1008e032201cc0130072056c02283f10246011c2da856502620582022c0130c4e188409882ab026608fa01cc013095601141e9804b1e0a01041f783f10b6a1594313862b01ca473433d804d01da043401c8051069600dc107829e809b06c422781628097011422d804b01ca19ec076856d11a1012e009862707e2011c0324045802605cc0a34039864201bc0df401387a6081c317804d007203640258057095601dc1f8811d08de11c4236815b09ae004c168815b02e60efc0b580450282067c1394013814204242b0806f07f2104c40a90df24fe1f6c030817303de01f4086801300be1c84a77407d854e271203bc057095603640b1803907a6025c031809d00ee02cc08496210cf60ec203bc2d100ee039433d80ed016a089c3e0407785221f0202dc067016653f4084405780ee0362003c057000e1af435a8372807300e406c4053822a034201cc18f0c5e013401c807d011a047432693a508de11c423180b1233e058c36e816f0b6e170c2ef849304fa167402d818d00a63c0202dc20700b6028c1818451045207ba058c64d0c5e5044a9a8036811b063c2db862f009a00e4087808d01621ba424981bb04fa16dc2e1804d0c5e01f40bc935902961be42ce8017088203a20c7c32f0c5e01341f880d9011a07b20c5c4d1030d05061248492800b00140a040dd800a03720bbc0050369058e002833c8293001424c4139800a1302093c005221d030600280c08213001425440f9800a2d3205ec005091d02de0028b548167001424640a1800a0f22033c00506cd0186002825c80af001c0c986b306fd012e26a85650239005e2f485f5002e012c0d284928097001419e9411094d00e601c85690239007e20a8304800b0014374804b09760bb2002c0d900c2007c03380052e2a1e1c36680b6800b036400280a10c9a159402b8703006d015e0598057014102de1c983fa8167028427c80d9000a16dc2e1801f04fa019c9468565002e54d431e9411029253bc0d780bc8143036409c800480cf0364002805d00ce063c4a8818a80cf017438c85b301b200142b285010b6e1124326855f00ce18242c189530e060fa431680e50da20e3c1e5867521de0f1c0ff83df0dea1bc4a1d406781b200142b284f90b6e170c02b95350c7a17d4a08878702921314a7740578c9a00da00fc83101b1001606c8005098a007c33d8066803f036400285b50aca005c2e5805704fa007c072967f0b0609da032c1730191007e06c85cb009612cc02b80050ce6007c03295f50212482c93084ae80cb0364afa8176803f036400285b50aca13e403085c303ba0e4c050801f0dfe019407c40a18f2e10cc0b1406781b200142da85650b860394b4d86632e2a052ca7b400580960014259867b00960cec06c85cb00ae0b8cafa82c6800b03642e580570dd2001422295f502e901860ca85b301b219f407283d500ce01840b780a1038602cc44d87b303c2054c0d48787000902ce06c806702de19f407283d529f2172c02b827d0b6e16cc025975125d6017425d8565072602ca033c67d004a019c05b81a1059e1344326812710f61b120d0c13901b1067e02f810c82a30544072419b80ba0774010419987260172030c061032b19f406a406181b2056c030418f821e56da0c5c10f2b15055e12a9570828b077402e41358bba061c26884d4821707d478740f3826a061a052c2cf0cfa04cc07280a51c2e0512077c0650215010e149804305010006045800081cf008423d82a0818b5ccc02e40bb818a03c407940b58642207a058c097099d017606c80b500ba13540b6805d016a02ec04e809700c6039c24a815680bb02c407780e709860172077c18b016a03ba02ec0b1031602d402e418b8c9a02d405d815b027a039c1308156816302d405d86f301622224192841a82db124c2f1415989aa05b207bc09d21c1036e045819081ab609c07240b5816a02c437d841a816b126c05a806b01a902d6058819b2416106c0bb882902b102c606d80b12bea02ea058c0b1016a0a1c24d40b18162035406d80b503e2105a058c0db01620b4491840b581b6172c05a40b1816202d651e8010816315b40b780e70316) (ReplayFast.packedGroup 6 0xde098819a8053007c02d8005004204c401495b703ea05c2014c005005100ae0028021044e058c36e80e505f21ae41824029823e009a00ec627006a003a002c0050dba058a002c005003a1874117823500a500760108f01008e05cc014800500560a84010801d1d760aec1368111078900ae002822d008500a60028021060a011c098800300a2197c00ec2f90d660dda002c0050042042a002d47b0076011c010801d000a00a402b82f905de0c141dc86bd0cb60f0409982f6803b012c417803b00420074261802b015a19cc26184610b5e011c14580392b6e22ac02d813d025a03e491e843723521a4c39980b7058a1c640cc402b80420f0200ec0570b5e012c417888128f6011c145803b015a19cc010831f00aa00ac31395b7006e12ac04e806300b622ac08484370e661c4438c801d00c25ca4296944c806f064401b808b09963dd47a88fa91c2608848304057a8f600ec023803c809746144e7403d80aa0102014d47b0076011c313806e80430c7c36880290c8a1c244408069045e015c056804b007a0082025c005099619ec0954021805200bc30f8021282254d2010c069005208bc02b8021013e012c30f80cd0dd2502406c809d224609c42494069846a00a202fc02f026100a602f8069007a00bc0988091026600e40388029109101c609e80f103ea1172014d69f28221ba4354807f005101be02a802a80db022c11f406980be00f437494112d3e00bc09880570026024406c8849027a562c03f86a880cb047c012405f800a19ec01e80e48063047c0024029ab16036200dc0630201006602d8130800b016c0124003808e0064307800300d20a2c00d82d300720edc10887c30fa25584208400380be00a409780190c1e011c145826500620014001815d0549017e00d81868033006c0c3866500be385c7448019008e0a2c70b806d1cfa01946af406d9c2e00a40978de880531914014406580661db40934029808e385c13f823e8033011c70b827f05c2011c13f80190516359200cc04704fe1914032806d00520064007406d80ca183c023827f0c8a00e413980f507460bcc00240658c1e011c032806981260012032c04704fe006c0d3812f05b5006e35e801b029a011c13f866500be0e8a00cc04704fe006200dc01b080e12ac32283d301b5017e313802a80b7007c0b982d105250026004805a80bb00240a140598012035202bc009027d014e00480c880a30024092404f8012021a025c00903c501260048176808f0024c134045801202e2020c009300100fe00496a2807b0024b4d403b80125a0a01bc0092a1500d60049542805700243434027801202ba012c0090165008e00481d8803f00240ca401b8012132c25584d309a200d4059825905a204d42c4810100d205a200cc28b0035002600480190316068200dc2bb0109002600484770036034c00c80d909ae025c011801f014204240bf857b00ce0e54030401f82e60824168819d003e01ac245802a8047002406c847502fa556a00fc0590a4a033a00ec10700b9005e0c1805c802b029c02e400d86664492005c30d00b9002600d8009062e0484004801b0431002606c8009003600640b980428013002400a8673012e16dc326955b008d002600a817d00360c6c04b8019001a050401180090a7a13f416a864307ae124a004c0970032176400d831b001a05042e18017007e00740b985b7228a00f400580090046124c326823d063e009400f8162804b025c326801b063619cc26b85c309561b44b369367253a1c7c20f869303ae15340e580fc8047025c00c85d90b6e170c118823900821cc4a9a8017228a4d9a00ac01b004a0054013808300f600942b685b7003600e42438441281e135c2e18173011e0aac011822d031206e40a0884913a606b2013c0970032009400685b7003600e424384410b22170c00a85d90282005c0b9803a804b08c411b82aa802b05cc0b8400d802a0034086401d803607740b981848037009400e8231005e19cc01b801b004e012a00ec02f006e006c00e81e5004f193404b80be803701b400d8477004e059200dc01b004f00bc0088493002212e42378473004e017402484650ce60ab415882c9095606ccb8b80970a7e1bbc326834d0abe4a7c1018162804f01241ea82ad05620abc1998025071208cc054804508b2022405595f50912009ca96404b80320b3c02784771fcd00de23b802e803307140258485038a014404780530b8e012c00c815b01fe1a4c0a7803700220a4c16580c30c96035c35c80e508de075c0bd839f025e01e4040840b040a096c049805d014a0014ba9834b017a08b421c40518032014406840538032056c225404f82ce385c039404b80960344098801901fe015c31d804f0c160aaa027c0570d26012c09880d10c8a00640ad815501fe12ac02781ef0ce61afc43c91bf2a7e040c1fc80530eed013e025801900ae188c117821702aa034409883bf0356023c0ad82550e520ae402740578096034400c803902b6015c2c597050895015e00c815b0896012c0688131011e006407f815b2e66187433984ab03ea0b7c0a4805d0e325a74a9f40538ae221c2025c0710096006400e82ab00a304cc012404b803204dc0124019809603440e28019000e014404c807500261332028c019038a022c32680df060d012e0e28019004a024400383290c4e))) (q (ReplayFast.packedGroup 4 0x171c00b844d00c2007c00a800b0b1a16540ac80e301de0812006c0230012019cc0e80c500c2003c0848437001a006e01185af0cf622ac25d84f325650036011867b00b20014006400f80460024033867b00b2001400680230012019c2d7867b303a018406288ab097613ccb8792b3086a006a006c5b50aca031400789bf0a2a0034adb400b889a05140cc800a80130024013856d004619ec39b816d0926079c455970f0392018c09c40278e6e112a004c0090141009601184cb0986012426a80fb004d00260118029004a018439b867b0e26058c0af800921c222aa004c0230b5e19ec0c0801f02be00e445595b72b160024368815300c604f439593c323e500a605e8023098e1574a88867b17610096b358024804f018c2ee858902d10096026871d0e6e04e408480232bc203841ba88331a39008e012801f00b604c40118025000a0e5c21c4023804a01ac0114021804200140fa810502c5008605e85af098e174c42b91852c42058a002c0d90056008400295b70aca16d401c85dc800b00bc02d802b00521914002831f008a00dc33d80270db61c244409185234a00c201bc00501c900c601b822f005100be0028064805700140174029800a00c4002802900be00bc01c8090805300140328021005600a402d801f02621b6c182864d00d9) (q (ReplayFast.packedGroup 3 0x240068017003e0064004801f05b6001c16880410cca0052006c01f28f600ec01e80068007004400b80d9003e00d432f86290c4a1874adb819301320034098800300a2031c002804f0059005e00f801c8023006c00b8009000a007c02e813108720e642498010802f002400b80d88037002406c805b0139005e02d813c802b0dfc131838705a60b5c04a8033049a1e0c060400f823e008a006c05b0011002e07880bb025205a2004c0230042008c0048067001a1a4c01286a70212001421b95eb0b5e002c38c8bc500c2006c07b8023086e073c0e385290875002e011800d0d26002403386a7021257ac26a83990dfe) (ReplayFast.packedGroup 2 0x46007c00184cb0262008c06c80030956438400f867b01ca0004009862707ea014a000c0230006132c26184ab0002002401180d90006132c2618005087219ec072803f02b2162426a84ab0bc6002c006874b2acd000e00780110006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37174 : (runProg 6 (evenMask 217) (s37174,get4 s37174 0) p37174).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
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
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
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
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h30 h56 h60 h62 h64 h78 h80 h84 h87 h90 h91 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u83 := (R u91 (R u87 (R u84 Z967 84) 87) 91)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37174 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,(R Z7700 u30 30),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4760 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1828 107),(R Z5618 u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2518 113),Z7112,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3859,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1126,Z4926,Z1126,Z1126⟩,⟨Z1991,(R Z6098 u64 64),Z1991,Z1991⟩,⟨(R u62 Z2754 62),(R (R Z7295 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4149 u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1321,(R Z5091 u78 78),Z1321,Z1321⟩,⟨Z2155,(R Z6722 u30 30),Z2155,Z2155⟩,⟨(R u107 (R u91 Z3045 91) 107),(R (R Z7390 u16 16) u80 80),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨(R u43 Z519 43),Z4531,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u91 Z1604 91),Z5263,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u45 Z2311 45),Z6936,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3357,Z7574,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,(R Z7758 u64 64),(R u65 Z32 65)⟩,⟨(R (R Z959 u20 20) u23 23),Z4804,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1875,Z5710,Z1875,Z1875⟩,⟨(R u113 Z2551 113),(R (R (R Z7179 u16 16) u30 30) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3881,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1142,Z4965,Z1142,Z1142⟩,⟨Z2043,(R (R Z6277 u16 16) u80 80),Z2043,Z2043⟩,⟨(R u87 Z2828 87),(R (R Z7326 u16 16) u80 80),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z372,Z4212,Z372,Z372⟩,⟨Z1425,(R Z5138 u78 78),Z1425,Z1425⟩,⟨(R u43 Z2213 43),(R Z6784 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3145 109),(R Z7425 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z586 u16 16),Z4586,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1630,Z5298,Z1630,Z1630⟩,⟨(R u45 Z2330 45),Z6967,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3433,Z7612,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3713,(R Z7782 u30 30),(R u65 Z65 65)⟩,⟨(R u84 (R Z1039 u83 83) 84),Z4858,(R u84 (R Z1039 u83 83) 84),(R u84 (R Z1039 u83 83) 84)⟩,⟨(R u109 Z1924 109),Z5756,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2613 113),(R Z7226 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z268,Z4028,Z268,Z268⟩,⟨(R u87 (R Z1196 u83 83) 87),Z5012,(R u87 (R Z1196 u83 83) 87),(R u87 (R Z1196 u83 83) 87)⟩,⟨Z2060,Z6486,Z2060,Z2060⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R (R Z7344 u16 16) u30 30) u80 80),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4425 u90 90),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1495,(R Z5160 u78 78),Z1495,Z1495⟩,⟨(R u107 Z2234 107),(R (R Z6855 u30 30) u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3237,(R Z7456 u30 30),Z3237,Z3237⟩⟩,⟨⟨Z618,Z4650,Z618,Z618⟩,⟨(R Z1675 u80 80),Z5465,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6997,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3467,Z7647,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,Z7821,(R u65 Z118 65)⟩,⟨Z1093,Z4889,Z1093,Z1093⟩,⟨Z1969,Z5818,Z1969,Z1969⟩,⟨(R u113 Z2712 113),(R Z7258 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z300,Z4092,Z300,Z300⟩,⟨(R u84 Z1238 84),Z5037,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2086,(R (R Z6598 u30 30) u64 64),Z2086,Z2086⟩,⟨(R u60 Z2962 60),(R (R (R Z7367 u16 16) u30 30) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z476,(R Z4447 u90 90),Z476,Z476⟩,⟨(R (R Z1569 u78 78) u126 126),Z5214,(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u43 Z2251 43),(R (R (R Z6918 u16 16) u80 80) u83 83),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7503 u30 30) u83 83),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4736,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1768,Z5498,Z1768,Z1768⟩,⟨(R Z2485 u80 80),(R Z7030 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3545,Z7675,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,Z7728,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4767 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1850,(R Z5625 u90 90),Z1850,Z1850⟩,⟨Z2522,(R Z7140 u30 30),Z2522,Z2522⟩⟩,⟨⟨Z185,Z3863,Z185,Z185⟩,⟨Z1130,Z4930,Z1130,Z1130⟩,⟨Z1995,(R Z6198 u30 30),Z1995,Z1995⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7300 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4154 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1330 u30 30),(R Z5095 u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2195,(R (R Z6732 u16 16) u80 80),Z2195,Z2195⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z7394 u16 16) u64 64) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4556,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1608,Z5271,Z1608,Z1608⟩,⟨(R u109 Z2315 109),Z6944,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3378,Z7584,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,(R Z7765 u64 64),(R u1 Z37 1)⟩,⟨(R u84 Z1027 84),Z4812,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1884,Z5719,Z1884,Z1884⟩,⟨(R u113 Z2555 113),Z7190,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3885,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1146,(R Z4983 u90 90),Z1146,Z1146⟩,⟨Z2048,(R (R Z6286 u16 16) u80 80),Z2048,Z2048⟩,⟨(R Z2834 u120 120),(R (R Z7332 u16 16) u80 80),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z380,Z4229,Z380,Z380⟩,⟨(R (R Z1434 u20 20) u27 27),(R Z5142 u78 78),(R (R Z1434 u20 20) u27 27),(R (R Z1434 u20 20) u27 27)⟩,⟨(R u43 Z2218 43),Z6814,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z3153 u126 126),Z7434,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z590 u16 16),Z4600,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5433 u90 90),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2334 45),Z6972,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3439,Z7621,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R (R Z7786 u30 30) u64 64),(R u65 Z69 65)⟩,⟨(R Z1063 u23 23),Z4862,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1943,Z5763,Z1943,Z1943⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7234,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z277,(R Z4050 u78 78),Z277,Z277⟩,⟨Z1201,Z5016,Z1201,Z1201⟩,⟨Z2064,Z6554,Z2064,Z2064⟩,⟨(R u113 Z2921 113),(R (R (R Z7353 u16 16) u30 30) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4430 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1500,(R Z5167 u78 78),Z1500,Z1500⟩,⟨(R u107 Z2239 107),Z6889,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3242,(R (R Z7460 u30 30) u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u45 Z628 45),Z4672,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5472,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7002 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3495,(R Z7654 u30 30),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z146,Z3773,Z7833,Z146⟩,⟨Z1099,(R Z4906 u78 78),Z1099,Z1099⟩,⟨Z1975,Z5838,Z1975,Z1975⟩,⟨(R u113 Z2719 113),(R Z7263 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z323 u23 23),Z4104,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1254,Z5050,Z1254,Z1254⟩,⟨(R Z2096 u120 120),(R Z6669 u64 64),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R Z7372 u16 16) u80 80),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z484,(R Z4452 u90 90),Z484,Z484⟩,⟨Z1575,(R Z5236 u90 90),Z1575,Z1575⟩,⟨(R u107 Z2272 107),(R (R Z6922 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3319,(R (R Z7532 u30 30) u83 83),Z3319,Z3319⟩⟩,⟨⟨Z724,Z4742,Z724,Z724⟩,⟨Z1774,(R Z5600 u90 90),Z1774,Z1774⟩,⟨(R u113 Z2506 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3566,Z7679,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R Z7734 u30 30),(R u65 Z24 65)⟩,⟨(R Z906 u20 20),Z4774,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1858,(R Z5632 u90 90),Z1858,Z1858⟩,⟨(R u49 Z2527 49),(R (R Z7144 u30 30) u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z194,Z3873,Z194,Z194⟩,⟨Z1134,(R Z4953 u90 90),Z1134,Z1134⟩,⟨Z2018,(R (R Z6244 u16 16) u80 80),Z2018,Z2018⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7305 u16 16) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z356,(R Z4166 u78 78),Z356,Z356⟩,⟨(R u91 Z1393 91),(R (R Z5116 u78 78) u90 90),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2201,(R (R Z6767 u16 16) u80 80),Z2201,Z2201⟩,⟨Z3105,(R (R Z7402 u30 30) u83 83),Z3105,Z3105⟩⟩,⟨⟨(R u107 Z551 107),Z4565,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u87 Z1612 87),Z5279,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2322 109),(R Z6955 u83 83),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3395,(R Z7597 u30 30),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3683,(R Z7773 u30 30),(R u1 Z41 1)⟩,⟨(R u84 Z1031 84),(R Z4830 u90 90),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1888,Z5731,Z1888,Z1888⟩,⟨(R u49 Z2576 49),Z7200,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z250,(R Z3980 u78 78),Z250,Z250⟩,⟨(R u87 Z1178 87),(R Z4990 u90 90),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u56 Z2052 56),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2846 56),(R (R Z7336 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z389,Z4236,Z389,Z389⟩,⟨(R u84 Z1456 84),(R Z5149 u78 78),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u43 Z2224 43),Z6824,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R u62 (R Z3182 u30 30) 62) u64 64),(R Z7443 u64 64),(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩⟩,⟨⟨Z605,Z4625,Z605,Z605⟩,⟨Z1660,(R Z5437 u90 90),Z1660,Z1660⟩,⟨(R u45 Z2338 45),Z6980,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3455,(R Z7626 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z88,Z3739,(R (R Z7790 u30 30) u64 64),Z88⟩,⟨(R Z1068 u23 23),Z4875,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1953,Z5774,Z1953,Z1953⟩,⟨(R u84 Z2670 84),(R Z7239 u30 30),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z289,Z4064,Z289,Z289⟩,⟨(R u56 Z1221 56),Z5023,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2068 56),(R Z6577 u30 30),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2946,(R (R Z7358 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z455,(R Z4436 u90 90),Z455,Z455⟩,⟨Z1513,(R Z5177 u78 78),Z1513,Z1513⟩,⟨(R u43 Z2243 43),Z6905,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3260,Z7477,Z3260,Z3260⟩⟩,⟨⟨(R u109 Z657 109),Z4676,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5476,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7006 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3501,(R Z7658 u30 30),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3827,Z7838,(R Z162 u20 20)⟩,⟨Z1107,(R Z4912 u78 78),Z1107,Z1107⟩,⟨Z1982,Z6034,Z1982,Z1982⟩,⟨Z2731,(R Z7282 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z331,(R Z4122 u78 78),Z331,Z331⟩,⟨(R u91 Z1296 91),(R Z5063 u78 78),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R Z2101 u120 120),Z6694,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u60 (R u43 Z3002 43) 60),(R (R Z7381 u16 16) u80 80),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4468 u90 90),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z5240 u90 90),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u45 Z2299 45),(R (R Z6927 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3326,(R (R Z7536 u30 30) u83 83),Z3326,Z3326⟩⟩,⟨⟨(R Z749 u16 16),Z4746,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1780,(R Z5607 u90 90),Z1780,Z1780⟩,⟨(R u113 Z2510 113),(R (R Z7062 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3591,Z7683,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3654,(R Z7739 u30 30),(R u65 Z28 65)⟩,⟨(R u84 Z922 84),Z4779,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1864,(R Z5642 u90 90),Z1864,Z1864⟩,⟨(R u49 Z2531 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3877,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1138,Z4958,Z1138,Z1138⟩,⟨Z2028,(R (R (R Z6260 u16 16) u30 30) u80 80),Z2028,Z2028⟩,⟨(R u56 Z2792 56),(R (R (R (R Z7319 u16 16) u64 64) u80 80) u83 83),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z363,(R Z4186 u78 78),Z363,Z363⟩,⟨(R u91 (R Z1410 u83 83) 91),(R (R Z5120 u78 78) u90 90),(R u91 (R Z1410 u83 83) 91),(R u91 (R Z1410 u83 83) 91)⟩,⟨Z2205,(R (R Z6773 u16 16) u80 80),Z2205,Z2205⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7419,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4569,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u91 (R u87 Z1616 87) 91),Z5287,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u109 Z2326 109),Z6961,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3415,(R Z7601 u30 30),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,(R Z7778 u30 30),(R u1 Z45 1)⟩,⟨(R u84 Z1035 84),(R Z4837 u90 90),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u45 Z1898 45),Z5746,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2591 49),Z7217,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z262,Z4010,Z262,Z262⟩,⟨(R u87 Z1189 87),Z5005,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2056,Z6454,Z2056,Z2056⟩,⟨(R u56 Z2853 56),(R (R Z7340 u16 16) u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z400 u80 80),Z4340,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1490 u30 30),(R Z5156 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2229 107),(R Z6851 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3232 u64 64),(R Z7452 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z614 u80 80),Z4632,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1669,Z5455,Z1669,Z1669⟩,⟨(R u109 Z2360 109),Z6988,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3462,Z7633,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3760,(R (R Z7795 u30 30) u64 64),(R u1 Z100 1)⟩,⟨Z1076,Z4882,Z1076,Z1076⟩,⟨Z1964,Z5791,Z1964,Z1964⟩,⟨(R u49 Z2688 49),(R Z7248 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z296,Z4080,Z296,Z296⟩,⟨(R u87 Z1230 87),Z5030,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2079,(R Z6584 u30 30),Z2079,Z2079⟩,⟨(R u62 (R u60 Z2957 60) 62),(R (R (R Z7363 u16 16) u30 30) u80 80),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z470,(R Z4443 u90 90),Z470,Z470⟩,⟨Z1518,(R Z5209 u90 90),Z1518,Z1518⟩,⟨(R u43 Z2247 43),Z6913,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3300,(R Z7488 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R u109 Z664 109),Z4692,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1744,Z5483,Z1744,Z1744⟩,⟨Z2478,(R Z7021 u64 64),Z2478,Z2478⟩,⟨Z3521,Z7669,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3831,Z7843,(R u84 Z173 84)⟩,⟨(R Z1119 u30 30),(R Z4916 u78 78),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1986,(R Z6068 u30 30),Z1986,Z1986⟩,⟨(R u56 Z2746 56),(R Z7289 u64 64),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z335,(R (R Z4138 u78 78) u90 90),Z335,Z335⟩,⟨Z1311,(R Z5067 u78 78),Z1311,Z1311⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6713,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3037 107),(R (R Z7386 u16 16) u80 80),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4524,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u87 Z1600 87),Z5258,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2307 45),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3339,Z7567,Z3339,Z3339⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4755 u78 78) u90 90),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u43 Z1789 43),(R Z5611 u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2514 113),(R Z7073 u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3609,Z7693,Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3617,(R Z7701 u30 30),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4761 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1833,(R Z5619 u90 90),Z1833,Z1833⟩,⟨(R u113 Z2519 113),(R Z7128 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3860,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1127,Z4927,Z1127,Z1127⟩,⟨Z1992,(R Z6134 u30 30),Z1992,Z1992⟩,⟨Z2770,(R (R Z7296 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u87 Z343 87),(R Z4150 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1322,(R Z5092 u78 78),Z1322,Z1322⟩,⟨Z2175,Z6724,Z2175,Z2175⟩,⟨(R u60 Z3061 60),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u43 Z521 43),Z4532,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u91 Z1605 91),Z5267,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u45 Z2312 45),(R Z6937 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3372,Z7576,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3671,Z7759,(R u65 Z34 65)⟩,⟨(R (R Z960 u20 20) u27 27),Z4805,(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1876,Z5711,Z1876,Z1876⟩,⟨(R u113 Z2552 113),(R (R Z7184 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3882,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1143,(R Z4980 u90 90),Z1143,Z1143⟩,⟨Z2044,(R (R Z6278 u16 16) u80 80),Z2044,Z2044⟩,⟨Z2830,(R (R Z7328 u16 16) u80 80),Z2830,Z2830⟩⟩,⟨⟨(R Z375 u16 16),Z4214,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u60 Z1426 60),(R Z5139 u78 78),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u43 Z2214 43),Z6786,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3147 109),Z7430,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z587 u16 16),Z4588,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5302,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u45 Z2331 45),Z6969,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3434,Z7613,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3715,(R Z7783 u30 30),(R u65 Z66 65)⟩,⟨(R u84 (R Z1040 u83 83) 84),Z4859,(R u84 (R Z1040 u83 83) 84),(R u84 (R Z1040 u83 83) 84)⟩,⟨(R u109 Z1925 109),Z5760,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2626 u83 83),Z7227,(R Z2626 u83 83),(R Z2626 u83 83)⟩⟩,⟨⟨Z270,Z4030,Z270,Z270⟩,⟨(R u87 (R Z1197 u83 83) 87),Z5013,(R u87 (R Z1197 u83 83) 87),(R u87 (R Z1197 u83 83) 87)⟩,⟨(R u56 Z2061 56),(R Z6490 u64 64),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7349 u16 16) u80 80),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4427 u90 90),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1497,(R Z5164 u78 78),Z1497,Z1497⟩,⟨(R u107 Z2236 107),(R Z6877 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3238,(R Z7457 u30 30),Z3238,Z3238⟩⟩,⟨⟨(R u45 Z622 45),Z4651,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1676 u80 80),Z5466,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6999,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3488,Z7648,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3765,(R Z7822 u64 64),(R u65 Z125 65)⟩,⟨Z1095,Z4893,Z1095,Z1095⟩,⟨Z1970,Z5823,Z1970,Z1970⟩,⟨(R u113 Z2713 113),(R Z7259 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z309,Z4096,Z309,Z309⟩,⟨(R u84 Z1239 84),Z5041,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2088,(R (R Z6600 u30 30) u64 64),Z2088,Z2088⟩,⟨(R u62 Z2965 62),(R (R (R Z7368 u16 16) u30 30) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z477,(R Z4448 u90 90),Z477,Z477⟩,⟨(R (R (R Z1570 u78 78) u90 90) u126 126),Z5216,(R (R (R Z1570 u78 78) u90 90) u126 126),(R (R (R Z1570 u78 78) u90 90) u126 126)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z6919 u16 16) u80 80),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R (R Z3315 u120 120) u124 124),(R (R Z7513 u30 30) u83 83),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4738 u90 90),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1770,Z5502,Z1770,Z1770⟩,⟨(R Z2486 u80 80),Z7032,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3553,Z7676,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R Z7729 u64 64),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4769,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1851,(R Z5626 u90 90),Z1851,Z1851⟩,⟨(R u49 Z2523 49),(R Z7141 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3864,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1131,Z4931,Z1131,Z1131⟩,⟨Z1996,Z6218,Z1996,Z1996⟩,⟨(R Z2783 u120 120),(R (R Z7301 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z348,(R Z4156 u78 78),Z348,Z348⟩,⟨(R Z1333 u30 30),(R Z5096 u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2196,Z6736,Z2196,Z2196⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7395 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u107 Z545 107),Z4560,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5272,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u109 Z2316 109),(R Z6945 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3380,(R Z7588 u30 30),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,(R Z7768 u64 64),(R u1 Z38 1)⟩,⟨(R u84 Z1028 84),(R Z4827 u90 90),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1885,Z5724,Z1885,Z1885⟩,⟨(R u113 Z2556 113),Z7191,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3886,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1147,(R Z4984 u90 90),Z1147,Z1147⟩,⟨Z2049,(R (R Z6288 u16 16) u80 80),Z2049,Z2049⟩,⟨(R u56 Z2841 56),(R (R Z7333 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z382,Z4230,Z382,Z382⟩,⟨(R u91 (R u84 Z1444 84) 91),(R Z5143 u78 78),(R u91 (R u84 Z1444 84) 91),(R u91 (R u84 Z1444 84) 91)⟩,⟨(R u43 Z2221 43),(R Z6820 u30 30),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7435 u30 30),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4604,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5434 u90 90),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6973 u30 30),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3451,(R Z7622 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R Z7787 u30 30),(R u65 Z70 65)⟩,⟨(R Z1064 u23 23),Z4863,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1946,Z5767,Z1946,Z1946⟩,⟨(R u56 Z2640 56),Z7236,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z283,(R Z4052 u78 78),Z283,Z283⟩,⟨Z1215,Z5020,Z1215,Z1215⟩,⟨(R u56 Z2065 56),(R Z6566 u64 64),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u113 Z2924 113),(R (R Z7354 u16 16) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4431 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1501,(R Z5171 u78 78),Z1501,Z1501⟩,⟨(R u107 Z2240 107),(R Z6892 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3246,Z7468,Z3246,Z3246⟩⟩,⟨⟨(R u45 Z631 45),Z4673,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5473,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2435,(R Z7003 u30 30),Z2435,Z2435⟩,⟨Z3496,(R Z7655 u30 30),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z150,Z3774,Z7834,Z150⟩,⟨Z1101,(R (R Z4908 u78 78) u90 90),Z1101,Z1101⟩,⟨Z1979,Z5842,Z1979,Z1979⟩,⟨(R u113 Z2720 113),(R (R Z7264 u30 30) u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z328,Z4118,Z328,Z328⟩,⟨(R Z1278 u27 27),(R Z5058 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R Z2098 u120 120),(R Z6672 u64 64),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R Z7375 u16 16) u80 80),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z485,(R Z4465 u90 90),Z485,Z485⟩,⟨Z1576,(R Z5237 u90 90),Z1576,Z1576⟩,⟨(R u107 Z2273 107),(R (R (R Z6923 u16 16) u30 30) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3321,(R (R Z7533 u30 30) u83 83),Z3321,Z3321⟩⟩,⟨⟨(R Z746 u16 16),Z4743,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1775,(R Z5601 u90 90),Z1775,Z1775⟩,⟨(R u113 Z2507 113),(R (R Z7056 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3570,Z7680,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R Z7735 u30 30),(R u65 Z25 65)⟩,⟨(R Z907 u20 20),Z4775,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1859,(R Z5633 u90 90),Z1859,Z1859⟩,⟨(R u49 Z2528 49),Z7161,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3874,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1135,Z4955,Z1135,Z1135⟩,⟨Z2020,(R (R Z6248 u16 16) u80 80),Z2020,Z2020⟩,⟨Z2787,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z357,(R Z4168 u78 78),Z357,Z357⟩,⟨(R u91 (R Z1407 u83 83) 91),(R (R Z5117 u78 78) u90 90),(R u91 (R Z1407 u83 83) 91),(R u91 (R Z1407 u83 83) 91)⟩,⟨Z2202,(R (R Z6769 u16 16) u80 80),Z2202,Z2202⟩,⟨(R u62 (R u45 Z3108 45) 62),Z7411,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4566,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u87 Z1613 87),Z5280,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2323 109),(R (R Z6958 u64 64) u83 83),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3397,(R Z7598 u30 30),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3684,(R (R Z7775 u30 30) u64 64),(R u1 Z42 1)⟩,⟨(R u84 Z1032 84),(R Z4831 u90 90),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1889,Z5732,Z1889,Z1889⟩,⟨(R u49 Z2579 49),(R Z7201 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z256,(R Z3998 u90 90),Z256,Z256⟩,⟨(R u87 Z1182 87),Z5002,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2053,(R Z6314 u30 30),Z2053,Z2053⟩,⟨(R u56 Z2847 56),(R (R Z7337 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z392,Z4252,Z392,Z392⟩,⟨Z1466,(R Z5150 u78 78),Z1466,Z1466⟩,⟨(R u43 Z2225 43),(R Z6839 u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u62 (R Z3183 u30 30) 62),(R Z7444 u30 30),(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩,⟨⟨Z606,Z4626,Z606,Z606⟩,⟨Z1662,(R Z5438 u90 90),Z1662,Z1662⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6981 u64 64),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3456,Z7628,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R Z7792 u30 30),(R u1 Z89 1)⟩,⟨(R u87 Z1070 87),Z4876,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1955,Z5778,Z1955,Z1955⟩,⟨(R (R Z2675 u120 120) u124 124),Z7244,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z292,(R Z4069 u90 90),Z292,Z292⟩,⟨(R (R Z1222 u20 20) u23 23),Z5024,(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨(R u56 Z2069 56),(R Z6578 u30 30),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u62 (R u60 Z2947 60) 62),(R (R Z7360 u16 16) u80 80),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z459,(R Z4438 u90 90),Z459,Z459⟩,⟨Z1514,(R Z5178 u78 78),Z1514,Z1514⟩,⟨(R u43 Z2244 43),Z6906,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3261,(R Z7478 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u109 Z659 109),Z4689,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1731,Z5480,Z1731,Z1731⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7007 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3505,(R (R Z7659 u30 30) u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3828,(R Z7839 u64 64),(R Z164 u20 20)⟩,⟨Z1108,(R Z4913 u78 78),Z1108,Z1108⟩,⟨Z1983,(R (R Z6038 u16 16) u80 80),Z1983,Z1983⟩,⟨Z2734,Z7285,Z2734,Z2734⟩⟩,⟨⟨(R u87 Z332 87),(R Z4124 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1305 u90 90),(R Z5064 u78 78),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6698 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R Z507 u78 78),Z4514,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1594 u23 23) u27 27),(R Z5241 u90 90),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u45 Z2300 45),(R (R Z6928 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3327,(R (R Z7537 u30 30) u83 83),Z3327,Z3327⟩⟩,⟨⟨Z750,Z4750,Z750,Z750⟩,⟨Z1781,(R Z5608 u90 90),Z1781,Z1781⟩,⟨(R u113 Z2511 113),(R (R Z7064 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3595,(R Z7684 u64 64),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3656,(R (R Z7740 u30 30) u64 64),(R u65 Z29 65)⟩,⟨(R Z934 u90 90),Z4783,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1867,(R Z5646 u90 90),Z1867,Z1867⟩,⟨(R u49 Z2532 49),(R (R Z7176 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3878,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1139,Z4959,Z1139,Z1139⟩,⟨Z2032,(R (R Z6262 u16 16) u80 80),Z2032,Z2032⟩,⟨(R u56 Z2793 56),(R (R Z7320 u16 16) u80 80),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z365,(R Z4188 u78 78),Z365,Z365⟩,⟨(R u91 (R Z1411 u83 83) 91),(R (R Z5121 u78 78) u90 90),(R u91 (R Z1411 u83 83) 91),(R u91 (R Z1411 u83 83) 91)⟩,⟨Z2206,(R (R Z6774 u16 16) u80 80),Z2206,Z2206⟩,⟨(R u45 Z3119 45),(R Z7422 u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z565,Z4570,Z565,Z565⟩,⟨(R u91 Z1617 91),Z5291,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u109 Z2327 109),(R Z6962 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3417,(R Z7602 u30 30),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,(R Z7779 u30 30),(R u65 Z62 65)⟩,⟨(R u84 (R Z1036 u83 83) 84),Z4849,(R u84 (R Z1036 u83 83) 84),(R u84 (R Z1036 u83 83) 84)⟩,⟨(R u45 Z1899 45),Z5753,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2602 113),Z7222,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z263,Z4012,Z263,Z263⟩,⟨(R u87 Z1190 87),Z5006,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u56 Z2057 56),(R Z6458 u30 30),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2856 56),(R (R Z7341 u16 16) u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z401 u80 80),Z4348,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1491 u30 30),(R Z5157 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2230 107),(R Z6852 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3234 u64 64),(R Z7453 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z615,Z4646,Z615,Z615⟩,⟨(R Z1672 u80 80),Z5456,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6990,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3463,Z7639,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R (R Z7796 u30 30) u64 64),(R u1 Z104 1)⟩,⟨Z1077,Z4883,Z1077,Z1077⟩,⟨Z1965,Z5797,Z1965,Z1965⟩,⟨(R u49 Z2693 49),Z7253,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z297 u78 78),Z4082,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 (R u84 Z1232 84) 87),Z5031,(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨Z2080,(R Z6586 u30 30),Z2080,Z2080⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (R (R Z7364 u16 16) u30 30) u80 80),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z471,(R Z4444 u90 90),Z471,Z471⟩,⟨Z1547,Z5211,Z1547,Z1547⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6915,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(R Z7489 u83 83),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R Z665 u78 78),Z4708,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1754,Z5487,Z1754,Z1754⟩,⟨Z2482,Z7023,Z2482,Z2482⟩,⟨Z3525,(R Z7672 u64 64),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3832,(R Z7845 u64 64),(R u84 Z175 84)⟩,⟨(R Z1121 u30 30),(R Z4920 u78 78),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1988,Z6085,Z1988,Z1988⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z7292 u64 64),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4140 u78 78) u90 90),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1315,(R Z5068 u78 78),Z1315,Z1315⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6715 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4528,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1601,Z5259,Z1601,Z1601⟩,⟨(R u45 Z2308 45),Z6933,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3351,Z7568,Z3351,Z3351⟩⟩,⟨⟨(R Z775 u80 80),(R Z4757 u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u43 Z1792 43),(R Z5612 u90 90),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2515 113),(R (R Z7086 u30 30) u83 83),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3613,Z7695,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R Z7703 u30 30),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4762 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1837,(R Z5620 u90 90),Z1837,Z1837⟩,⟨(R u113 Z2520 113),(R Z7138 u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3861,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1128,Z4928,Z1128,Z1128⟩,⟨Z1993,(R (R Z6170 u16 16) u80 80),Z1993,Z1993⟩,⟨Z2779,(R (R Z7297 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z344,(R Z4151 u78 78),Z344,Z344⟩,⟨Z1323,(R Z5093 u78 78),Z1323,Z1323⟩,⟨Z2176,Z6727,Z2176,Z2176⟩,⟨(R u60 Z3067 60),(R (R Z7392 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u43 Z525 43),Z4536,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u87 Z1606 87),Z5268,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2313 109),Z6939,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3373,(R Z7577 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3672,Z7761,Z35⟩,⟨(R (R Z962 u23 23) u27 27),Z4807,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1879,Z5712,Z1879,Z1879⟩,⟨(R u113 Z2553 113),(R (R Z7186 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3883,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1144,(R Z4981 u90 90),Z1144,Z1144⟩,⟨Z2046,(R (R Z6280 u16 16) u80 80),Z2046,Z2046⟩,⟨(R u87 Z2831 87),(R (R Z7330 u16 16) u80 80),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z377 u16 16),Z4216,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u60 Z1429 60),(R Z5140 u78 78),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u43 Z2216 43),(R (R Z6797 u30 30) u83 83),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3150 109),Z7432,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z588 u16 16),Z4592,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5306,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6970 u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3436,Z7614,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R Z7784 u30 30),(R u65 Z67 65)⟩,⟨(R u84 Z1041 84),Z4860,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u109 Z1931 109),Z5761,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2628,Z7228,Z2628,Z2628⟩⟩,⟨⟨Z272,Z4032,Z272,Z272⟩,⟨(R u87 Z1198 87),Z5014,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2062,(R Z6532 u64 64),Z2062,Z2062⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7351 u16 16) u80 80),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4428 u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1498,(R Z5165 u78 78),Z1498,Z1498⟩,⟨(R u107 Z2237 107),(R Z6880 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3239,(R Z7458 u30 30),Z3239,Z3239⟩⟩,⟨⟨(R u45 Z625 45),Z4652,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1677 u80 80),Z5467,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7000 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3489,Z7650,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,(R Z7826 u64 64),(R u65 Z127 65)⟩,⟨Z1096,Z4897,Z1096,Z1096⟩,⟨Z1972,Z5827,Z1972,Z1972⟩,⟨(R u113 Z2714 113),(R Z7260 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z315,Z4098,Z315,Z315⟩,⟨Z1241,Z5042,Z1241,Z1241⟩,⟨Z2090,Z6638,Z2090,Z2090⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z478,(R Z4449 u90 90),Z478,Z478⟩,⟨(R (R (R Z1571 u78 78) u90 90) u126 126),Z5217,(R (R (R Z1571 u78 78) u90 90) u126 126),(R (R (R Z1571 u78 78) u90 90) u126 126)⟩,⟨(R u107 Z2269 107),(R (R Z6920 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R Z7522 u30 30) u83 83),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R Z696 u30 30),Z4740,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1771,(R Z5598 u90 90),Z1771,Z1771⟩,⟨(R u49 Z2495 49),(R Z7033 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3557,(R Z7677 u64 64),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R Z7732 u64 64),(R u65 Z22 65)⟩,⟨Z883,(R Z4771 u90 90),Z883,Z883⟩,⟨Z1853,(R Z5627 u90 90),Z1853,Z1853⟩,⟨(R u49 Z2525 49),(R Z7142 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3866,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1132,Z4932,Z1132,Z1132⟩,⟨Z2006,(R (R Z6236 u16 16) u80 80),Z2006,Z2006⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7302 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z353,(R Z4160 u78 78),Z353,Z353⟩,⟨(R u91 Z1387 91),(R Z5097 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2197,(R Z6739 u30 30),Z2197,Z2197⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R (R Z7396 u16 16) u64 64) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u107 Z547 107),Z4562,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u91 Z1610 91),Z5276,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u109 Z2317 109),(R Z6946 u83 83),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3385,Z7592,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,(R Z7769 u30 30),(R u1 Z39 1)⟩,⟨(R u84 Z1029 84),(R Z4828 u90 90),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1886,Z5726,Z1886,Z1886⟩,⟨(R u113 Z2557 113),Z7192,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z247,Z3976,Z247,Z247⟩,⟨(R u87 Z1176 87),(R Z4985 u90 90),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2050,(R (R (R Z6289 u16 16) u64 64) u80 80),Z2050,Z2050⟩,⟨(R u56 Z2843 56),(R (R (R Z7334 u16 16) u30 30) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z383,Z4231,Z383,Z383⟩,⟨(R u91 Z1445 91),(R Z5147 u78 78),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u43 Z2222 43),Z6822,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R u62 (R Z3180 u30 30) 62) u64 64),Z7440,(R (R u62 (R Z3180 u30 30) 62) u64 64),(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩⟩,⟨⟨Z593,Z4620,Z593,Z593⟩,⟨Z1653,(R Z5435 u90 90),Z1653,Z1653⟩,⟨(R u45 Z2336 45),Z6976,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3452,Z7623,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R Z7788 u30 30),(R u65 Z71 65)⟩,⟨(R Z1065 u23 23),Z4867,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1949,Z5768,Z1949,Z1949⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7237 u64 64),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z285,Z4056,Z285,Z285⟩,⟨(R u56 Z1216 56),Z5021,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2066 56),(R Z6568 u64 64),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u113 Z2928 113),(R (R Z7356 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4432 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1509,(R Z5172 u78 78),Z1509,Z1509⟩,⟨(R u107 Z2241 107),Z6895,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3252,Z7469,Z3252,Z3252⟩⟩,⟨⟨(R u45 Z633 45),Z4674,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5474,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2456 u64 64),(R Z7004 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3498,(R Z7656 u30 30),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z152,Z3823,(R Z7836 u64 64),Z152⟩,⟨Z1102,(R Z4910 u78 78),Z1102,Z1102⟩,⟨Z1980,Z5856,Z1980,Z1980⟩,⟨(R u113 Z2725 113),Z7270,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u87 Z329 87),Z4119,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u91 Z1292 91),(R (R Z5060 u78 78) u90 90),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R Z2099 u120 120),Z6677,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z7376 u16 16) u64 64) u80 80),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z489,(R Z4466 u90 90),Z489,Z489⟩,⟨Z1582,(R Z5238 u90 90),Z1582,Z1582⟩,⟨(R u107 Z2275 107),(R (R Z6924 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3322,(R (R Z7534 u30 30) u83 83),Z3322,Z3322⟩⟩,⟨⟨(R Z747 u16 16),Z4744,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1778,(R Z5602 u90 90),Z1778,Z1778⟩,⟨(R u113 Z2508 113),(R (R (R Z7059 u16 16) u30 30) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3581,(R Z7681 u64 64),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3652,(R Z7736 u30 30),(R u65 Z26 65)⟩,⟨Z908,Z4777,Z908,Z908⟩,⟨Z1862,(R Z5637 u90 90),Z1862,Z1862⟩,⟨(R u49 Z2529 49),Z7170,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3875,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1136,Z4956,Z1136,Z1136⟩,⟨Z2021,(R (R (R Z6257 u16 16) u30 30) u80 80),Z2021,Z2021⟩,⟨(R u56 Z2789 56),(R (R (R (R Z7311 u16 16) u30 30) u80 80) u83 83),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z359,(R Z4170 u78 78),Z359,Z359⟩,⟨(R u91 (R Z1408 u83 83) 91),(R (R Z5118 u78 78) u90 90),(R u91 (R Z1408 u83 83) 91),(R u91 (R Z1408 u83 83) 91)⟩,⟨Z2203,(R (R (R Z6770 u16 16) u30 30) u80 80),Z2203,Z2203⟩,⟨(R u62 (R u45 Z3111 45) 62),Z7413,(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨(R u107 Z556 107),Z4567,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1614,Z5284,Z1614,Z1614⟩,⟨(R u109 Z2324 109),Z6959,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3399,(R Z7599 u30 30),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3686,(R Z7776 u30 30),(R u1 Z43 1)⟩,⟨(R u84 Z1033 84),(R Z4832 u90 90),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1890,Z5738,Z1890,Z1890⟩,⟨(R u49 Z2587 49),(R (R Z7206 u30 30) u83 83),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z258,(R Z4000 u90 90),Z258,Z258⟩,⟨(R u87 Z1184 87),Z5003,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2054,(R Z6348 u64 64),Z2054,Z2054⟩,⟨(R u56 Z2850 56),(R (R Z7338 u16 16) u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z395,Z4334,Z395,Z395⟩,⟨Z1477,(R Z5151 u78 78),Z1477,Z1477⟩,⟨(R u107 Z2226 107),(R Z6849 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u62 (R Z3184 u30 30) 62) u64 64),Z7449,(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4627,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1664,(R Z5442 u90 90),Z1664,Z1664⟩,⟨(R u109 Z2356 109),Z6982,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3458,(R Z7629 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,(R (R Z7793 u30 30) u64 64),(R u1 Z91 1)⟩,⟨(R u87 Z1071 87),Z4877,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1956,Z5782,Z1956,Z1956⟩,⟨Z2681,Z7246,Z2681,Z2681⟩⟩,⟨⟨(R Z294 u78 78),(R Z4070 u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 (R u84 Z1228 84) 87),Z5028,(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨Z2076,(R Z6580 u30 30),Z2076,Z2076⟩,⟨(R u60 Z2949 60),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z460,(R Z4440 u90 90),Z460,Z460⟩,⟨Z1515,(R Z5182 u78 78),Z1515,Z1515⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6907,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3262,Z7484,Z3262,Z3262⟩⟩,⟨⟨(R u109 Z660 109),Z4690,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1742,Z5481,Z1742,Z1742⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7008 u30 30) u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3517,Z7667,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3829,(R Z7841 u64 64),(R Z165 u20 20)⟩,⟨Z1111,(R Z4914 u78 78),Z1111,Z1111⟩,⟨Z1984,Z6062,Z1984,Z1984⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z7286 u64 64),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z333,(R Z4130 u78 78),Z333,Z333⟩,⟨Z1309,(R Z5065 u78 78),Z1309,Z1309⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6705 u64 64),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u60 (R u43 Z3007 43) 60),(R (R Z7383 u16 16) u80 80),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4516,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R (R Z1598 u23 23) u27 27),(R Z5242 u90 90),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u45 Z2301 45),(R (R Z6929 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3328,(R Z7555 u83 83),Z3328,Z3328⟩⟩,⟨⟨Z762,(R Z4751 u78 78),Z762,Z762⟩,⟨Z1782,(R Z5609 u90 90),Z1782,Z1782⟩,⟨(R u113 Z2512 113),(R (R Z7066 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3606,(R Z7687 u64 64),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3658,Z7744,(R u65 Z30 65)⟩,⟨(R (R (R Z957 u20 20) u23 23) u27 27),(R Z4800 u90 90),(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨Z1869,Z5708,Z1869,Z1869⟩,⟨(R u113 Z2549 113),(R (R Z7177 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3879,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1140,Z4960,Z1140,Z1140⟩,⟨Z2038,(R (R Z6265 u16 16) u80 80),Z2038,Z2038⟩,⟨(R u56 Z2795 56),(R (R Z7322 u16 16) u80 80),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z366,(R Z4204 u90 90),Z366,Z366⟩,⟨(R u91 (R Z1412 u83 83) 91),(R (R Z5122 u78 78) u90 90),(R u91 (R Z1412 u83 83) 91),(R u91 (R Z1412 u83 83) 91)⟩,⟨(R u43 Z2210 43),(R (R Z6775 u16 16) u80 80),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u45 Z3121 45),Z7423,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z573,Z4571,Z573,Z573⟩,⟨(R u87 Z1618 87),Z5292,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2328 109),Z6964,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3418,(R Z7603 u30 30),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,(R Z7780 u30 30),(R u65 Z63 65)⟩,⟨(R u84 (R Z1037 u83 83) 84),Z4853,(R u84 (R Z1037 u83 83) 84),(R u84 (R Z1037 u83 83) 84)⟩,⟨Z1913,Z5754,Z1913,Z1913⟩,⟨(R u113 Z2603 113),Z7223,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z265,Z4020,Z265,Z265⟩,⟨(R u87 Z1194 87),Z5007,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2058,Z6466,Z2058,Z2058⟩,⟨(R u56 Z2859 56),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z402,Z4350,Z402,Z402⟩,⟨Z1493,(R Z5158 u78 78),Z1493,Z1493⟩,⟨(R u107 Z2232 107),(R Z6853 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3235 u64 64),(R Z7454 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z616 u80 80),Z4648,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1673,Z5459,Z1673,Z1673⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6991 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3464,Z7641,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,Z7804,(R u65 Z115 65)⟩,⟨(R u87 Z1082 87),Z4884,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1967,Z5802,Z1967,Z1967⟩,⟨(R u49 Z2694 49),Z7255,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z298 u78 78),Z4084,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 (R u84 Z1233 84) 87),Z5035,(R u87 (R u84 Z1233 84) 87),(R u87 (R u84 Z1233 84) 87)⟩,⟨Z2082,(R Z6590 u30 30),Z2082,Z2082⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R (R Z7365 u16 16) u30 30) u80 80),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z472,(R Z4445 u90 90),Z472,Z472⟩,⟨(R (R Z1567 u90 90) u126 126),Z5212,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u43 Z2249 43),(R Z6916 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R Z7492 u30 30) u83 83),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4733 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1755,Z5488,Z1755,Z1755⟩,⟨(R Z2483 u80 80),(R Z7026 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3531,Z7673,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3854,(R Z7848 u64 64),(R u84 Z177 84)⟩,⟨Z1124,Z4922,Z1124,Z1124⟩,⟨Z1989,Z6089,Z1989,Z1989⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R (R Z7293 u16 16) u80 80) u83 83),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4146 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1316,(R Z5072 u78 78),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6718,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3042 107),(R (R Z7388 u16 16) u80 80),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z512,Z4529,Z512,Z512⟩,⟨Z1602,Z5260,Z1602,Z1602⟩,⟨(R u45 Z2309 45),Z6934,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3352,(R Z7569 u30 30),Z3352,Z3352⟩⟩,⟨⟨Z776,(R Z4758 u78 78),Z776,Z776⟩,⟨(R u107 Z1815 107),(R Z5616 u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2516 113),(R Z7098 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3614,(R Z7696 u64 64),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R Z7722 u64 64),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4763 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1849,(R Z5624 u90 90),Z1849,Z1849⟩,⟨(R u113 Z2521 113),(R Z7139 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3862,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1129,Z4929,Z1129,Z1129⟩,⟨Z1994,Z6186,Z1994,Z1994⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R (R Z7298 u16 16) u30 30) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4152 u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1327,(R Z5094 u78 78),Z1327,Z1327⟩,⟨Z2178,(R Z6730 u64 64),Z2178,Z2178⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7393 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u43 Z530 43),Z4552,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u87 Z1607 87),Z5269,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2314 109),Z6942,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3375,(R Z7579 u30 30),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3674,Z7764,(R u1 Z36 1)⟩,⟨(R u84 Z1026 84),Z4808,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1880,Z5716,Z1880,Z1880⟩,⟨(R u113 Z2554 113),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3884,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1145,(R Z4982 u90 90),Z1145,Z1145⟩,⟨Z2047,(R (R Z6285 u16 16) u80 80),Z2047,Z2047⟩,⟨(R u87 Z2833 87),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z379 u16 16),Z4228,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u60 Z1432 60),(R Z5141 u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u43 Z2217 43),(R Z6809 u30 30),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u109 Z3151 109),(R Z7433 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z589,Z4596,Z589,Z589⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5432 u90 90),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2333 45),Z6971,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3437,(R Z7617 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R Z7785 u30 30),(R u65 Z68 65)⟩,⟨Z1042,Z4861,Z1042,Z1042⟩,⟨Z1939,Z5762,Z1939,Z1939⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7229 u30 30),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z276,Z4048,Z276,Z276⟩,⟨(R u87 (R Z1199 u83 83) 87),Z5015,(R u87 (R Z1199 u83 83) 87),(R u87 (R Z1199 u83 83) 87)⟩,⟨(R u56 Z2063 56),(R Z6534 u30 30),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u49 Z2902 49),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4429 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1499,(R Z5166 u78 78),Z1499,Z1499⟩,⟨(R u107 Z2238 107),(R (R Z6885 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3241,(R Z7459 u30 30),Z3241,Z3241⟩⟩,⟨⟨(R u45 Z627 45),Z4656,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5468,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7001 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3491,(R Z7653 u30 30),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3769,(R Z7829 u64 64),Z141⟩,⟨Z1098,(R Z4904 u78 78),Z1098,Z1098⟩,⟨Z1973,Z5831,Z1973,Z1973⟩,⟨(R u113 Z2718 113),(R Z7261 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z318,Z4100,Z318,Z318⟩,⟨(R u84 Z1244 84),Z5046,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2093,Z6657,Z2093,Z2093⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R Z7371 u16 16) u80 80),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z483,(R Z4450 u90 90),Z483,Z483⟩,⟨Z1572,Z5221,Z1572,Z1572⟩,⟨(R u107 Z2270 107),(R (R Z6921 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3317,(R (R Z7531 u30 30) u83 83),Z3317,Z3317⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4741,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1772,(R Z5599 u90 90),Z1772,Z1772⟩,⟨(R u49 Z2505 49),(R Z7036 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3560,Z7678,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R Z7733 u30 30),(R u65 Z23 65)⟩,⟨(R Z905 u20 20),Z4773,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1856,(R Z5631 u90 90),Z1856,Z1856⟩,⟨(R u49 Z2526 49),(R Z7143 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z189,Z3868,Z189,Z189⟩,⟨Z1133,Z4936,Z1133,Z1133⟩,⟨Z2017,(R (R Z6242 u16 16) u80 80),Z2017,Z2017⟩,⟨(R Z2785 u126 126),(R (R Z7303 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z354,(R Z4164 u78 78),Z354,Z354⟩,⟨(R u91 Z1392 91),(R Z5101 u78 78),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2200,(R Z6755 u30 30),Z2200,Z2200⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z7397 u16 16) u64 64) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4564,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u91 Z1611 91),Z5278,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u109 Z2320 109),(R (R Z6950 u30 30) u83 83),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3393,Z7593,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3682,(R Z7771 u30 30),(R u1 Z40 1)⟩,⟨(R u84 Z1030 84),(R Z4829 u90 90),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1887,Z5727,Z1887,Z1887⟩,⟨(R u113 Z2558 113),(R Z7193 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z249,(R Z3978 u78 78),Z249,Z249⟩,⟨(R u87 Z1177 87),(R Z4986 u90 90),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2051,(R (R (R Z6290 u16 16) u64 64) u80 80),Z2051,Z2051⟩,⟨(R u56 Z2844 56),(R (R Z7335 u16 16) u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z386,Z4232,Z386,Z386⟩,⟨(R u91 (R u84 Z1447 84) 91),(R Z5148 u78 78),(R u91 (R u84 Z1447 84) 91),(R u91 (R u84 Z1447 84) 91)⟩,⟨(R u43 Z2223 43),Z6823,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R u62 (R Z3181 u30 30) 62) u64 64),Z7442,(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩⟩,⟨⟨Z594,Z4624,Z594,Z594⟩,⟨Z1655,(R Z5436 u90 90),Z1655,Z1655⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6978,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3454,Z7625,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z87,Z3737,(R Z7789 u30 30),Z87⟩,⟨Z1067,Z4870,Z1067,Z1067⟩,⟨Z1950,Z5769,Z1950,Z1950⟩,⟨(R u84 Z2664 84),Z7238,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z286,Z4062,Z286,Z286⟩,⟨(R u56 Z1217 56),Z5022,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2067,(R Z6574 u30 30),Z2067,Z2067⟩,⟨Z2942,(R (R Z7357 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z449 65),(R Z4434 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1510,(R Z5173 u78 78),Z1510,Z1510⟩,⟨Z2242,Z6904,Z2242,Z2242⟩,⟨Z3258,Z7475,Z3258,Z3258⟩⟩,⟨⟨(R u45 Z634 45),Z4675,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5475,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2457 u16 16),(R Z7005 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3500,(R Z7657 u30 30),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z159,Z3826,Z7837,Z159⟩,⟨Z1105,(R Z4911 u78 78),Z1105,Z1105⟩,⟨Z1981,(R Z5994 u30 30),Z1981,Z1981⟩,⟨(R u113 Z2726 113),Z7281,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z330,Z4120,Z330,Z330⟩,⟨(R u91 Z1293 91),(R Z5062 u78 78),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R Z2100 u120 120),(R Z6686 u64 64),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2999,(R (R Z7379 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z500,(R Z4467 u90 90),Z500,Z500⟩,⟨Z1588,(R Z5239 u90 90),Z1588,Z1588⟩,⟨(R u107 Z2277 107),(R (R Z6926 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3325,(R (R Z7535 u30 30) u83 83),Z3325,Z3325⟩⟩,⟨⟨(R Z748 u16 16),Z4745,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1779,(R Z5603 u90 90),Z1779,Z1779⟩,⟨(R u113 Z2509 113),(R (R Z7060 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3589,Z7682,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3653,(R Z7738 u30 30),(R u65 Z27 65)⟩,⟨(R u84 Z921 84),Z4778,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1863,(R Z5638 u90 90),Z1863,Z1863⟩,⟨(R u49 Z2530 49),(R Z7172 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3876,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1137,Z4957,Z1137,Z1137⟩,⟨Z2022,(R (R (R Z6258 u16 16) u30 30) u80 80),Z2022,Z2022⟩,⟨(R u56 Z2790 56),(R (R (R Z7316 u16 16) u80 80) u83 83),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z360,(R Z4172 u78 78),Z360,Z360⟩,⟨(R u91 Z1409 91),(R (R Z5119 u78 78) u90 90),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2204,(R (R Z6771 u16 16) u80 80),Z2204,Z2204⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z7414 u30 30),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4568,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u91 (R u87 Z1615 87) 91),Z5286,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u109 Z2325 109),Z6960,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3412,(R Z7600 u30 30),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3688,(R Z7777 u30 30),(R u1 Z44 1)⟩,⟨(R u84 Z1034 84),(R Z4833 u90 90),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u45 Z1892 45),Z5742,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2588 49),Z7215,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z261,Z4008,Z261,Z261⟩,⟨(R u87 Z1188 87),Z5004,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u56 Z2055 56),(R (R Z6366 u30 30) u83 83),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2852 56),(R (R Z7339 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z398,Z4336,Z398,Z398⟩,⟨(R Z1489 u30 30),(R Z5152 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2228 107),(R Z6850 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3211,Z7451,Z3211,Z3211⟩⟩,⟨⟨(R Z613 u80 80),Z4628,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1666,Z5454,Z1666,Z1666⟩,⟨(R u109 Z2357 109),(R Z6983 u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3460,(R Z7632 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3759,(R Z7794 u30 30),(R u1 Z92 1)⟩,⟨(R u87 Z1072 87),Z4878,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1962,Z5789,Z1962,Z1962⟩,⟨(R u49 Z2682 49),(R Z7247 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4072 u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1229 87),Z5029,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2077,(R Z6582 u30 30),Z2077,Z2077⟩,⟨(R u60 Z2950 60),(R (R (R Z7362 u16 16) u30 30) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z463,(R Z4441 u90 90),Z463,Z463⟩,⟨Z1516,(R Z5186 u78 78),Z1516,Z1516⟩,⟨(R u43 Z2246 43),(R Z6908 u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3263,(R Z7485 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u109 Z663 109),Z4691,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1743,Z5482,Z1743,Z1743⟩,⟨Z2475,Z7018,Z2475,Z2475⟩,⟨Z3519,Z7668,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z172,Z3830,(R Z7842 u64 64),Z172⟩,⟨Z1114,(R Z4915 u78 78),Z1114,Z1114⟩,⟨Z1985,(R Z6066 u30 30),Z1985,Z1985⟩,⟨(R u62 (R u56 Z2745 56) 62),Z7288,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4132 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1310,(R Z5066 u78 78),Z1310,Z1310⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6710 u64 64),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u43 Z3016 43),(R (R Z7384 u16 16) u80 80),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z509 u90 90),Z4520,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u91 Z1599 91),(R Z5246 u90 90),(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u45 Z2306 45),(R (R Z6930 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3337,(R (R Z7563 u64 64) u83 83),Z3337,Z3337⟩⟩,⟨⟨(R Z773 u80 80),(R Z4753 u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1784,(R Z5610 u90 90),Z1784,Z1784⟩,⟨(R u113 Z2513 113),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3608,(R Z7688 u30 30),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3660,(R Z7753 u64 64),(R u65 Z31 65)⟩,⟨(R (R (R Z958 u20 20) u23 23) u27 27),Z4803,(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,⟨Z1870,Z5709,Z1870,Z1870⟩,⟨(R u113 Z2550 113),(R (R Z7178 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3880,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1141,Z4961,Z1141,Z1141⟩,⟨Z2041,(R (R Z6266 u16 16) u80 80),Z2041,Z2041⟩,⟨Z2827,(R (R (R Z7323 u16 16) u30 30) u80 80),Z2827,Z2827⟩⟩,⟨⟨Z369,Z4210,Z369,Z369⟩,⟨Z1413,(R (R Z5126 u78 78) u90 90),Z1413,Z1413⟩,⟨(R u43 Z2212 43),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3143 109),Z7424,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z579,Z4572,Z579,Z579⟩,⟨Z1625,Z5293,Z1625,Z1625⟩,⟨Z2329,Z6966,Z2329,Z2329⟩,⟨Z3432,(R (R Z7604 u30 30) u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3712,(R (R Z7781 u30 30) u64 64),(R u65 Z64 65)⟩,⟨(R u84 (R Z1038 u83 83) 84),Z4854,(R u84 (R Z1038 u83 83) 84),(R u84 (R Z1038 u83 83) 84)⟩,⟨(R u109 Z1918 109),Z5755,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2604 113),Z7225,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z267,Z4026,Z267,Z267⟩,⟨(R u87 (R Z1195 u83 83) 87),Z5011,(R u87 (R Z1195 u83 83) 87),(R u87 (R Z1195 u83 83) 87)⟩,⟨(R u56 Z2059 56),Z6469,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7343 u16 16) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z403 u80 80),Z4352,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1494,(R Z5159 u78 78),Z1494,Z1494⟩,⟨(R u107 Z2233 107),(R Z6854 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3236 u64 64),(R Z7455 u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z617 u80 80),Z4649,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1674 u80 80),Z5464,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6992 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3465,(R Z7642 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,Z7819,(R u65 Z116 65)⟩,⟨(R u87 Z1083 87),Z4888,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1968,Z5806,Z1968,Z1968⟩,⟨(R u113 Z2708 113),(R Z7256 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4088,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1235 87),Z5036,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2084,(R Z6594 u30 30),Z2084,Z2084⟩,⟨(R u60 Z2961 60),(R (R (R Z7366 u16 16) u30 30) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z475,(R Z4446 u90 90),Z475,Z475⟩,⟨(R (R (R Z1568 u78 78) u90 90) u126 126),Z5213,(R (R (R Z1568 u78 78) u90 90) u126 126),(R (R (R Z1568 u78 78) u90 90) u126 126)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z6917 u16 16) u80 80),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7497 u83 83),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R Z693 u16 16),Z4734,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1756,Z5494,Z1756,Z1756⟩,⟨(R Z2484 u80 80),Z7027,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3533,Z7674,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z178,Z3858,(R Z7851 u64 64),Z178⟩,⟨Z1125,(R Z4924 u90 90),Z1125,Z1125⟩,⟨Z1990,Z6094,Z1990,Z1990⟩,⟨(R u56 Z2750 56),(R (R Z7294 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z341,(R Z4148 u78 78),Z341,Z341⟩,⟨Z1317,(R (R Z5089 u78 78) u90 90),Z1317,Z1317⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6719,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R (R Z7389 u16 16) u80 80),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨(R u43 Z516 43),Z4530,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u91 (R u87 Z1603 87) 91),Z5262,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u45 Z2310 45),Z6935,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3353,Z7571,Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4759 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1819 107),(R Z5617 u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2517 113),(R Z7109 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3615,(R Z7698 u30 30),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37174 ok37174)
