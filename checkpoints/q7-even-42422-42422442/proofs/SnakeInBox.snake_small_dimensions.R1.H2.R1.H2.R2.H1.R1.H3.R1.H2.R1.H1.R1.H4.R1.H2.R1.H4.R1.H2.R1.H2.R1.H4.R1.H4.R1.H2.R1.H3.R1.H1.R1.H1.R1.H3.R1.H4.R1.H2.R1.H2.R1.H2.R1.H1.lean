import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s36012 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3375433) (lf 90119) (lf 90119)) (node (lf 130303739125901) (lf 139650862661696) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124504285802479684) (lf 9002650693891923230728) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 15906726059) (lf 12617777212) (lf 15906726059) (lf 15906726059))) (node (node (lf 109960827576454) (lf 3506553) (lf 109960827576454) (lf 109960827576454)) (node (lf 134702591025331) (lf 8855337969871575646252) (lf 134702591025331) (lf 134702591025331)) (node (lf 1744981) (lf 6051171644292049518604) (lf 1744981) (lf 1744981)) (node (lf 132507192074449) (lf 8707908128071660404772) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9731940489) (lf 17046986878) (lf 9731940489) (lf 9731940489)) (node (lf 855787295240175770) (lf 1004392886252634124) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810643) (lf 8781587004781436207116) (lf 1810643) (lf 1810643)) (node (lf 113643491687329514818043960) (lf 134152364916786) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 123156108132496) (lf 9150359758868735950864) (lf 123156108132496) (lf 123156108132496)) (node (lf 1663171) (lf 14161330214) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 6936741465019331723284) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 130857722298476) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3539279) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449436175) (lf 136353669906516) (lf 7449436175) (lf 7449436175)) (node (lf 8781650092566125297862) (lf 6936714436824497684488) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091627) (lf 15839002732) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1140957195) (lf 10939924496) (lf 1140957195) (lf 1140957195)) (node (lf 9002857885867424759956) (lf 9371900851529957670964) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 680007) (lf 882793497290637324) (lf 680007) (lf 680007)) (node (lf 68727597867109) (lf 103365233573926) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5704425491) (lf 1144008874291871788) (lf 5704425491) (lf 5704425491)) (node (lf 12685058221) (lf 122606285078542) (lf 12685058221) (lf 12685058221)) (node (lf 794717) (lf 7010501416418004992014) (lf 794717) (lf 794717)) (node (lf 8523833459) (lf 114361557975096) (lf 8523833459) (lf 8523833459))) (node (node (lf 88255274414894044026257412) (lf 94568603549726) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217785703672605851654) (lf 950367285863284792) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547845) (lf 8707745989688981749780) (lf 16443547845) (lf 16443547845)) (lf 3522833))) (node (node (node (lf 11074117765) (lf 3473761) (lf 11074117765) (lf 11074117765)) (node (lf 131954281644176) (lf 1080950779504033822) (lf 131954281644176) (lf 131954281644176)) (node (lf 6510223433) (lf 7231889363602151653384) (lf 6510223433) (lf 6510223433)) (node (lf 69826572574799) (lf 8560054952304818077732) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5301739535) (lf 12080021539) (lf 5301739535) (lf 5301739535)) (node (lf 532537) (lf 9298086864632337252424) (lf 532537) (lf 532537)) (node (lf 9076798002143725928598) (lf 8560036924712169029644) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104933028021) (lf 6936804527508742930474) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 153935386148872) (lf 1080987068958376032) (lf 153935386148872) (lf 153935386148872)) (node (lf 1040447) (lf 14966489108) (lf 1040447) (lf 1040447)) (node (lf 1826975) (lf 104463134605326) (lf 1826975) (lf 1826975)) (node (lf 14020088513050138345532) (lf 129754989428796) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 31338833174537) (lf 14227767336) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135164195684672269221896) (lf 12617244732) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9076870068535266164902) (lf 1071946882005975076) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178789))) (node (node (node (lf 11208417415) (lf 3162479) (lf 11208417415) (lf 11208417415)) (node (lf 29140480991253) (lf 9372026940224896368670) (lf 29140480991253) (lf 29140480991253)) (node (lf 132506252353737) (lf 8560145008904202862600) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144046262788374734) (lf 8560136017098110894116) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 9346855575561) (lf 15033172003) (lf 9346855575561) (lf 9346855575561)) (node (lf 136352328261812) (lf 1004393985495842824) (lf 136352328261812) (lf 136352328261812)) (node (lf 16711950553) (lf 9002839847275296391180) (lf 16711950553) (lf 16711950553)) (node (lf 8523800691) (lf 114360618450986) (lf 8523800691) (lf 8523800691))) (node (node (lf 10551960982613777399822) (lf 131951059927056) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691421881) (lf 1004403882979688484) (lf 106115691421881) (lf 106115691421881)) (node (lf 1990885) (lf 765699907515662356) (lf 1990885) (lf 1990885)) (node (lf 14093884496544902529118) (lf 9003056050843736145988) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 24741897609229) (lf 105565196386356) (lf 24741897609229) (lf 24741897609229)) (node (lf 7969930299079227113608) (lf 15839420524) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835899593) (lf 11409817642) (lf 136904835899593) (lf 136904835899593)) (lf 3506487)))) (node (node (node (node (lf 1204357) (lf 3490121) (lf 1204357) (lf 1204357)) (node (lf 12684992653) (lf 131954818023496) (lf 12684992653) (lf 12684992653)) (node (lf 12249124504285802430476) (lf 738678308946083848) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16846250155) (lf 1071964474192019524) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885787659) (lf 3375485) (lf 2885787659) (lf 2885787659)) (node (lf 134702322573477) (lf 9371873825534146887724) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632852) (lf 78074720927756) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175177937) (lf 129753378816036) (lf 16175177937) (lf 16175177937))) (node (node (lf 10805715081) (lf 810737553727979550) (lf 10805715081) (lf 10805715081)) (node (lf 1126003272882405530) (lf 950360685840629772) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1827019) (lf 8781713105571002810380) (lf 1827019) (lf 1827019)) (node (lf 136905775456441) (lf 8707709980683172020280) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 123158188531856) (lf 9297969740255699828752) (lf 123158188531856) (lf 123158188531856)) (node (lf 97926681115941660810297348) (lf 1044957720505810986) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 97866467393556) (lf 7315693637) (lf 7315693637)) (lf 3211529))) (node (node (node (lf 4630585349) (lf 3473749) (lf 4630585349) (lf 4630585349)) (node (lf 7449600015) (lf 136354475212896) (lf 7449600015) (lf 7449600015)) (node (lf 8781650092016033906830) (lf 8707601867903835865096) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057823917) (lf 6789149506826970382372) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95117487743115) (lf 810737552788455440) (lf 95117487743115) (lf 95117487743115)) (node (lf 4228325415) (lf 9371846814931498893376) (lf 4228325415) (lf 4228325415)) (node (lf 1827033) (lf 1071944681640542220) (lf 1827033) (lf 1827033)) (node (lf 68727329300533) (lf 104464745218086) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 117110136283283) (lf 1144013272338382900) (lf 117110136283283) (lf 117110136283283)) (node (lf 139101174472885) (lf 1004403881503293454) (lf 139101174472885) (lf 139101174472885)) (node (lf 1024093) (lf 6936723447322287325198) (lf 1024093) (lf 1024093)) (node (lf 16980599019) (lf 8707718990081450033212) (lf 16980599019) (lf 16980599019))) (node (node (lf 1026915284114751620) (lf 113260301500446) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503843527) (lf 1062972119954849848) (lf 15503843527) (lf 15503843527)) (node (lf 7449944167) (lf 8781713109969049321492) (lf 7449944167) (lf 7449944167)) (lf 3375385))) (node (node (node (lf 13221798021) (lf 3162467) (lf 13221798021) (lf 13221798021)) (node (lf 12148170899) (lf 8855211861385427648542) (lf 12148170899) (lf 12148170899)) (node (lf 6510223377) (lf 97865662087176) (lf 6510223377) (lf 6510223377)) (node (lf 8523735119) (lf 6936777502612443775012) (lf 8523735119) (lf 8523735119))) (node (node (lf 113809185431691) (lf 12886237248) (lf 113809185431691) (lf 113809185431691)) (node (lf 991289) (lf 8265096221399022469198) (lf 991289) (lf 991289)) (node (lf 8120901717) (lf 6936741460621285212172) (lf 8120901717) (lf 8120901717)) (node (lf 139104664461525) (lf 7010609518202224869418) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1269787) (lf 1144046259834699888) (lf 1269787) (lf 1269787)) (node (lf 17114341567) (lf 122606956314666) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457348696) (lf 8707800029585975410702) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139105067180221) (lf 107764890763326) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 57728185999397) (lf 16912449576) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035271) (lf 1062965523690389572) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642313) (lf 936839992696242214) (lf 66528037642313) (lf 66528037642313)) (lf 3326245))) (node (node (node (lf 1140924421) (lf 3441009) (lf 1140924421) (lf 1140924421)) (node (lf 33538930286613) (lf 900825483422728232) (lf 33538930286613) (lf 33538930286613)) (node (lf 1080987069898670280) (lf 8707745983091911983112) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946281) (lf 8560145024297365651492) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1225023080250851340) (lf 16107044899) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12819341491) (lf 1004417075240370184) (lf 12819341491) (lf 12819341491)) (node (lf 1007709) (lf 7674692288364302270476) (lf 1007709) (lf 1007709)) (node (lf 16712130803) (lf 129753781469226) (lf 16712130803) (lf 16712130803))) (node (node (lf 105014166282383) (lf 711647908646338576) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691389089) (lf 1062972118612672548) (lf 106115691389089) (lf 106115691389089)) (node (lf 1990887) (lf 882793497827508244) (lf 1990887) (lf 1990887)) (node (lf 115457101795695841518534718) (lf 8707908152260916215888) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 59926403964941) (lf 123157382692916) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443753096) (lf 16376389748) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1080992019110461640) (lf 1098976176351641650) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 116562057658446) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465414) (lf 936836692550746120) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930667) (lf 1071971071261786192) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476770955) (lf 3506557) (lf 11476770955) (lf 11476770955)) (node (lf 134702859493557) (lf 9372062976718496792620) (lf 134702859493557) (lf 134702859493557)) (node (lf 134704470204565) (lf 8707529812508821061644) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662515) (lf 93469628776486) (lf 16443662515) (lf 16443662515))) (node (node (lf 7674566190327676371080) (lf 1134996726899245086) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 68723839311925) (lf 950367282910494732) (lf 68723839311925) (lf 68723839311925)) (node (lf 2056403) (lf 8707529813608332689422) (lf 2056403) (lf 2056403)) (node (lf 1121531563521933528) (lf 8560145035292481929272) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1351843) (lf 8855337954478412857360) (lf 1351843) (lf 1351843)) (node (lf 125908377182341) (lf 950362887414054962) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778560549) (lf 8560117993903508357140) (lf 6778560549) (lf 6778560549)) (lf 3195149))) (node (node (node (lf 2483200005) (lf 3424599) (lf 2483200005) (lf 2483200005)) (node (lf 16174817453) (lf 138554572243056) (lf 16174817453) (lf 16174817453)) (node (lf 7583965263) (lf 6789149491433807593480) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007368016167084) (lf 8560036937906308562980) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 774698310208405636) (lf 327715) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1396180759429398566) (lf 8265096213702441074752) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 1728711) (lf 6272631652368769122316) (lf 1728711) (lf 1728711)) (node (lf 112434676557187076642734132) (lf 114360350015526) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 116560313360530) (lf 1144021520621748288) (lf 116560313360530) (lf 116560313360530)) (node (lf 1564735) (lf 1071979316391034894) (lf 1564735) (lf 1564735)) (node (lf 138553499295956) (lf 8781415869095107444750) (lf 138553499295956) (lf 138553499295956)) (node (lf 2089211) (lf 107764756545596) (lf 2089211) (lf 2089211))) (node (node (lf 843815) (lf 136350046027806) (lf 843815) (lf 843815)) (node (lf 40136939708425) (lf 14966784056) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 765702107344224292) (lf 16577798375) (lf 16577798375)) (lf 3490073))) (node (node (node (lf 4764803079) (lf 3309923) (lf 4764803079) (lf 4764803079)) (node (lf 1482805) (lf 7822284265248361283614) (lf 1482805) (lf 1482805)) (node (lf 62127843385361) (lf 8707691939896383438856) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203907735783) (lf 6936804524210208047140) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 113810124955783) (lf 13422362691) (lf 113810124955783) (lf 113810124955783)) (node (lf 8120639541) (lf 9298167936022699835476) (lf 8120639541) (lf 8120639541)) (node (lf 794713) (lf 8707628891700623392780) (lf 794713) (lf 794713)) (node (lf 9298276040563618513076) (lf 103365502009386) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10671579275) (lf 9664004112) (lf 10671579275) (lf 10671579275)) (node (lf 1581121) (lf 122608298491966) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764496) (lf 8707908115977032499214) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 139104127525053) (lf 129755123646526) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1400875) (lf 109962706092076) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 14161674320) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751488355205487820840) (lf 801734202898137130) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3326251))) (node (node (node (lf 4899282953) (lf 3539313) (lf 4899282953) (lf 4899282953)) (node (lf 64325255864341) (lf 1117002666804314152) (lf 64325255864341) (lf 64325255864341)) (node (lf 1080987069898621072) (lf 8707908112678497615880) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 13577312605488510992464) (lf 7674728330355460833316) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 88520417992845) (lf 16643981347) (lf 88520417992845) (lf 88520417992845)) (node (lf 12685041819) (lf 1071979315988381704) (lf 12685041819) (lf 12685041819)) (node (lf 680011) (lf 103363488743436) (lf 680011) (lf 680011)) (node (lf 17114783975) (lf 9002839868166017318962) (lf 17114783975) (lf 17114783975))) (node (node (lf 8191210140627843104910) (lf 9150296708473952649232) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953559201) (lf 1004396186532397094) (lf 12953559201) (lf 12953559201)) (node (lf 1925315) (lf 10738630676) (lf 1925315) (lf 1925315)) (node (lf 1148555359906676926) (lf 129756331606096) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 59927477723149) (lf 139650057355316) (lf 59927477723149) (lf 59927477723149)) (node (lf 15772278987) (lf 6124949611188743929864) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 1044936279357980728) (lf 1925227) (lf 1925227)) (lf 3473729)))) (node (node (node (node (lf 1335435) (lf 3408207) (lf 1335435) (lf 1335435)) (node (lf 2886000655) (lf 138552290541646) (lf 2886000655) (lf 2886000655)) (node (lf 100949364644899552838074382) (lf 10738532360) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727060930605) (lf 1099005863165591656) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624270987) (lf 3441023) (lf 13624270987) (lf 13624270987)) (node (lf 134702859460773) (lf 9298023803242437673012) (lf 134702859460773) (lf 134702859460773)) (node (lf 9002984002601856041108) (lf 765699906978791436) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007157) (lf 8560118003799113007142) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 109964249595944) (lf 12013707411) (lf 12013707411)) (node (lf 11658900736126696718380) (lf 1071979316256817164) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 2056347) (lf 1071944681774759950) (lf 2056347) (lf 2056347)) (node (lf 1121531562716496056) (lf 8707746009480191049784) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1351717) (lf 8855364976076177129488) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 14966734898) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 8560136008302017871892) (lf 15638241445) (lf 15638241445)) (lf 3375377))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 16107700396) (lf 139654889193596) (lf 16107700396) (lf 16107700396)) (node (lf 44535523123217) (lf 8707610875103090622472) (lf 44535523123217) (lf 44535523123217)) (node (lf 1135039063399366828) (lf 6789167521225479897124) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1171471) (lf 11543085091) (lf 1171471) (lf 1171471)) (node (lf 3825639465) (lf 9298276011418640646208) (lf 3825639465) (lf 3825639465)) (node (lf 2023647) (lf 7674584201973245181964) (lf 2023647) (lf 2023647)) (node (lf 139104664576213) (lf 9003074048749571244070) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10671546515) (lf 1144024269602144328) (lf 10671546515) (lf 10671546515)) (node (lf 4362592287) (lf 950362885400789012) (lf 4362592287) (lf 4362592287)) (node (lf 778271) (lf 101164599672846) (lf 778271) (lf 778271)) (node (lf 68727329366077) (lf 114361826410556) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 126455045701766) (lf 12080021544) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535120437257) (lf 1071979319478042684) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 882795697656070180) (lf 16040911047) (lf 16040911047)) (lf 3440927))) (node (node (node (lf 13355786375) (lf 3309929) (lf 13355786375) (lf 13355786375)) (node (lf 64325255864371) (lf 9371846796239801221150) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912858284177) (lf 8560136001704948105224) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203773452495) (lf 9002839860469435924516) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 927828394321764490) (lf 14227767331) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8120639529) (lf 639585919447449608) (lf 8120639529) (lf 8120639529)) (node (lf 15101272277) (lf 7010591487311040937996) (lf 15101272277) (lf 15101272277)) (node (lf 9298276040562678857908) (lf 107763548586026) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1302559) (lf 109960827043856) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702584) (lf 130856850292846) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1013431976446263456) (lf 129751902421006) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1139548160517701820) (lf 8707800059272789360708) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 15772000427) (lf 131952938975276) (lf 15772000427) (lf 15772000427)) (node (lf 128107668971721) (lf 15570985064) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789404873) (lf 936842191719497770) (lf 132506789404873) (lf 132506789404873)) (lf 3309875))) (node (node (node (lf 79174032212100) (lf 3375481) (lf 79174032212100) (lf 79174032212100)) (node (lf 64324987297813) (lf 1117015860944044072) (lf 64324987297813) (lf 64324987297813)) (node (lf 1745107) (lf 129751499767816) (lf 1745107) (lf 1745107)) (node (lf 1657386792527921232) (lf 8560226089090658467876) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 114908697059465) (lf 16912449571) (lf 114908697059465) (lf 114908697059465)) (node (lf 12819194011) (lf 1004380791624548364) (lf 12819194011) (lf 12819194011)) (node (lf 614427) (lf 8707745985290935238668) (lf 614427) (lf 614427)) (node (lf 66528306077753) (lf 9002857882564526833714) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 123705863954577) (lf 1008885487810969616) (lf 123705863954577) (lf 123705863954577)) (node (lf 581699) (lf 1004407181648838694) (lf 581699) (lf 581699)) (node (lf 1597603) (lf 7674584206371291693076) (lf 1597603) (lf 1597603)) (node (lf 3252619) (lf 129757942218856) (lf 3252619) (lf 3252619))) (node (node (lf 15906218155) (lf 123158187999296) (lf 15906218155) (lf 15906218155)) (node (lf 7315529797) (lf 8559919828922833928200) (lf 7315529797) (lf 7315529797)) (node (lf 109412288176133265261412394) (lf 882808891795603516) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3195205))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408201) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12684992677) (lf 113263120072776) (lf 12684992677) (lf 12684992677)) (node (lf 12249052440094292082700) (lf 78074452492296) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16846282987) (lf 12751994942) (lf 16846282987) (lf 16846282987))) (node (node (lf 109960827576452) (lf 3539321) (lf 109960827576452) (lf 109960827576452)) (node (lf 103915996995749) (lf 9150485875051465343020) (lf 103915996995749) (lf 103915996995749)) (node (lf 64327135043605) (lf 6936615359831718608908) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194345) (lf 8781695104366632828964) (lf 16175194345) (lf 16175194345))) (node (node (lf 10805715085) (lf 17047249022) (lf 10805715085) (lf 10805715085)) (node (lf 1126004373065187498) (lf 950350790235832332) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1810635) (lf 114358605185036) (lf 1810635) (lf 1810635)) (node (lf 13872496543862660726840) (lf 7010609525898806263864) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 123158188531870) (lf 9371720687753653223440) (lf 123158188531870) (lf 123158188531870)) (node (lf 1613893) (lf 14966636582) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 8707628896098669903892) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 134156257230956) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3375445) (lf 872488965) (lf 872488965)) (node (lf 4228177935) (lf 138552693194836) (lf 4228177935) (lf 4228177935)) (node (lf 8191291231262545068174) (lf 7010501413119470108680) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057873069) (lf 15973220462) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1140957189) (lf 9664225296) (lf 1140957189) (lf 1140957189)) (node (lf 9002857884217955877012) (lf 9298276004821570879540) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 974919) (lf 936836692819181580) (lf 974919) (lf 974919)) (node (lf 68727597867093) (lf 7231979452087373643814) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5704425477) (lf 954870335466537012) (lf 5704425477) (lf 5704425477)) (node (lf 16980091061) (lf 1004392886386851854) (lf 16980091061) (lf 16980091061)) (node (lf 8389402717) (lf 8560027918612425900046) (lf 8389402717) (lf 8389402717)) (node (lf 8523833451) (lf 127555697705016) (lf 8523833451) (lf 8523833451))) (node (node (lf 125906229502117) (lf 98966650126366) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893181639) (lf 1004417078461595704) (lf 13893181639) (lf 13893181639)) (node (lf 16443547813) (lf 107762072190996) (lf 16443547813) (lf 16443547813)) (lf 3358995))) (node (node (node (lf 13221601413) (lf 3490145) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 1116979577059868702) (lf 1466419) (lf 1466419)) (node (lf 7583965257) (lf 8560054936911655288840) (lf 7583965257) (lf 7583965257)) (node (lf 8523751535) (lf 8707628904894762926116) (lf 8523751535) (lf 8523751535))) (node (node (lf 5301854223) (lf 12080930868) (lf 5301854223) (lf 5301854223)) (node (lf 8120705081) (lf 8265096218100487585864) (lf 8120705081) (lf 8120705081)) (node (lf 1777753) (lf 8707610877302113878028) (lf 1777753) (lf 1777753)) (node (lf 136905641205973) (lf 8560118005998136262698) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 153937533632520) (lf 1117015865977405536) (lf 153937533632520) (lf 153937533632520)) (node (lf 8523341855) (lf 116009483894820) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 7674728318260832927758) (lf 1843297) (lf 1843297)) (node (lf 114852565098911132447113276) (lf 130854501072956) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 57728185999399) (lf 15033172008) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135754527527676485877768) (lf 14966816828) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 1098968479770247204) (lf 1908841) (lf 1908841)) (lf 3195173))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (node (lf 64324987412517) (lf 9372062969021915398174) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085524113) (lf 8707718961494147710984) (lf 123709085524113) (lf 123709085524113)) (node (lf 1144046262788341966) (lf 8707709969688055742500) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 44531361898509) (lf 15033720928) (lf 44531361898509) (lf 44531361898509)) (node (lf 16644513972) (lf 1004396184519131144) (lf 16644513972) (lf 16644513972)) (node (lf 16711885001) (lf 101164465455116) (lf 16711885001) (lf 16711885001)) (node (lf 974963) (lf 8707908131370195288106) (lf 974963) (lf 974963))) (node (node (lf 88521357615247) (lf 136349106503696) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953575613) (lf 1004406082002976804) (lf 12953575613) (lf 12953575613)) (node (lf 1876163) (lf 801728704534691860) (lf 1876163) (lf 1876163)) (node (lf 14093884496544902398014) (lf 8781713136357328388164) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 59926403964965) (lf 109963242962996) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560226109437932765320) (lf 15839518828) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803273) (lf 828760198708920370) (lf 136905372803273) (lf 136905372803273)) (lf 3522871)))) (node (node (node (node (lf 1335429) (lf 3539273) (lf 1335429) (lf 1335429)) (node (lf 15906349229) (lf 136352864600136) (lf 15906349229) (lf 15906349229)) (node (lf 1695823) (lf 747685508200841224) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 13154648132) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885804043) (lf 3391869) (lf 2885804043) (lf 2885804043)) (node (lf 134702322573461) (lf 8265096202707324796972) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307415701) (lf 720657313635139596) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175145169) (lf 130852890460196) (lf 16175145169) (lf 16175145169))) (node (node (lf 114909770817673) (lf 900827138461597726) (lf 114909770817673) (lf 114909770817673)) (node (lf 1126004372394033306) (lf 1004403881369075724) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 2056415) (lf 129751768203276) (lf 2056415) (lf 2056415)) (node (lf 136905641238713) (lf 9002857885863061717048) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 303139) (lf 7379562399781945344016) (lf 303139) (lf 303139)) (node (lf 125908377215173) (lf 1071979318270083114) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693605) (lf 6936804515414115024916) (lf 7315693605) (lf 7315693605)) (lf 3227913))) (node (node (node (lf 1409392645) (lf 3490133) (lf 1409392645) (lf 1409392645)) (node (lf 1360147564766511118) (lf 138553498501216) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 1712209) (lf 8781388844198808289288) (lf 1712209) (lf 1712209)) (node (lf 139104396091565) (lf 6936723459416915230756) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 95117487743109) (lf 900827137522073616) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228276263) (lf 7822347334334842257472) (lf 4228276263) (lf 4228276263)) (node (lf 1777863) (lf 1098966279404814348) (lf 1777863) (lf 1777863)) (node (lf 68727329169461) (lf 8560172046994641551398) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117110136283269) (lf 954870336271843392) (lf 117110136283269) (lf 117110136283269)) (node (lf 139101174472877) (lf 1004407180038225934) (lf 139101174472877) (lf 139101174472877)) (node (lf 15101305045) (lf 91268994875406) (lf 15101305045) (lf 15101305045)) (node (lf 2072827) (lf 104466221613116) (lf 2072827) (lf 2072827))) (node (node (lf 1026919682161262724) (lf 116558836432926) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13893165191) (lf 1071979319209607224) (lf 13893165191) (lf 13893165191)) (node (lf 7047274535) (lf 129752305074196) (lf 7047274535) (lf 7047274535)) (lf 3408153))) (node (node (node (lf 1105927) (lf 3195235) (lf 1105927) (lf 1105927)) (node (lf 16308936883) (lf 9371720695450234617886) (lf 16308936883) (lf 16308936883)) (node (lf 7583965201) (lf 6936804508817045258248) (lf 7583965201) (lf 7583965201)) (node (lf 110621361578709332567834702) (lf 7674647265562168016932) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 87420906365063) (lf 13087801408) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362543157) (lf 9298113889528636407886) (lf 4362543157) (lf 4362543157)) (node (lf 729173) (lf 7010528436916257636364) (lf 729173) (lf 729173)) (node (lf 139104664461493) (lf 7674692304856976687146) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 2080595987) (lf 1135043458626453624) (lf 2080595987) (lf 2080595987)) (node (lf 140200686117023) (lf 122607493185586) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401457315920) (lf 8781587005880947834894) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 139104664527069) (lf 8781587032269226901566) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 57727112224777) (lf 17046683688) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614601) (lf 1098994320709419076) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642281) (lf 1044926383753330726) (lf 66528037642281) (lf 66528037642281)) (lf 3424553))) (node (node (node (lf 2751602697) (lf 3457393) (lf 2751602697) (lf 2751602697)) (node (lf 64325524332597) (lf 1116998268757737512) (lf 64325524332597) (lf 64325524332597)) (node (lf 1008921229322158224) (lf 107761266884616) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 62129856946257) (lf 8707718976887310499876) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1225023080250851336) (lf 16107462768) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12819341483) (lf 1044957718224109576) (lf 12819341483) (lf 12819341483)) (node (lf 761883) (lf 8560136003903971360780) (lf 761883) (lf 761883)) (node (lf 17114800375) (lf 130853293113386) (lf 17114800375) (lf 17114800375))) (node (node (lf 87421577519247) (lf 6641539514444890226704) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575585) (lf 1071979317867429924) (lf 12953575585) (lf 12953575585)) (node (lf 1892547) (lf 1044923084413141012) (lf 1892547) (lf 1892547)) (node (lf 140204310388927) (lf 8781695128555888640080) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 33538124849165) (lf 131953475846196) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663051) (lf 5239505895649074839560) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425608) (lf 11946688562) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3375425)))) (node (node (node (node (lf 1335431) (lf 3490125) (lf 1335431) (lf 1335431)) (node (lf 130304812884109) (lf 123159127523406) (lf 130304812884109) (lf 130304812884109)) (node (lf 100948774286038799349235726) (lf 1044923083607834632) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930661) (lf 13959954512) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13624254603) (lf 3359103) (lf 13624254603) (lf 13624254603)) (node (lf 101716973625493) (lf 7822284277342989189172) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406084) (lf 81373255860236) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846348531) (lf 8707664934791293583398) (lf 16846348531) (lf 16846348531))) (node (node (lf 3422724115) (lf 1135014319085289502) (lf 3422724115) (lf 3422724115)) (node (lf 68723839311917) (lf 1044957718492545036) (lf 68723839311917) (lf 68723839311917)) (node (lf 1728667) (lf 738678309348737038) (lf 1728667) (lf 1728667)) (node (lf 1121531563521933496) (lf 8707718987882426777656) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1368227) (lf 9150485859658302554128) (lf 1368227) (lf 1368227)) (node (lf 1026937276696404162) (lf 950367285460631602) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906709733) (lf 9002839851673342902292) (lf 15906709733) (lf 15906709733)) (lf 3244301))) (node (node (node (lf 4630683653) (lf 3473751) (lf 4630683653) (lf 4630683653)) (node (lf 16174653585) (lf 139654083887216) (lf 16174653585) (lf 16174653585)) (node (lf 5436465169) (lf 6936723444023752441864) (lf 5436465169) (lf 5436465169)) (node (lf 1080994218402152620) (lf 8707610890496253411364) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 94567664820362) (lf 1335336) (lf 94567664820362) (lf 94567664820362)) (node (lf 1396180759832100902) (lf 9150539929242110165056) (lf 1396180759832100902) (lf 1396180759832100902)) (node (lf 2023635) (lf 6789140486433576091660) (lf 2023635) (lf 2023635)) (node (lf 139104933028083) (lf 8707908129171172032550) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 954862087049461892) (lf 927851487487967304) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 532543) (lf 14966439950) (lf 532543) (lf 532543)) (node (lf 794719) (lf 93468018163726) (lf 794719) (lf 794719)) (node (lf 2056435) (lf 8560226102284798001212) (lf 2056435) (lf 2056435))) (node (node (lf 11208507526) (lf 138549069316126) (lf 11208507526) (lf 11208507526)) (node (lf 44535120453641) (lf 950367286131720252) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 801730904363253796) (lf 15638257863) (lf 15638257863)) (lf 3522841))) (node (node (node (lf 9597689991) (lf 3342691) (lf 9597689991) (lf 9597689991)) (node (lf 33538930286643) (lf 9298023791147809767454) (lf 33538930286643) (lf 33538930286643)) (node (lf 62128917192721) (lf 101164197019656) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192058063) (lf 7010591500505180471332) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 711647915559436422) (lf 13423370312) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4362543145) (lf 9150666047623862812768) (lf 4362543145) (lf 4362543145)) (node (lf 8120901705) (lf 93467883945996) (lf 8120901705) (lf 8120901705)) (node (lf 9298276040563618382004) (lf 7674728333653995716650) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1302683) (lf 94567664025616) (lf 1302683) (lf 1302683)) (node (lf 35738356260921) (lf 116011631378500) (lf 35738356260921) (lf 35738356260921)) (node (lf 8302034753247350751392) (lf 127552879132686) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1139548161054703836) (lf 130854635290686) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3020251147) (lf 113261241024556) (lf 3020251147) (lf 3020251147)) (node (lf 128107668906181) (lf 1062977070374420584) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807456308923179341512744) (lf 828755800662409258) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3359023))) (node (node (node (lf 79791760605864921497911300) (lf 3277173) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 33538661720085) (lf 1135017065582231592) (lf 33538661720085) (lf 33538661720085)) (node (lf 696403) (lf 8781695088973470040072) (lf 696403) (lf 696403)) (node (lf 1657386792662171752) (lf 8560172045895129923620) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9731956877) (lf 16644333688) (lf 9731956877) (lf 9731956877)) (node (lf 12684976283) (lf 9127485448) (lf 12684976283) (lf 12684976283)) (node (lf 1007699) (lf 8707718963693170966540) (lf 1007699) (lf 1007699)) (node (lf 1144050661371822310) (lf 101167015591986) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 8191210140627843072142) (lf 9371657637358869921808) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953526433) (lf 1004403883113906214) (lf 12953526433) (lf 12953526433)) (node (lf 1925283) (lf 6272631656766815633428) (lf 1925283) (lf 1925283)) (node (lf 1148553160883421374) (lf 130855843250256) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 11611234469) (lf 109964048269376) (lf 11611234469) (lf 11611234469)) (node (lf 13893197963) (lf 6789032397843495747592) (lf 13893197963) (lf 13893197963)) (node (lf 7449976939) (lf 1062950677867495480) (lf 7449976939) (lf 7449976939)) (lf 3506497)))) (node (node (node (node (lf 1597579) (lf 3440975) (lf 1597579) (lf 1597579)) (node (lf 7449436199) (lf 139651802185806) (lf 7449436199) (lf 7449436199)) (node (lf 131405666967695) (lf 6125057697579801018376) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194605) (lf 15570567272) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476885643) (lf 3473791) (lf 11476885643) (lf 11476885643)) (node (lf 134702322458773) (lf 9371810779537410097204) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 828750301762093068) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727597867123) (lf 8707691956389057855526) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013723795) (lf 123158389325864) (lf 12013723795) (lf 12013723795)) (node (lf 12953559221) (lf 1098994316951322636) (lf 12953559221) (lf 12953559221)) (node (lf 9224371956932425629850) (lf 10738581518) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1121530463204868280) (lf 107764488110136) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 29140078370853) (lf 9150512881256066826256) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276495052932) (lf 950362887816708152) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443613413) (lf 9002857866071852417044) (lf 16443613413) (lf 16443613413)) (lf 3440913))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (node (lf 16107536528) (lf 900806791724859422) (lf 16107536528) (lf 16107536528)) (node (lf 62128917192783) (lf 8781397851398063046664) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 6936741473815424745508) (lf 1957999) (lf 1957999))) (node (node (lf 17043571204103) (lf 11544059948) (lf 17043571204103) (lf 17043571204103)) (node (lf 466997) (lf 9372081002112122585152) (lf 466997) (lf 466997)) (node (lf 2023623) (lf 8560027917512914272268) (lf 2023623) (lf 2023623)) (node (lf 139104664576181) (lf 129753513033766) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10671546503) (lf 1117009268907638868) (lf 10671546503) (lf 10671546503)) (node (lf 8523358271) (lf 1062965520469164052) (lf 8523358271) (lf 8523358271)) (node (lf 1843423) (lf 8707709957593427836942) (lf 1843423) (lf 1843423)) (node (lf 14020088513050675347548) (lf 8707908141265799938108) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 31338833174565) (lf 12885426216) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 1098994320172548156) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 936838893184614436) (lf 16040911015) (lf 16040911015)) (lf 3473695))) (node (node (node (lf 10134610055) (lf 3342697) (lf 10134610055) (lf 10134610055)) (node (lf 33538661834789) (lf 9150512888952648220702) (lf 33538661834789) (lf 33538661834789)) (node (lf 132506252353743) (lf 8707709954294892953608) (lf 132506252353743) (lf 132506252353743)) (node (lf 9372026984762366017742) (lf 101166076067876) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 927828394321764486) (lf 14228414548) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 136902151184565) (lf 1004380791356112904) (lf 136902151184565) (lf 136902151184565)) (node (lf 14564368585) (lf 7231952416195958210572) (lf 14564368585) (lf 14564368585)) (node (lf 2023543) (lf 8560226092389193351210) (lf 2023543) (lf 2023543))) (node (node (lf 1288081172555055118) (lf 113259361976336) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 175926223028284) (lf 1728672) (lf 175926223028284) (lf 175926223028284)) (node (lf 106994141370981130044981282) (lf 130851414065166) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9335178535360133824700) (lf 8781587035567761784900) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1053936882281627786) (lf 136350985551916) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 119311039013001) (lf 15571083368) (lf 119311039013001) (lf 119311039013001)) (node (lf 136904835915977) (lf 1044928582776586282) (lf 136904835915977) (lf 136904835915977)) (lf 3326259))) (node (node (node (lf 900799099506311300) (lf 3408249) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103916265447603) (lf 1144037459110920232) (lf 103916265447603) (lf 103916265447603)) (node (lf 1728707) (lf 130851011411976) (lf 1728707) (lf 1728707)) (node (lf 132507192107241) (lf 8707800041680603316260) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10805715087) (lf 16912769148) (lf 10805715087) (lf 10805715087)) (node (lf 16845889707) (lf 950340894631034892) (lf 16845889707) (lf 16845889707)) (node (lf 1007643) (lf 107761535320076) (lf 1007643) (lf 1007643)) (node (lf 13872496543863466164312) (lf 103366038880306) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 123708011454623) (lf 1080943082922639376) (lf 123708011454623) (lf 123708011454623)) (node (lf 614467) (lf 1044957720237375526) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 8560027921910960783380) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260675) (lf 130857453863016) (lf 3260675) (lf 3260675))) (node (node (lf 103915460059301) (lf 131954281152576) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436383245) (lf 8707493781512778776584) (lf 5436383245) (lf 5436383245)) (node (lf 16040960235) (lf 1044938478381236284) (lf 16040960235) (lf 16040960235)) (lf 3227973))))) (node (node (node (node (node (lf 1106053) (lf 3424585) (lf 1106053) (lf 1106053)) (node (lf 11611185293) (lf 116561655005256) (lf 11611185293) (lf 11611185293)) (node (lf 12249124497688330010636) (lf 8559955857719852957704) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 16040943819) (lf 936856485370658884) (lf 16040943819) (lf 16040943819))) (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (node (lf 134702859460787) (lf 8855364991469339918380) (lf 134702859460787) (lf 134702859460787)) (node (lf 102762974726248130400632900) (lf 8559928838321111941132) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194321) (lf 127554355527716) (lf 16175194321) (lf 16175194321))) (node (node (lf 114909770817677) (lf 89620801191966) (lf 114909770817677) (lf 114909770817677)) (node (lf 1126004373065187482) (lf 1004393985764278284) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 2056413) (lf 8707908114877520871436) (lf 2056413) (lf 2056413)) (node (lf 13872496542763149099064) (lf 7674692312553558081592) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1008911880453079184) (lf 7084360451406527102992) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5704851525) (lf 1004403883382341674) (lf 5704851525) (lf 5704851525)) (node (lf 7047258149) (lf 93468420816916) (lf 7047258149) (lf 7047258149)) (node (lf 3514795) (lf 134156391448686) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 1409359877) (lf 1409359877)) (node (lf 7449600039) (lf 139652204838996) (lf 7449600039) (lf 7449600039)) (node (lf 8781650092566125297806) (lf 7231862342004387381256) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127639725) (lf 16375873652) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3020038157) (lf 13087408144) (lf 3020038157) (lf 3020038157)) (node (lf 9002857885867424645268) (lf 7822320312737077985344) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104422856315781190) (lf 1044923083876270092) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 68727597867061) (lf 8560145025396877279270) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5704687637) (lf 1116999922052169780) (lf 5704687637) (lf 5704687637)) (node (lf 16980091053) (lf 1004393985898496014) (lf 16980091053) (lf 16980091053)) (node (lf 761941) (lf 8707601871202370748430) (lf 761941) (lf 761941)) (node (lf 17114833147) (lf 129754720993336) (lf 17114833147) (lf 17114833147))) (node (node (lf 810742502000967812) (lf 105563719991326) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15503794375) (lf 1044957721445335096) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 8707800032884510294036) (lf 15369543845) (lf 15369543845)) (lf 3178773))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (node (lf 7717937171) (lf 1144001175226744862) (lf 7717937171) (lf 7717937171)) (node (lf 5436416017) (lf 8707628889501600137224) (lf 5436416017) (lf 5436416017)) (node (lf 7584211023) (lf 93469494558756) (lf 7584211023) (lf 7584211023))) (node (node (lf 81605370651179753903570950) (lf 12080144436) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 466985) (lf 8855446071655795523656) (lf 466985) (lf 466985)) (node (lf 6510288981) (lf 91268860657676) (lf 6510288981) (lf 6510288981)) (node (lf 136905641205941) (lf 8707691958588081111082) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 153937533927444) (lf 1144037463741677664) (lf 153937533927444) (lf 153937533927444)) (node (lf 8523341855) (lf 122606553661476) (lf 8523341855) (lf 8523341855)) (node (lf 12986944728738600517712) (lf 8707745986390446866446) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088509751603462204) (lf 134153036005436) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 57727112241161) (lf 16107044904) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485861384) (lf 1071979319612260414) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642343) (lf 11007164452) (lf 66528037642343) (lf 66528037642343)) (lf 3227941))) (node (node (node (lf 7305658333200028598407) (lf 3375473) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64324987412501) (lf 1116987273641295912) (lf 64324987412501) (lf 64324987412501)) (node (lf 132505178546321) (lf 104462731952136) (lf 132505178546321) (lf 132505178546321)) (node (lf 1144045712696983758) (lf 9002857874867945439268) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 44531361898505) (lf 15033172035) (lf 44531361898505) (lf 44531361898505)) (node (lf 16644571321) (lf 1004403881100640264) (lf 16644571321) (lf 16644571321)) (node (lf 1117015867454554312) (lf 7010609501709550452748) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 8523800679) (lf 127554758180906) (lf 8523800679) (lf 8523800679))) (node (node (lf 88521357582479) (lf 138548129792016) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115691421857) (lf 1004407181514620964) (lf 106115691421857) (lf 106115691421857)) (node (lf 1876131) (lf 828750302298963988) (lf 1876131) (lf 1876131)) (node (lf 14093884496544365527102) (lf 129755526299716) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 33538124898317) (lf 113261777895476) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560262138234951729288) (lf 15973736558) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150666052579048063176) (lf 846774597218435122) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3244349)))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 1597573) (lf 1597573)) (node (lf 15906218125) (lf 138551887888456) (lf 15906218125) (lf 15906218125)) (node (lf 44535523106831) (lf 765699906710355976) (lf 44535523106831) (lf 44535523106831)) (node (lf 9224444023324234301610) (lf 1044949473497514064) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 3416479) (lf 9597722763) (lf 9597722763)) (node (lf 103916265447589) (lf 9150666019036560490540) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510330671253) (lf 6789068428839538032652) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367919587536) (lf 134151425392676) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14026940553) (lf 954870333990141982) (lf 14026940553) (lf 14026940553)) (node (lf 1548349) (lf 950362884863918092) (lf 1548349) (lf 1548349)) (node (lf 1826971) (lf 130851279847436) (lf 1826971) (lf 1826971)) (node (lf 136905641107641) (lf 103366441533496) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 352291) (lf 9298023783451228373008) (lf 352291) (lf 352291)) (node (lf 117111478853765) (lf 14161362986) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 7231952420594004721684) (lf 7852564549) (lf 7852564549)) (lf 3293449))) (node (node (node (lf 2483134469) (lf 3539285) (lf 2483134469) (lf 2483134469)) (node (lf 1360147564766478350) (lf 139653010145376) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 5436465225) (lf 90169080578056) (lf 5436465225) (lf 5436465225)) (node (lf 139104127590573) (lf 7010510435711887654948) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 774698310208405636) (lf 10940039198) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1396149973103820838) (lf 9298086860234290741312) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 2023641) (lf 10738565132) (lf 2023641) (lf 2023641)) (node (lf 112434528969722038816768052) (lf 8707745999584586399782) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 98966046916740) (lf 1080971125838446656) (lf 98966046916740) (lf 98966046916740)) (node (lf 139100905971885) (lf 1004417075643023374) (lf 139100905971885) (lf 139100905971885)) (node (lf 16980386013) (lf 7674611224670521081870) (lf 16980386013) (lf 16980386013)) (node (lf 17114816755) (lf 7674728343549600366652) (lf 17114816755) (lf 17114816755))) (node (node (lf 8412526040113556504708) (lf 123155906297886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 1098994319904112696) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6912794663) (lf 134150351650836) (lf 6912794663) (lf 6912794663)) (lf 3424537))) (node (node (node (lf 1006706695) (lf 3228003) (lf 1006706695) (lf 1006706695)) (node (lf 16308920467) (lf 7600869293167915466782) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192777) (lf 7010591485112017682440) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735787) (lf 9002812838871671652388) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 113809185431687) (lf 13422362659) (lf 113809185431687) (lf 113809185431687)) (node (lf 66524816023605) (lf 8855446074954330406990) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510288969) (lf 7674611223571009454092) (lf 6510288969) (lf 6510288969)) (node (lf 139104664330421) (lf 8560136020396645777450) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 2080595979) (lf 1144052856904466556) (lf 2080595979) (lf 2080595979)) (node (lf 17114325151) (lf 122607895838776) (lf 17114325151) (lf 17114325151)) (node (lf 123709890896033) (lf 9002947934765865107470) (lf 123709890896033) (lf 123709890896033)) (node (lf 139104664527037) (lf 114361960628286) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 57728185999369) (lf 98967589650476) (lf 57728185999369) (lf 57728185999369)) (node (lf 119311039013061) (lf 14161576004) (lf 119311039013061) (lf 119311039013061)) (node (lf 62129453998121) (lf 1071947981517602854) (lf 62129453998121) (lf 62129453998121)) (lf 3162411))) (node (node (node (lf 4899086345) (lf 3482023) (lf 4899086345) (lf 4899086345)) (node (lf 31339638464533) (lf 1135012667535654952) (lf 31339638464533) (lf 31339638464533)) (node (lf 1080978823360086160) (lf 8560226073697495678984) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 62129856913489) (lf 8781505953182282924068) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1225023080250834952) (lf 16107044931) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12819341467) (lf 1062965519663857672) (lf 12819341467) (lf 12819341467)) (node (lf 778315) (lf 8707709956493916209164) (lf 778315) (lf 778315)) (node (lf 16712130791) (lf 134151828045866) (lf 16712130791) (lf 16712130791))) (node (node (lf 8191075032088930599054) (lf 8264852992934283558928) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953559225) (lf 14161313828) (lf 12953559225) (lf 12953559225)) (node (lf 1892515) (lf 1062937482922655764) (lf 1892515) (lf 1892515)) (node (lf 1148555360443678942) (lf 127557308317776) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 59927477723173) (lf 136351522422836) (lf 59927477723173) (lf 59927477723173)) (node (lf 647243) (lf 720652915320127496) (lf 647243) (lf 647243)) (node (lf 1117024664621465800) (lf 846777895753318456) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3408193)))) (node (node (node (node (lf 1597575) (lf 3539277) (lf 1597575) (lf 1597575)) (node (lf 8707709974640019669132) (lf 131955220676686) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465358) (lf 1062937482117349384) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194661) (lf 1062977066146562152) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403045515) (lf 3383707) (lf 10403045515) (lf 10403045515)) (node (lf 134702591025317) (lf 8265006135112823734324) (lf 134702591025317) (lf 134702591025317)) (node (lf 8117540287063797563540) (lf 738678309214519308) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846315699) (lf 6936804525309719674918) (lf 16846315699) (lf 16846315699))) (node (node (lf 10109185075051814354963) (lf 1144021518340046878) (lf 10109185075051814354963) (lf 10109185075051814354963)) (node (lf 68723570810925) (lf 1062965519932293132) (lf 68723570810925) (lf 68723570810925)) (node (lf 2056395) (lf 936836692953399310) (lf 2056395) (lf 2056395)) (node (lf 1121531563521802424) (lf 104465953177656) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1400995) (lf 9371846788543219826704) (lf 1400995) (lf 1400995)) (node (lf 954873085387358340) (lf 1062965522482430002) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443580645) (lf 101165002326036) (lf 16443580645) (lf 16443580645)) (lf 3293453))) (node (node (node (lf 4630814725) (lf 3490135) (lf 4630814725) (lf 4630814725)) (node (lf 16174817425) (lf 138555109113976) (lf 16174817425) (lf 16174817425)) (node (lf 53331750412361) (lf 7010510420318724866056) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135039063399415980) (lf 8781397866791225835556) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 94567463469188) (lf 548904) (lf 94567463469188) (lf 94567463469188)) (node (lf 1515577) (lf 9298113881832055013440) (lf 1515577) (lf 1515577)) (node (lf 1728663) (lf 6936714439023520940044) (lf 1728663) (lf 1728663)) (node (lf 136905641320661) (lf 8781695105466144456742) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 954862087049461892) (lf 954873085252239432) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592287) (lf 950350790772703252) (lf 4362592287) (lf 4362592287)) (node (lf 778319) (lf 7010591488410552565774) (lf 778319) (lf 778319)) (node (lf 2056427) (lf 8707800054874742849596) (lf 2056427) (lf 2056427))) (node (node (lf 15436406946) (lf 139648580960286) (lf 15436406946) (lf 15436406946)) (node (lf 57729259986953) (lf 1062965523153518652) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 828752502127525924) (lf 15638257831) (lf 15638257831)) (lf 3359007))) (node (node (node (lf 10134560903) (lf 3178857) (lf 10134560903) (lf 10134560903)) (node (lf 31339638579237) (lf 9371810767442782191646) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085573321) (lf 7231970428395444469768) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735759) (lf 8560118002699601379364) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7600770206283894702214) (lf 13825761358) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 66524816023593) (lf 9372063005305799114848) (lf 66524816023593) (lf 66524816023593)) (node (lf 729161) (lf 97865930522636) (lf 729161) (lf 729161)) (node (lf 9150688575524852891828) (lf 8560172049193664806954) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1269907) (lf 98965710602256) (lf 1269907) (lf 1269907)) (node (lf 1441187619047702584) (lf 127558315409512) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1013431976714764448) (lf 8781713106670514438158) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1139548161054703804) (lf 134153170223166) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10994736873683535806474) (lf 116559775957036) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 119310502109321) (lf 1071984269629177960) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807751456828358694338600) (lf 846770199171924010) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3457327))) (node (node (node (lf 110510650499207) (lf 3309941) (lf 110510650499207) (lf 110510650499207)) (node (lf 64325524299813) (lf 1144024264971190312) (lf 64325524299813) (lf 64325524299813)) (node (lf 942163) (lf 127552476479496) (lf 942163) (lf 942163)) (node (lf 1657386792662171728) (lf 8707745998485074772004) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 88520417992841) (lf 16643981379) (lf 88520417992841) (lf 88520417992841)) (node (lf 16845873323) (lf 14161084424) (lf 16845873323) (lf 16845873323)) (node (lf 679963) (lf 104463000387596) (lf 679963) (lf 679963)) (node (lf 2039929) (lf 7674692309255023198258) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140077751713934) (lf 864770297587630096) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 869299194305118368) (lf 950362886608748582) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990851) (lf 6789140490831622602772) (lf 1990851) (lf 1990851)) (node (lf 9408965512754617893054) (lf 134154378182736) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12684992683) (lf 113262583201856) (lf 12684992683) (lf 12684992683)) (node (lf 1053955576127045770) (lf 6936606350433440595976) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742763) (lf 1098979474886524984) (lf 7315742763) (lf 7315742763)) (lf 3522881)))) (node (node (node (node (lf 1335443) (lf 3457359) (lf 1335443) (lf 1335443)) (node (lf 4228210703) (lf 123159530176596) (lf 4228210703) (lf 4228210703)) (node (lf 131405532717199) (lf 6272631650169745866760) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389500973) (lf 1071986464424575084) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624500363) (lf 3506559) (lf 13624500363) (lf 13624500363)) (node (lf 6936804533563976614036) (lf 9298059832039456702516) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 729159) (lf 846764700271607820) (lf 729159) (lf 729159)) (node (lf 68727329415221) (lf 101166210285606) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7748434236364146507923) (lf 139648916504616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559213) (lf 14161117196) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 6125057700878335901710) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 8707800052675719594040) (lf 2056315) (lf 2056315))) (node (node (lf 88255274378863047984037892) (lf 8855446040869469945872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 1004406083345154104) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 103364025614356) (lf 15906676933) (lf 15906676933)) (lf 3457297))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (node (lf 131954281644176) (lf 927828389891735582) (lf 131954281644176) (lf 131954281644176)) (node (lf 53331750412305) (lf 91268592222216) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826572574827) (lf 7010528450110397169700) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2080514063) (lf 11543273516) (lf 2080514063) (lf 2080514063)) (node (lf 8120639541) (lf 8265069196502723313736) (lf 8120639541) (lf 8120639541)) (node (lf 1630359) (lf 8707601870102859120652) (lf 1630359) (lf 1630359)) (node (lf 139104933028069) (lf 130853024677926) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 86871553228934) (lf 1135023667417153620) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823350956063) (lf 1098994317488193556) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827023) (lf 103363622961166) (lf 1827023) (lf 1827023)) (node (lf 14020088513050675347516) (lf 127555966140476) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 22542605918217) (lf 13422362664) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 12617146428) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 1044925284241702948) (lf 16577781927) (lf 16577781927)) (lf 3490079))) (node (node (node (lf 11208351879) (lf 3359083) (lf 11208351879) (lf 11208351879)) (node (lf 33538661834773) (lf 9371873817837565493278) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709085573265) (lf 103363220307976) (lf 123709085573265) (lf 123709085573265)) (node (lf 1144046262788374758) (lf 7010609514903689986084) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 927828394254614662) (lf 14227767363) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12886417588) (lf 122606285029384) (lf 12886417588) (lf 12886417588)) (node (lf 16711885013) (lf 7674674273965792755724) (lf 16711885013) (lf 16711885013)) (node (lf 8523817079) (lf 8707800044979138199594) (lf 8523817079) (lf 8523817079))) (node (node (lf 1288081174635470874) (lf 116557896908816) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 175926223028280) (lf 1826976) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892581) (lf 134149948997646) (lf 1892581) (lf 1892581)) (node (lf 1139544861982818492) (lf 114362363281476) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1417261) (lf 138550008840236) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 1071986468652433516) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803301) (lf 1062942981286101034) (lf 136905372803301) (lf 136905372803301)) (lf 3359031))) (node (node (node (lf 900799099506311300) (lf 3424633) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101716973740197) (lf 1144046255204073512) (lf 101716973740197) (lf 101716973740197)) (node (lf 1990867) (lf 134149546344456) (lf 1990867) (lf 1990867)) (node (lf 132507192107217) (lf 8781587017975575740452) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114909770817679) (lf 16912449603) (lf 114909770817679) (lf 114909770817679)) (node (lf 12013887643) (lf 116009215295500) (lf 12013887643) (lf 12013887643)) (node (lf 104576584825608356753915930) (lf 8560226075896518934540) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13872496543863466164280) (lf 8707746006181656166450) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 123708011454609) (lf 1116971880478474256) (lf 123708011454609) (lf 123708011454609)) (node (lf 1614019) (lf 1062965521677123622) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 9002749779680795328532) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 134155988795496) (lf 3285391) (lf 3285391))) (node (node (lf 95119232770189) (lf 136352327729216) (lf 95119232770189) (lf 95119232770189)) (node (lf 7315529741) (lf 76974940848136) (lf 7315529741) (lf 7315529741)) (node (lf 16846266603) (lf 1062952876890751036) (lf 16846266603) (lf 16846266603)) (lf 3260741))))) (node (node (node (node (node (lf 1138821) (lf 3457353) (lf 1138821) (lf 1138821)) (node (lf 15906218149) (lf 123158724870216) (lf 15906218149) (lf 15906218149)) (node (lf 12249124504285802479628) (lf 81372987424776) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16040943787) (lf 1062957274937262148) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 3219847) (lf 1006739467) (lf 1006739467)) (node (lf 99517816152213) (lf 9150512896649229615148) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762089264516544363790356) (lf 8707502790911056789516) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175177961) (lf 8781713118765142343716) (lf 16175177961) (lf 16175177961))) (node (node (lf 14026940557) (lf 107212987236382) (lf 14026940557) (lf 14026940557)) (node (lf 1126004373065121946) (lf 950357387305697292) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1810587) (lf 127552744914956) (lf 1810587) (lf 1810587)) (node (lf 136905775554745) (lf 8560136028093227171896) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1008911880453079184) (lf 9150395787665754980368) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 6778593349) (lf 1004407181917274154) (lf 6778593349) (lf 6778593349)) (node (lf 7852630117) (lf 6789203541226405904404) (lf 7852630117) (lf 7852630117)) (lf 3547567))) (node (node (node (lf 2483101701) (lf 3424597) (lf 2483101701) (lf 2483101701)) (node (lf 7449403407) (lf 131956428636256) (lf 7449403407) (lf 7449403407)) (node (lf 8781650092566125265038) (lf 8560027915313891016712) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091621) (lf 6272640672762163413028) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887652990688889487364) (lf 107212047712272) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3825623079) (lf 9298059838636526469184) (lf 3825623079) (lf 3825623079)) (node (lf 1777875) (lf 1062937482385784844) (lf 1777875) (lf 1777875)) (node (lf 66528305913909) (lf 8707718977986822127654) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10182981059645083369476) (lf 1135014320561684532) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106115557138605) (lf 1004396184921784334) (lf 106115557138605) (lf 106115557138605)) (node (lf 8389369941) (lf 6272640660667535507470) (lf 8389369941) (lf 8389369941)) (node (lf 16980599027) (lf 134152767569976) (lf 16980599027) (lf 16980599027))) (node (node (lf 1026919682631049378) (lf 109961766567966) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13490512007) (lf 1062965522885083192) (lf 13490512007) (lf 13490512007)) (node (lf 9003074085041038983332) (lf 114359142055956) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3293461))) (node (node (node (lf 13221666949) (lf 3539297) (lf 13221666949) (lf 13221666949)) (node (lf 11289920812058490978322) (lf 7600833264370896437278) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 7584096337) (lf 93467615510536) (lf 7584096337) (lf 7584096337)) (node (lf 8523735143) (lf 6789203550022498926628) (lf 8523735143) (lf 8523735143))) (node (node (lf 87420906365067) (lf 13087703092) (lf 87420906365067) (lf 87420906365067)) (node (lf 8120639529) (lf 9298167929425630068808) (lf 8120639529) (lf 8120639529)) (node (lf 5973385289) (lf 6789167508031340363788) (lf 5973385289) (lf 5973385289)) (node (lf 136905641074869) (lf 101166478721066) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 153937533927432) (lf 1135039060579942512) (lf 153937533927432) (lf 153937533927432)) (node (lf 12953575583) (lf 122606687879206) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738600517712) (lf 8560226076996030562318) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139105067245805) (lf 7674728344649111994430) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 31338833158153) (lf 16643981352) (lf 31338833158153) (lf 31338833158153)) (node (lf 110514274869385) (lf 14966833214) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129454243881) (lf 828753601639153702) (lf 62129454243881) (lf 62129454243881)) (lf 3309861))) (node (node (node (lf 1122313) (lf 3408241) (lf 1122313) (lf 1122313)) (node (lf 33538930286629) (lf 864790088797028392) (lf 33538930286629) (lf 33538930286629)) (node (lf 132506252353681) (lf 7674728314962298044424) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974385) (lf 103365099356196) (lf 1974385) (lf 1974385))) (node (node (lf 44531361882121) (lf 15033983072) (lf 44531361882121) (lf 44531361882121)) (node (lf 136352328261812) (lf 950362884595482632) (lf 136352328261812) (lf 136352328261812)) (node (lf 761931) (lf 7231970430594467725324) (lf 761931) (lf 761931)) (node (lf 1040503) (lf 9003074050948594499626) (lf 1040503) (lf 1040503))) (node (node (lf 105014166282391) (lf 139647641436176) (lf 105014166282391) (lf 105014166282391)) (node (lf 12953575609) (lf 1044957720103157796) (lf 12953575609) (lf 12953575609)) (node (lf 1925351) (lf 846764700808478740) (lf 1925351) (lf 1925351)) (node (lf 14093884494345342271550) (lf 130855037943876) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 59927477723179) (lf 116560312827956) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262142083443769480) (lf 16376291444) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117024664621465828) (lf 1062947379332612146) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3277117)))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 1138823) (lf 1138823)) (node (lf 103915460010125) (lf 139651399532616) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028331806735) (lf 846764700003172360) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941613) (lf 1062963872007028816) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 3441021) (lf 10403029131) (lf 10403029131)) (node (lf 103916265447573) (lf 9372026947921477763116) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705007206549) (lf 6936642381429482881036) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852679219) (lf 8560054953404329705510) (lf 7852679219) (lf 7852679219))) (node (node (lf 14027071633) (lf 1080971123556745246) (lf 14027071633) (lf 14027071633)) (node (lf 35738221977645) (lf 1004406080392364044) (lf 35738221977645) (lf 35738221977645)) (node (lf 1728715) (lf 134149814779916) (lf 1728715) (lf 1728715)) (node (lf 136904835801273) (lf 7674701319752812838968) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 417827) (lf 8265042144118633463824) (lf 417827) (lf 417827)) (node (lf 125907571875973) (lf 14966669354) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564517) (lf 7674674278363839266836) (lf 7852564517) (lf 7852564517)) (lf 3178765))) (node (node (node (lf 4630618117) (lf 3359063) (lf 4630618117) (lf 4630618117)) (node (lf 12953428113) (lf 136355548954736) (lf 12953428113) (lf 12953428113)) (node (lf 6510223439) (lf 6272640657369000624136) (lf 6510223439) (lf 6510223439)) (node (lf 1135039063399416036) (lf 7674593222366639472676) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 79174300680324) (lf 13087522846) (lf 79174300680324) (lf 79174300680324)) (node (lf 1396180759832100914) (lf 9371873836529263165504) (lf 1396180759832100914) (lf 1396180759832100914)) (node (lf 1777815) (lf 6125057699778824273932) (lf 1777815) (lf 1777815)) (node (lf 112434676543674628493180980) (lf 8560226090190170095654) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 116558232961156) (lf 1135014321366990912) (lf 116558232961156) (lf 116558232961156)) (node (lf 1135012671898681516) (lf 1044957718626762766) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 16980353237) (lf 8560054940210190172174) (lf 16980353237) (lf 16980353237)) (node (lf 17114816747) (lf 8560172059089269456956) (lf 17114816747) (lf 17114816747))) (node (node (lf 335911) (lf 131951999451166) (lf 335911) (lf 335911)) (node (lf 1646665) (lf 14161477688) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 747687708834709540) (lf 16040927463) (lf 16040927463)) (lf 3473689))) (node (node (node (lf 2617319431) (lf 3260771) (lf 2617319431) (lf 2617319431)) (node (lf 1089970077883973778) (lf 9297969747952281223198) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 53331750363153) (lf 8560117987306438590472) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192090831) (lf 97867541135396) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 113810124972175) (lf 13423108168) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825639465) (lf 9298167932724164952142) (lf 3825639465) (lf 3825639465)) (node (lf 8120967257) (lf 8560054939110678544396) (lf 8120967257) (lf 8120967257)) (node (lf 9298276040563618513108) (lf 8707709972986590625834) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10671579283) (lf 86871082516496) (lf 10671579283) (lf 10671579283)) (node (lf 139650863194270) (lf 122608164274236) (lf 139650863194270) (lf 139650863194270)) (node (lf 123709622460577) (lf 114358739402766) (lf 123709622460577) (lf 123709622460577)) (node (lf 139104664395965) (lf 127556100358206) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10920940896786378440712) (lf 105564659515436) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 128107132035269) (lf 1044957723055947856) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500509225) (lf 11141382182) (lf 66527500509225) (lf 66527500509225)) (lf 3244331))) (node (node (node (lf 40134926016521) (lf 3506545) (lf 40134926016521) (lf 40134926016521)) (node (lf 64325255864357) (lf 1008916274136809512) (lf 64325255864357) (lf 64325255864357)) (node (lf 1080987069898670224) (lf 114358336749576) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129722695761) (lf 104464611000356) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 79724190736521) (lf 16107724912) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685041835) (lf 1062972116733624328) (lf 12685041835) (lf 12685041835)) (node (lf 778267) (lf 9002857861673805905932) (lf 778267) (lf 778267)) (node (lf 17114783987) (lf 6936804531906789441586) (lf 17114783987) (lf 17114783987))) (node (node (lf 8191210140627843104918) (lf 8855148803294062952464) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557171361) (lf 14966620196) (lf 106115557171361) (lf 106115557171361)) (node (lf 1990891) (lf 1098966279941685268) (lf 1990891) (lf 1990891)) (node (lf 1148555360443547838) (lf 9003074071839315427408) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 59926403915789) (lf 138550545711156) (lf 59926403915789) (lf 59926403915789)) (node (lf 876619) (lf 6051162634893771505672) (lf 876619) (lf 876619)) (node (lf 1117024664621449416) (lf 882806692772347960) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3440961)))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 1204363) (lf 1204363)) (node (lf 4228210727) (lf 136353267253326) (lf 4228210727) (lf 4228210727)) (node (lf 100949364644900102929432590) (lf 1098966279136378888) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389533805) (lf 1071984265401319528) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476787339) (lf 3408255) (lf 11476787339) (lf 11476787339)) (node (lf 103915996881045) (lf 9150449850652492824628) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406036) (lf 747685508469276684) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9224480056519836713138) (lf 7010591501604692099110) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10403094675) (lf 98966985670696) (lf 10403094675) (lf 10403094675)) (node (lf 1423172670715232300) (lf 1062972117002059788) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 1663131) (lf 1062937482520002574) (lf 1663131) (lf 1663131)) (node (lf 9187586568371679461560) (lf 7674728341350577111096) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1466531) (lf 8265069165716397735952) (lf 1466531) (lf 1466531)) (node (lf 1026930679425286276) (lf 14161428530) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241477) (lf 7674692292762348781588) (lf 15638241477) (lf 15638241477)) (lf 3162383))) (node (node (node (lf 9463472261) (lf 3391835) (lf 9463472261) (lf 9463472261)) (node (lf 12886311056) (lf 139654620758136) (lf 12886311056) (lf 12886311056)) (node (lf 62127843434569) (lf 8560036922513145774088) (lf 62127843434569) (lf 62127843434569)) (node (lf 1135037413930598572) (lf 91270471270436) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 94567664820356) (lf 1597480) (lf 94567664820356) (lf 94567664820356)) (node (lf 4362543157) (lf 9298167925027583557696) (lf 4362543157) (lf 4362543157)) (node (lf 1827015) (lf 7010501415318493364236) (lf 1827015) (lf 1827015)) (node (lf 136905641320629) (lf 127554489745446) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 116560313360516) (lf 1135017070347386952) (lf 116560313360516) (lf 116560313360516)) (node (lf 8523358271) (lf 950360686377500692) (lf 8523358271) (lf 8523358271)) (node (lf 1040479) (lf 8560117990604973473806) (lf 1040479) (lf 1040479)) (node (lf 2072701) (lf 8781587031169715273788) (lf 2072701) (lf 2072701))) (node (node (lf 126455045701766) (lf 11543085096) (lf 126455045701766) (lf 126455045701766)) (node (lf 57729796874309) (lf 1062972120223285308) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 846766900637040676) (lf 16577847527) (lf 16577847527)) (lf 3408159))) (node (node (node (lf 11208302727) (lf 3211625) (lf 11208302727) (lf 11208302727)) (node (lf 31339638579221) (lf 9298059819944828796958) (lf 31339638579221) (lf 31339638579221)) (node (lf 132505178595529) (lf 7674692286165279014920) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203773485263) (lf 8707691955289546227748) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 927820697673220230) (lf 13826023502) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8120705081) (lf 1004379691844468744) (lf 8120705081) (lf 8120705081)) (node (lf 991321) (lf 6936804511016068513804) (lf 991321) (lf 991321)) (node (lf 9298262528114529304756) (lf 8707746001783609655338) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1269899) (lf 105562780467216) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702584) (lf 129756533358700) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1013431976714698912) (lf 9003074035555431710734) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1139548161054572732) (lf 8560226106682844512324) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 11611234443) (lf 123156845821996) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 15570108499) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803303) (lf 882798996190953514) (lf 136905372803303) (lf 136905372803303)) (lf 3277107))) (node (node (node (lf 110510650499205) (lf 3252619) (lf 110510650499205) (lf 110510650499205)) (node (lf 64325524299797) (lf 1144030862041055272) (lf 64325524299797) (lf 64325524299797)) (node (lf 679955) (lf 8781713103371979554824) (lf 679955) (lf 679955)) (node (lf 1657386792662138960) (lf 107763145932836) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9731956873) (lf 16644595832) (lf 9731956873) (lf 9731956873)) (node (lf 12819259563) (lf 14966390792) (lf 12819259563) (lf 12819259563)) (node (lf 1007691) (lf 8560172032700990390284) (lf 1007691) (lf 1007691)) (node (lf 66528440295481) (lf 8560136024794692288562) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 106113677910161) (lf 927820693310341136) (lf 106113677910161) (lf 106113677910161)) (node (lf 565315) (lf 1004406082137194534) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 6936714443421567451156) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 9003074085033454960744) (lf 3162371) (lf 3162371))) (node (node (lf 11611234445) (lf 116561118134336) (lf 11611234445) (lf 11611234445)) (node (lf 7315480645) (lf 7231754255613330292744) (lf 7315480645) (lf 7315480645)) (node (lf 7449960491) (lf 12349341752) (lf 7449960491) (lf 7449960491)) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3490127) (lf 1597587) (lf 1597587)) (node (lf 7449600043) (lf 131955623329876) (lf 7449600043) (lf 7449600043)) (node (lf 131405532684431) (lf 6789140484234552836104) (lf 131405532684431) (lf 131405532684431)) (node (lf 110016824881924623630630956) (lf 1099008062188847212) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1155085) (lf 3539327) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759972) (lf 9298086853637220974644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 974937) (lf 855771899526365196) (lf 974937) (lf 974937)) (node (lf 64329148440629) (lf 8560136018197622521894) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1220629) (lf 1080971124496269356) (lf 1220629) (lf 1220629)) (node (lf 16980123837) (lf 14966423564) (lf 16980123837) (lf 16980123837)) (node (lf 6510321749) (lf 6936714440123032567822) (lf 6510321749) (lf 6510321749)) (node (lf 8523849851) (lf 8781587028970692018232) (lf 8523849851) (lf 8523849851))) (node (node (lf 88255274414891845003001860) (lf 10603528222) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5302198343) (lf 1004407182856798264) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 104463537258516) (lf 15906676901) (lf 15906676901)) (lf 3490065))) (node (node (node (lf 10000375941) (lf 3440993) (lf 10000375941) (lf 10000375941)) (node (lf 16107700368) (lf 1008893184392364062) (lf 16107700368) (lf 16107700368)) (node (lf 62127843434513) (lf 6936741458422261956616) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211051) (lf 7674611236765148987428) (lf 7584211051) (lf 7584211051))) (node (node (lf 43432789811215) (lf 13087637548) (lf 43432789811215) (lf 43432789811215)) (node (lf 4362543145) (lf 8855365006862502707272) (lf 4362543145) (lf 4362543145)) (node (lf 2023575) (lf 90169349013516) (lf 2023575) (lf 2023575)) (node (lf 139104933028053) (lf 134151559610406) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3825377289) (lf 1144030866671910996) (lf 3825377289) (lf 3825377289)) (node (lf 516127) (lf 14161182740) (lf 516127) (lf 516127)) (node (lf 2089183) (lf 8781505941087655018510) (lf 2089183) (lf 2089183)) (node (lf 14020088513050675216444) (lf 9003074060844199149628) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 57727112241189) (lf 13825065000) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877828) (lf 14161510460) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 1062939682751217700) (lf 15503777959) (lf 15503777959)) (lf 3522847))) (node (node (node (lf 13355835527) (lf 3244397) (lf 13355835527) (lf 13355835527)) (node (lf 64325524299827) (lf 9298113863140357341214) (lf 64325524299827) (lf 64325524299827)) (node (lf 132505178595473) (lf 7674701293364533772296) (lf 132505178595473) (lf 132505178595473)) (node (lf 1080995317913796814) (lf 7674692301558441803812) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1187857) (lf 14228676692) (lf 1187857) (lf 1187857)) (node (lf 136352328261812) (lf 1004392885984198664) (lf 136352328261812) (lf 136352328261812)) (node (lf 15101272265) (lf 8707691942095406694412) (lf 15101272265) (lf 15101272265)) (node (lf 991351) (lf 8781587021274110623786) (lf 991351) (lf 991351))) (node (node (lf 1288081174635470862) (lf 123154966773776) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 175926223011896) (lf 1004393987374891044) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925349) (lf 738678309751390228) (lf 1925349) (lf 1925349)) (node (lf 2089087) (lf 8707908145663846449220) (lf 2089087) (lf 2089087))) (node (node (lf 33538124898341) (lf 139649520484396) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443769540) (lf 1099008065611399276) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789388489) (lf 1098971778305130538) (lf 132506789388489) (lf 132506789388489)) (lf 3424567))) (node (node (node (lf 109960357789828) (lf 3449251) (lf 109960357789828) (lf 109960357789828)) (node (lf 101716973740181) (lf 9297969755648862617644) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728659) (lf 720654015100207116) (lf 1728659) (lf 1728659)) (node (lf 16175194349) (lf 114360215797796) (lf 16175194349) (lf 16175194349))) (node (node (lf 14026940559) (lf 16913031292) (lf 14026940559) (lf 14026940559)) (node (lf 16845791403) (lf 122606285062156) (lf 16845791403) (lf 16845791403)) (node (lf 1827037) (lf 8707800028486463782924) (lf 1827037) (lf 1827037)) (node (lf 13872496543863466033208) (lf 129754318340146) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 105563922088080) (lf 1143993478645350416) (lf 105563922088080) (lf 105563922088080)) (node (lf 1630403) (lf 1071979318001647654) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 90169885884436) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 9003083094431732973676) (lf 3293443) (lf 3293443))) (node (node (lf 130303739125925) (lf 138551351017536) (lf 130303739125925) (lf 130303739125925)) (node (lf 7315431437) (lf 8707502788712033533960) (lf 7315431437) (lf 7315431437)) (node (lf 15906726091) (lf 1098981673909780540) (lf 15906726091) (lf 15906726091)) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p36012 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x118426f8550a1db096c6da47f58fee1fd2875c89b103b21b440e50e98d324292873c7250edd43960368146a1c71b342978756a1c30ccc1ac50df867e057286ec6a50dfd436e3b190750a9143662338556a1af090c16482aea1ab0b946fb50d38a820d347cc50d189a6433e2e48702a0b714dc1a2905aa19b09c40a14545899a11342a250cb8b6a17a25acc66116b1432622f8426a18f1c7c83450a5863e4292862c06d0285430e25790baa18318843948752a17f16640d350bb8a8242ea85ec4b9097e42ee1a38f98892f14bc24b5083a1061faa85cc6430ced402e23c900a8f7f1fdc3df50b79bda37fc1378db6a16b14643ab50b384ea393a858c7b9055e1f7e43f87dea15f20fc856c87f0f5942ae37686e90af540c6818815ca15322344458740a14f14b4852c72b0ead210e25287a9112a20ba3dac7eb0fe6225442287b5108605742758548a1470cdc82f906ea05b40b444950a18a7e0d2c0b785190edd421684287b48e5f1cbc396857aa13f11f43968696a0f314cc22085468f4f11e43d347bd8f7a41e41ad509d8a7e1cc41a68774a13711e424b509988f2124a84bc845108542562fd867b1fd93e967d28144810704ec1d384c0810302040028082a12714b43ab503f8bba40fa848c2c106b93ece2d785931f65423e29c80bd02bd42362e182b50e31422e35b86c50af54226375853f0d661af4392876d210f1934328857aa10b225441d5083912a1ed40ae50638a76418a840c151018e05b23d5c2cb0f55412e265847320951f8e3fb87e2a0ff3e5483ec35920f7210c83cc8450fe51eae23984cb024a05143d487ab112a22343da882502ba13ac244507789c6178c38c504da09a209283ac83b20e7225444950718e3e41be29b86e7066e1d8a836c1530a823e641828139049d41ae41d8f94a0d314dc37383430ec5419e1a2815ca0cb13ac39f506389ba14ac2aa50618ec6417e449889520bb1fac1ac505b8c861d92821c53b208541661d183e6a0af207c39f5055911a222a829c82b108a224439f4803904a2234401482790fe209a7d8c473098a12247d88f94a0a314dc38f90290ec6413e445904d911a225a825c489028a4126412888d0f55411e39886eb208b14fc1a4876ea087138481c50418b5e1db240fc81f111540fe375853f0bae15ec397864d0ed940f635986bd0af540ee42287bca07314b42aa5037897e1c5281ac6ff2067210c4228880a0630d64817c7b5205b22543f5502b8a7e1bac3b750298e3e1cfa31cc53b0c71409e26e8714833b00d40ce502585ae135c0a3502381223f3a2dfc5bf0b7a1302810c6070cb9407e8018691003e15ea0dcc1930b7e06e280ec8810f6321143d8501b812202b280cc5930bcd405e2ca85e69fdb164c319421384263fb280ac74d0b3618da809c59b0ead02de11a80b38166001c05b50118d0e164c2da85e6a01f17ec10a500d8b6a214a7e0c0d300b61302431c4ab095a3f023f3c8630fcd402e2958496a013025c0ed4fed807e02d47f6832ea00f023c05a5005800a034a801c19705021a4412750018e9a0cba7ffc367047d3ff61bb848307113fee333862e9ff3199c2f34ff789b613027fac047092204d27d9c67b0bd106e603181b88e37011c7d947138e2612b438d4ff382ae05540104791910e1e427f8c56f0cb91dde3bb80029fdf05541824fed8ea21d240474feb8322011414b81ac8f67051c3c3c7870f6521d63578781824e1e0443a47558eaa14143ae439b86fa0e6a7f4c5af0bd13f9e2d785e69fcb1ff4439c86310e51df634787fd0efa21cc16486ac9fc70644020820f0349214e02e81b68fa3064402485a503551e0e3e8855b0f06214a7f0c62f1fbf17f42ff851a9fbb06442d18691035a00241274fdb8d221b427e8c1911fb606a42ae855f1fa13f6e0028007036e159c0ed4fd98c02076a3ebc77d0fad3f5e3e6878e9fab0df402485a5072d3f4e1be80490b4a0e623d3c4dd09311e063c087a68f9b22143e64fd1836e003c0ed479590721e523fdc8770ff5217e0c880490b4a06a2426c85f0f8b21dc3e247798ef221342ad4fcf8c0e076a31cc52b09b2154a31ac6350abe18e27e6c7991f9722543da4fc98b3a1d4a06dc4a50f7221fc41840d981b2003c06d4d998d220a2436a4d7b9f923df2541ca831af609dc7304a8384ea09e46cc4a6594ca17345414fc99f0619a47c24fc7813a146a7e2c35d1f8721f443f87ee9f8314ec2a7876d0a2a1082403c86d100d17be29d84df08c6154a2f6c5ef0aba17b27dfc53b08f213642604fbd8a7613842aa4fa98a7a3ea27ddc09103ee02b27dcc6070cbd182630481da8d27130428d86930af61cbc3794fb786123ed639a87330af50fa60a8802087c70fa425583e29f670df424885a10735180e30286030a353ec641e8faf911a209240fc88d1079100e1f684028f0b1e1440f4fad89be14ec22a8fa70a0615427d5c53b08aa3ea61d184269f4f0e8c29d84550845198e39887708cc3198c2b386609f4b1ed444a87a89f471d8c7d0c7bd108a2272181c60b0a350c06181851906013e7e09c814f02e93e762ca85e49f371894316857a9f33054c0b74f9789ae0b2437f4f958a66131428f85489f270b0415d8a969f23148429984491f1f13442a2408f811e024c28d4f8d8ae6157c02281ac9f1704641274f89831606727c3c03f015d) (ReplayFast.packedGroup 6 0x472625183bea38f3f2c8e2c83b048d470e26b8246a38319548dfc7250ed9465e8cb876ca3630fb4208519189761c5a89ed099213604ac1cb510ba1064262864c4bb0e31420e0238396905b190c1a087668f0f41242434143905a1e1c0a1505b8c82104280fc71f20b53ec62cb8392912b0e7c061885a911b0e8c1ef48878a561552442c2c51f1d21fe01e887d8b3a0e5a43bc039007a1252436c6450ce92186218861710bb100420888171019216e29a91b0892711e424948518a46442a3dac5330f69213e29990828efb09643be484b8dce44f2424c51f1f611eae29c87aa908b065c80f483984ee46422a5c53d219106762c8819c8107150404142478a66152a0c7c18f048d07560c681d487130ddc1c441a183160682209c535082512262398488890b11cc24247638a6e1d8a0b0c53902c1056e29c815a82bf14e40af47658a6e1d923b0c5370ec11da629b8768883314d420c44178a6a105a208c5350821105629a8414833f062c0cf477b908a1dea3cfc8450f3d202642288088f1721dc3c547ff910e1ffa3fcc8870ff11f0e44387c2902321b4408479d90da1e723d1c87f0f451f2e43f87ca906f21fc43e44fd911a13f2407c88d101d17e644a85f8822b225408a47d3912a1f4a3f4c7e910b50e8641c83a08f1b20e43c64833910a20ca3bbc8850eed20d644288608f2f22143cb45f990ba17e22adc84f0ab520ce424855a906321442ad47ff9096156a27ec83709f9129641984a48f4720c4252477b906a12921d0c7ff074104563d1811480071dec00145458a6615128dec4d10a8f14cc2a3411b85021a4408d824e8ecf14dc3b34f978dbe3e5a893c52f224d410629f9040a37705f487f50398a7e40e2804c1952011214e0c98852a04706548114d998b4636627eec2891fb918260ca86088cc714fc33141ad832206b20d5c19103550e4e1be839287330df41cc469788fa1a5a08ec47f0239069e0c881a6835306440d441a5832206922abc53b0aad155629d85548aa714ec2a945518a7615420dbc193036d06d60c981b48367064c0d9449b88f2126a24ac4790929126623c849887eb0e041fa439586fa0e521cbc37d072d108e29e84228ab314ec2ac43ad86fe0eb20edc19503b5109629e8424884314f421044278a7a109a214c53d08511dd629f87748edb14fc3b647718a7e1dc2127c197049d3e2e0cb8f8a82e715040b9416d8a8205b27ccc5411f3105be2a0816e82e315040b8476f8a7e1dba3b9c53f0ee546e6392902aa13f1bbc84f500d832640327e8c1f31fa13e7e2a08f9ea36f00f403c41758a8205d28dac3a5098146ce22386171ee146c60ad84f9082546be1d1845907cd46b631a91ab8c2e38828d4c617234f0fb420051a5802204ca7c7c4d10a66051c8578f8ea34713447ca87b3108d4686271919f8bc61c428ced0f70dfd466e01b8078a33306bc618512788f21b2489350418de241028cbc6c90d72421a8cac62121e91d7631386cb0eb9464e29e83a30981464613882791ca142062a09080a31f0e0c1f0514f8cee20168a78804a31b2244409c845102520963fb88908a93131c2998549107a223441290faa31706bc75051898e2a1c6435b903e8197172c86f40c7818e032c01051878a661522885c4cf2215461636f86fea307135c16c80710b9e051c80e8702a217442c39f51818682436a0aec53902b942fe0c890bea2ff40b41ae517d823e426a8bdc7290e4e15ea8bcc87f100945de2bd903d0dd21c428bac3552262051a8b7c62722dd1eb63d6887f0fde0d628b9c30d0ead45c629690d8a2df18842bd516d86660d728b5c52d21dd45a638188791127225429b88930ec5459e29d9038a2cb0afc1af5163a0661c0a86cc53b02f243628b0c6df0e05200640b8800890f11cc243449389260e2c319515fa2660d7a8aec53b0aaa15448adc46702fd441e29c9106a2b318ec7d451578bf643d2540c5cb0b9e2a028aac39f0785454e33c915190fa453e43f8868892f137424b514da12a1d528a5c191053d45263758714a28f0e141df5143853e450c150477f800620e43bf5145857e0d727e7c1951f9d419e29c9066a28701140d450df8dbe0b1c3814c3b8a72437a415c8070f5d1fde422882a8f431fdc3d0479ba15a1e6a615cc73185606fc61d4817912a205a8a0c72b06461b043ab513f807201e289dc5370dba44ea7ecc1951fb144f61a09120a277190c33b8767227341cc43251378e22427c81f5135a1f21faa899c145226342b43f7449788f2125a897c49f056544b6423912b8fea0d7a435c86d10d540de2579036a2531bb42eb8710a24f0e2c24944978d7e125a892d0f910751f763ee889522471fac1ae5121835e0aca88fc4571f511f5643687d4a23b074418450318a7240c288dc6dd0e3e0cec830510b8dfe222e885888aa23341543f64fa38a6e3e8a886c4d72219445e87e86fea0c314dc8305115825604a401051138b920f0a888c52f0eb5443e35c857aa06b133c7ca86a72069436e29985230e3e436a886c145203a1bfa885c88d10f53e8e7d1815ca1cf14fc87351098a0a141c182510782ba4416817835ca207106c06c5101a05a0d6a87fc53b21b143f67d7887aa0a31b7482850fb88e60e1424250f9912a1f7287bd07310f120be44a882f094943d637786f10af543ce83d835ca1e313ec83450ef8a76)) (q (ReplayFast.packedGroup 6 0x452438c87590d7a1acc2d792748007273c05d89d502f605f44ee85270996268445e88b912a6273c18b89db0d460b2436f93071f2e479c923806700da01a443c887b024227447e584df231e10ac001431793ba26844a9904713be1c7c373923a8177275c4e78317151602ec4ea89d113b6147c2e491872066458205dc9d513a2147c7ca844d017620ea983c6a324594c0e05e80eaa5e7277c8c0c6e7230149c62e18676817702ec938529f897e05d2938d04725e5468e0369270a1e30cfc84743179516273c8d184ad2606275c18b930713be275428f9187107641cc7e592fb21e24a7c4d053078692439a18bc36921ce0c5a982c60b013a076a981c9d72346138c4ea89dd13b6473e7ca883f106e473a8d1d1a313ad419e7cb923910f213ec83352fd824a0aec0a2904b0f5213ac833cfcb20cd4b863f087df20764b7644c90f0a347273c96e92e123462a2c4ea8f9510764bcc06f8181253f114c7ca884110d620fc41b883d1f5e147c4ef83470e56054c18f830504864c0c24492fd024a4a7c36089cca60720ec18f86e7108221ac87c8699253e276c1648341055d4c0602081aca5ff1b7437f52fd9f2e276a94fc713253e1d5297dc9d525e641aa970d1a31516275c97089d50a3e3e5441e883f1f5e20dc2448f97024a276c4e686c122914be63ac859b21ce455c3b852e18d3245244ea92e113b5468e8d1831713ad4bde2cd86d4862f27547ca883b0a3e0c5c97952f5824a0512979d0731f964b8c87889dea3472a2c8d189d6a4eb17ec2bd51a386d2439c37786f10db612ec392877123720dbc15a91a30d3249d44ea52f1a0663e5a93ac2b51f2a20fc41b86ff13b5468e3aa85fb1176275445f857b0b26167493a91a2a5bb4b744ea52ef80d626da976c06b05b23e3a96ed2dd13b94bae39883048007203c82a8002a03f41cc80f52a3817e4a8c20a52dd93ae4b74293831788a602ee96d89b68007185c3a2873b09f613dc0ad8407062e021c05d8002a5d305640c052e7817e056a96ec9cf15164b7497382c5136d4b9e4e792e306d64b9619f8f14a5c7254c0bb89a09517132c2688a8aa5bb275496e89d725c33e5441f883725bf032c4db52dd93aa27744eb89db1f2a0b6c41e89cd1f5e1f9a96dc06b11094b664e686ab13b94b5e32c86570af54b5605f921ea5a712149028408880714942019205090943f624290fd0df54b463bd8880a59f431c3739268a59b14b48a052cb8ad21b42964c5a107254b1e3df8882a58b425c8c352c389760f9a960c3a30841461615e9184a57f20dc8bc91c8a4f7185c93d8400a57b425c8de51958c4e465295dc6e90d2d4ae60218394a56f0e7c8d852018a3e1314220838524014ad637c8df2a1bf173c86f52b38182104a958c72b06461d6a957c6eb0e3146263759188a10b42142a352ad8e4a4aae375876c890f0e1424352a98dce47ca36cc39f0db138362d2839a9b7738346e481bf1b754a9e40e8840a54b10bc8d8529f8c1e4a7a951c4f902b54a861d1846ea53f170c33c529d8b264a6e2fd8632a5331aac7c1488789b2221a94bc4df08c2156294ac3830d324262949c2d10dfd4a4640e889b0ecd4a3e88b8488a51b010c1cb528b904a1cea944c5370dce1dec44e8760a50f42b442d5285811a02c2941c4bf02dd4a0622b9226a4ff0e7c05f885b24fb45e41e14143824a050c3f3527b89ee1cea93cc69909091f9e29381250d561222001c7e7000549de1e0917910b549d603383e4a4e71cac3a952718b9248da937c34d24cd49b603d926b802204b2934c7a31131499e398876ea4cb12041c2921d1ec9498e3b7876d066218ec0af9261882a497e40e87baa4571c7c915525d824a412a92dc72b0a3549663ac87570a36166c2ff8632a4af1c7c3b050c9a1920f9292ac52d0aa1494e01f80aca09341240a05251902e41cc208924f89ee1d82926c4fb0ec5492e1c683e0a4933f2c83990f1a1e2419a923c2d10d4e0494886524587e2193c2105243a43a3d72920c71f247f1b743b0523d85fe146a91dc0bd068a057c7d08762a47341a487b8f96a46f488480e9160a46b005c09652338ad21b3a401c803090948c604b8fcea45f1e8c42dc7b91036216a916d221203a3e5a8c7c4cb08e614e436f8f9710f221ec4178faf073a463c242522b8686485c83452298dba1d8a8bec6490ecd180e34c917c883b180c20e83f4a2c30b248b052278746108a912d12922f61d5a911c2bb028d48861648146a43f0e7c20947ff8ba21ffc42b521d807a0e5290dc08d016948663b39217913a485681d815ea42713842a8521189561542907c15302e948363a4851aa41741d48c35209a1d61042903c401240b20444145203882e43ac3b25201890e3ebc41e8546a3ff104433891fd8f0a21ba8fdc4d1107e42b48fcc2c90289444e1cf9112a3ef04e401051f58dba47ce38f8762a3e3054c0b651ef8c2e19d28f6c5c30e2d47ae2d08396a3d314b42ab46d98c8a105a369c6d90ac21b4a8f3c6a323cb149c82551e389c215621d8c6df099611cc35185271f2e21e443d882f1f5e0ec4242411d827204728f0c82f1045477e2dd81b6a3bb1c943b8477f8efe20c28edc6430ecd476626f8550a3af165c1cb51c9a3921bea8eac52b09b215428e9c6170ce147461f684128f4b1ddc3d251cf8d463e5a8e6c0490b4a06b28e5d033048d) (q (ReplayFast.packedGroup 6 0x23c9294fc98a5e1b247e49098a7ab32b49e9ce2103d237829e8c2551b894f3e0d78e9ca79b133c2e59163230d4f2e00b8134a793167c0d353c78b76214a9e2c4cf230d4f0e29786270d921d4a9e0c41509ce151a9dfc7710ee61bc439753bd8a42111c2a350798a4241e29ddc04327730234057444f89a2113c0368247215e48829dbc8590ba54ed626893b38a42461a9d8c04509354ebe022804909294eb62b585710cbd4eae2af865ea753030c0af52758dbe133c1a191cb9f461e9693a9186824f00940ae815f09ea05340a5804d0f46049c1bc87a4a32f1d648cb87568c0720dc8568602a19f133c22691cb219d29fe30b861b14fd13c62788410a74f148c2a353a5a58e3e5a9d1c197032a0c029d0c7bb103a1ee429c80bf073e1e8c2788412a73f135c0a251a389ae468a301c4d70c063e5a9cec4f70821180e3018144a73713642959393a1324e4c84d53999f361d629cbc15303014e5684d909902324e4e023812ca72314142838306a1ef1c7c37f90f70ec14e3e2df81b6a71b203440b9362a66712f409d842307e60082904c03f008612523b4c649073e0fb49048768818f4de406351978e4a46548cb40c7818e0fa69bc817302e204ec1f4483180824cca1f7c08d01ad014627883ed07de20bc418805107414e2e291938989a2461a822c73120894e1e2e993858fd21f229c1c34702a60c129c0c15302e14dfe1d580cd084522f645e8f96a6fb15bc36a537b8dce436a9bcc14f027205ba9bbc6e7055d4dd612f82ae823b053c08e5373868e05c29b8c6ff11161d129b7c50722120c1c127801703b54db62e9807326d71e3442c53698e6242f43b75367883611ba9b2c42f26c70fb420a5361849e0c129afc62b0eb1479609291e4a6bb1cac182535b8c821d9a9acc155049d4bde87387250dde1d5c97b87588d2b1a5412751f7827647da82dc44307da0e7c82d528388ba155a850d2830aaa12b425790a0a5a34b44381535789be118c1f352838a0e14141a5928326ab0d2c3b753538d4e4cc60929330a6a31a8c88b534f89be118c2ac534d900e12929a5c3851c15445e88b8484a5db049497653498ade18ca9a3d03b0fc14b4e292838525a54d163698e24a0a7414c24453438f8a1e4a9a0c61d0e814cfe2578554a67b15a436a51a5800a469299dc0452673168c0d653378c863d4a99ac5c922754c2698481449f4b3e940ae5325808e0e6a991c4e9230d41d6373876720ea151a1e4c3d90792130298ec5b30b621302902c525080e481424443178b2a0c5a859d31d264642cc77d532384be098c733531d9d1a4c747a2531fa64a4c7c12f9322a667167c10881aca663149482553259bfe4c946f4532f828a42bc8c3532d97c61ce45f44825904a40a28cec88b20511d8e38f919d0ec54cae37f90330a8d4c4e26b9312a6530c143048300a64f001c0ed52ed8a4e4bb2201c38508054c9612d8dc2a64709d46d9531fa63e3792990c45b0aad4c7e1318db6840308047ec4fa389d613a47d1531d84b63c0298dc1d90af51f8e3f1889ea633137c2aa531788a646f298ac3350f6a0d62989c5230d4a4bc69789186a623479c1ef530f8ede1dc43779195210e4c363658754a617173c63a4137867e02f46a04131826e0024098488580d611244425309a15a20fc7ca52fb8d461bfa97cc4e30bc60f7a976c6ab25d94bbe392831f06924be485252d9a0aa1cfa91cc041015934d63608712862f164c3aa4003939e000c18b817d02f6254c4d089d913aa132c69a916b13a201b491c92d913b54b8e3448550a5b345ac4e8806d24421ea493bcfcb21e148e68b589d10a5a484c215845b13a60e1405f839f24ed34d64d0895313ba4b644ed86a3099626841648d3513be1c7c91c4d359342254c39883490ee2195406c833f017a43c469a87b9215a4bba96cc9dd0a4e132c23992e325b2273409292ed8576412a971c4e1117e22ec16d918913be1c7c1a186e70a7243c43dc903b0f4622741ce87690c7619244e9845b084245062818550862f000c4e79141062e2762545c329081b1b0490c8754862f275c4ea8a8b062e103497189db0a3e112497689b6881b2a2c4ea89d7062e276c164851f02b2060406f92fb0e4a22fc45d831f0692439c3b886ef232a421c3aa86cb0d3249744e64317862e4b8c45f88bb2612273409282bb0892051485780ba862f14cc23988bf1176411c4ef86e7062e0d0c2819309139a049415d81450f5242b47e5882f107e057c1ce80bb01721034215842313a54c2618f86c105b61d5438986270c42175c8a1824b0af54bce09282bb02894bbe15a92ef028d4a4e04881daa4eb492441d5259a1f21ea28cdc057233548663438712a3cf00f41cd518f8702146a8a0c9cf13ba275c4ea8a8b239e276c82392f2a1d31a94949508f8b461b3a45ed0331f2922e6300863686cb0d1484740bb8a3e151a034c6550841000e4e780bb02fa254c4ea84cb000614b403489db06ca274403685c905921b7c91087b1110243a4380436580d2276c296817b134205f44a9853b09be1544215845513a602fc16486df06ca277c1a1864124310d961f685250cce1c9493184b3214a1a648258125139a0ca492c814902b61eec40e8645082901a6296817b134222fc45d84e100d2277c29683178996450485289cd0d324bf2034c7250dd646e43b6836906ca) (ReplayFast.packedGroup 6 0x14f429d8ad715de0ff42378ae895b72ca459181c9038e2cbc9968ada96e3514c4bb853d0a7e08c43308b70a8ab2c841b58b2a96e351545b88b3116fe08645c54b7196e2089c10d8b2696e32c941108b70a8ab07cca2a8b83044e2ca40dd8b22a8ab2dfc5d581bb16d5514e29e8541045e0362a1bc50b097250b61258696a85716d40da4aaf80ba06ca51eca3d155e150429e942c955f28f4557823f16672ccc07d8b5c955f14f42a0822f285528f651e8bc70a7a14fc1148a55046250da52ac3410a7e1504557833314a92abe29e853f0672030c557544fa8962de251ec53f0a8228f41a74aeb95d607340e38b6695d72bac0e48ade947b0d9c51e944f12ed514602b81b6a89f0dac5a68b45039206ec0e3944b168d508e02b81b2947b081c0f9850d0a16508c51e544b95ee015c0db85b517b54cb602b85b5036d28f69968bc292ef512ca21853d0a8208bc118836b01b225dc51e8b2092ef14f429f86610a8203644bf896912ee25ec32180c31661513693a899ea89714fc2a08bc728930d0419f8a44947b14f42a080c1017a28f2a23c21f043a2cc2a22c0df030111a61d78468a8872d7429d854103055106a208b5ca6874d0c05354418a7615040c2543f83062d72a1ec1b7002a15eaa1dc05723bd50e629e854101ee0362a1bc66117c9494636e9250a83f037c06c4b05a83e2c120c3c53b0a82061c5a854358b52174aa19c0df015d50c629f8541069d50be29e853f0cfe1982a16c23328570364599542981e60362a13c6672805507e29e853f0c0e507aa12c331060d508e1448308a8431c6438a85d7211502ee26280baa83f16ec332541d8e722722a0dc53d0a7e199c33054198a7a150404b805d01b9505e134826d1cc95056a0a81c9038e3182a0ace69039a308aa09c4e300fd50460138f88a81f18040fc9008a70f16a42c29387281b00b47c4540b87a23f526c3d40b1b0e09cc723540b84ba096c6ba54098c921d92a03c39f086a104aa02c691049d4ee601b80ef27712afe2178441157d500e2fd862ea80335c46e2826d1bed4ffe26e852f0d7e42629fec65307521082969c4c725a54fde2c9859b0e214fd626693a6a7d313341235251899a0e7c21a8649048e494441d53cd8dbe173c380529189a6172495f5157a0fa1d8424f84a30a8e10469538410a0fb226c44e881d212e104424e8546a0b7190482d86e72521398e83e91869c8700f42cb83d7072d250e300859f03fe18ca4a0c1fd008202d248dc8ef0b92234a422c1af06823a5a05bc725063e390c05b801b0ae221143ac891b0462398a48dd0e723720c7c4228e43016e1c943ac852d0a3a005437886db036e4f6448d82b511ee23bc8ab88e69237147448d88f7116e4f7c477491b9282250c48d85cb058e06bc74c536f8cfe18ca8abd3cd116d21164228e43016e15c42b1831f0e4a1dc433f86331c6307e49c848459c62390c05b884511dd38c63928c378cfe1dc2422c31f2372390c05b90e70e4a1d5c00685710ac6005437886670c66081c0db93d911ee21141178079116e172c613cc371caa38c40e08c26986f455c0dd81c7186d455e62781bd1d3121162b88563108a07e4180500590d62102755c52f0735390e0ca831f032e0c0271dc59d0b421d52676ca090b9626f2664c9c50b9226f2532d005015d02de9fa831f21ce1bc437786db0e4a46e46648317016e38ec5328f9b045e1d643aa851d0a5a1a6436585a11c863aac0d78cec9d57330475983ff1d55390e18f87550d321c943ac852d0a3a141c87386ef0db612ec25691b9060a093c008800919da455c2e685cb1c86282a8abd0e7097612b48dc8a2f0b9e2824721c07907c933b64dc89c5138e270c15e93e894cb390c9fa8cc919da439c18f855f0dde29948ab9109049e005c731c1db27212996392877121ce1bc42af8e3b095a3f249fe831f0cbe26dc18b84bb23721b2c3ab87550a06167c2ce93ff14ca4e448048423021a2a066098dcb037a36f2532c9b7150229945464e43999208ec71dc72521ce0c7c2af86ef0ee219fc1188e42816f38ec11880b69c771c948738cc9063e157c37884bb0ee2398c3ac85031c7607dc18f872527ed398e2af862d0b3602cc3ab80f3020e140c211865e99db33242af831f21ce1bc425d87250ee2077473191950b361d5c281936f19da02ca9ffc4bb095a4ffa9b7c31f1cc6166c2af859f26de4fe29ffc45907bd4fe69fc8e4519a607ac76853f9a7ba07940ef8cbea7bb4f74733536f8e4a0c7c3ab850303ba439c37884bb0ee240240ed865f0122108c11d810f1d9f380465681eb1b89398e0ee855f063e439c37787251c871d643aa86cb26dd38ee87386f109761c943b880b3046a33b69f7865e99930c7c87387250ee24fe487a4cb599da38ec66481e3196938ee0f48e3a99db33b473181e11d9d334666881e503d6390a668ccd103be32f29fec351045e000a9fdc1e91e694fe62fd860727ef4e443ac53f5a1ce1bc40da53f3a7221d5a9f8c59f0ea94fbe079810708454fb60038017025d4fae0028011025d4fa6267844726554f9e33d9018812b058c04a80d2a7cb006c00680b4a7c744243ac53e18b3e06a29efc2c727994f7667881e11da14f6e2d181a6a7b30c5c2f353d79932077c64a4e3b83de38ea97bc0410349455e18f90e7095a1c943b891b925ee1d647e49156a4a7)))) (q (q (ReplayFast.packedGroup 6 0x3c6a8cdc3e707c245862cb839aa25b014c01b807c932f112c2238431132d449e46d88df0041445e33385c919d9200e9b191fd0ced1f5e40183be8ab71f5c2ad4615888618541c384008dfb1bf424f8704a1ef1904850c76720a743ac9b149119222244c0104ff789a614941c286a7222d05ce0b881730a0e4cfa75ac459244d3a0e377824e9c6b185c2e4844307da0e7c8ff4c2b89be11542a94be58c8210c433a4be388ba154c25584af0846145c0b644878a4a121a5eec2c727992f5636f93de97a71b7487b4bcf8d5647920a1c4cb02852f1e26b922c978b135c91b470189ae1c0257fc60115fd20b6373882c957f111c55f4bb984e2505a5dbc34d26d12a2e16d8a8a88ef135c8b043a189ae488208ac47702290de61bc83a097630ca449344918b4212425d5c5af27cd25060488940975300ec0d247e789c245220cec4cb0fcd062e0c5819c8e8b13643a24ba582f642825d1c29b26752e7e2969212973b136c8934b8f8e562e2e19190e29713092c84f4b878c824e743b24b858a8a11345c1c84110d619e25bfc6f10dde1cbc8438770883b11e47fb40998a36026420e485d87da2172430c3ed0a5221825bdc2a5053a1a4436747018dbe0b243804b7980da03aa5bbc3ed280d2d561be837f0ad6158c26d8b54924f1b043aa492396ee248c351892696ef1a9c352893c96e71aac829491f8c2e187448f4b71912e415439d4b6b89b214ac84c4b47870215c41bf856b08ba2d1a5b2c37d06fe15ac2b184df08c62d562f383de96a3229446f88d3014a4b4a595cb2b185607140e58e34969f0e147af4b478cba1082599c65d08512cc628c8758965f19143248948965731cc75a81bd1d052c960cc8cb503da334217cc2f90a352c8e3958758926710bc22089329643117c58cc38106fe01a258bc62b065a1d52587c37d06fe4be2582c4dd09292c0609288de95ff07e43194af992720e1449f4ae385ae4e7a402c8050cf10fce06483f308452b86a01862f0bfa1db256ec52725161222525c44b23dd223622b888c8e8b14ac24a449189220e6239ec73d09d21d1251ec4d1017e10f48e3815e8a1b1efc44f917c8a171efc44f8764845316741cd41878a1a142c1149425030d1426002800701b9061e1148ae10a1228f4525943106d6061c5b88b20830f061c57f81e5169d061e0c38b21169a50e456e89b7039a07045aa900d168d292e29e8541149528f6284853d0a8228f4525cb2b01b203ec5a84a3d86ce50c2284c5090452061c5258a3d04422b865c38ae32861292e2848229285e2cca51ecb8b177207940ef81e716322dac5948bdc8a1308a45b28187139e14241b38a3d17ca08845c74a3d8a7a14fc3308683136e28f45258219170a070c5c44a3d965e50ec51e4a4b970614f429f85bb149514261148509170d292e0db8665000a2c9a284c22104322f1456b8b788453061c5808229281e1804a1781db001e14245958bc5044e06cc5bc450984522f0c52581870c02076c00393e101222b8458f422997862f8c2848b0f1496061c0f881ed045114265878a4b030e14f42a08097201203745b8855f000a06a4284422984522c8c57c8fd120462c941128b30845308a41118b1720462c1258bcb6b1fa22dfa587cb01178d292e0c3833f0a7e15041a08a4a960314fc2a08b5d06d60d3a284c509161e2c040f68b1696e314f42a0942896d3065c0ca8308840302441004b678d2e15ea5b2c35128852d8e2a0943e96c304048cd4b5f8ace076a5acc35d205a1d9a5a4c7b506b92cce5e18b8f03ce2f8a597cb2f16662d9c0dd8b7a9667070c0e48b5e965f2dcc5d281bf16c12ca602093e0964f157c0d44b138b322c2e02081a895e344b47ca4aef80ae0442575c68f031d2ba601681a295cb003c0ed4ae183d62dba56fc1ef17c52b6e2cc8a55807606a2284c50903de07ac5db4a3d95d62d8457281cb174925de039878d0f8d1f962b386328a132d8c0f88b6886a71a1c1204319805a021c0d1d3430341061e1908187034628f44bb81dd04a21434285853f0a820d3c2848adb060e07e40fb8ae906a60c6452a87e50f8a2b7c5b08ba91616162c01681a095bf2b84591943928322b7c0e08b5e95c306ec0e481c728962c94a1c8ae095d32e745b181bb0392071ca258b7686a70d4c5d84adb973e2d940dd81c9038e513a284c50d0a1607cc1834187834625dc29e853f0a821424330868304660d3c2a0853d01b214342858ad7030e29541828b2f164a09f40df8b228a13142411994408a132f94a18823f178e08a459941a38a7a14fc0d1850904620dcc5ac4ad78b7606d2284c1a30a7a1504117836706e60364590822916a1068e5b8945312ee14f429f82310cc22b5c56d8ae917562dac0d18bd5039a508c57841a38b6a06dc00a853d0a7e19840c9850b0a12068c10385e70c1a422ca1b943c95d3514c5b8897715ae14f429f82310cc22ba4593944728a92ba64bb8b7115ae08a41108b8715c70dac5a44adb92ee2b5c29e853f046219840cc8adb15d22b8c57781c904422e22571c9770a7a14fc118866115d216d40db805715c6071c577c22117092b8e1108ae295d32ba45d54ad7846208bc0f981f903ee2b5a574c1c9038e2f549968af095af2dbc29e853b15ae2ea458583fd08de2e8a56bc53d0a7607240e38ad700ae06dc2da8b1317a60ff42378bce95af) (q (ReplayFast.packedGroup 6 0x56aaacc81728494b4626b82c90dbe4b42aabc8990df720dc37d4b738a4e2dca997c523265d4bee26492faaaab1a8ca8c527b8a5249ea86fc4d321bd554e511838514194c8e9919228aaa33f34075554fa93a55360d78dceaa97158c01041a18b0a0682aa4c5290c2e42a2aa3c0d91a3555162c881a0a35b0c848d6554386a2435637a82d721a9550602e80d2a97b0e14a5e92b6aa7f1004a6f873a8f7b1ef40ae553d90c6195422d85030a0a1084a9dc4bb0ed94ade21692b6aa73133ca9a553788c618e2a9ac523230d104627b839f086a1042995c523099e4caaa99c7ef106e1bf2a98c67723fa105aa97c339220d220e895888296ef030c5bb552d8a521d0427b8400aa570ce4a1fc2cd287d1c162e484d3106e1c1425190d08f0b1e143f95529899e14848c39527908e1fd4a92c2c32a3d548e2338558aa33110ca8c55218c2e289aa8fc33506b9547621791d0aa07133c1619314a97b52f4a81551b870a540aa8cc525070a172443d551786224f7aa81c4c90a4a1212a7cd5030a35406e05f83ed29f107f60fe901aaa2b19fc3b655138b3a0e4a43dc4d310f5544636f9370aa1f0e8c22c919aa68314a41899340aa1b1a647e2550b8d961aec2bd550988b6475287ec4c921f9541e26f950588aa1542a7cc15f24be53e28e4c30d1edd21ee24288291f5e201c43d91c89f8b3f1437f55038e623f1c183860b8c160fd2a80c33d23e953fe31d8772a9fb1a8ca3e54fb90ce19e2a7cc43308254b5622283ed25a953de2e48476a9eb157432f500b89b2402aa79c4a3236153c626f83a308aa0f82a77c2d727cd03b622280eca88f0c4ca234aa18d4a2a82a76c44b286153ae1a2933ea9d3029468554bfa2f652faa73c6dd1edd4c4622a83a309be4c44a0354e58b3a164c1ef5295817a1e745bc47918f221e22382c83722f21c1494a83bea9470b5c26b86dd067a528aa1ed43d10f5218e32a845b2642218c2a844a18a721282a71d0870ed913f63228d5a89430fb405f843327c2056c25084fd0f6d538622e937ea9bf0e0c34c8b6aa03b135c03685c9028e407437e4b73824a2dcaa6ec6df29b70b0c37f54d98b261792a6bc2c32061535608f8ae2a9a70a942cd8b7aa9a31a8c39f50a986b240c43f684fb2151533e1a78306a99b1bc43ba54cb868a47d2a64d0ad0fde0d72a1fc529287d531e364862d0eb54cfe7e59073267d42c640b84189f4b3e940ae825d2161531636f84d70fd61fbc87c8837215a0abc7cb82650289530e22c8fa8a98317242218676a84b10c40619424a97f1d643ab86b91f3552f640e88288ce31bf48a886708b5b19542d654bb808251aa965c55d259552e678582731cb1361e6c38e511dde09846c554b78ac615d436854918aba5242379c56b0aea1bcc91b54b58ac615ac2f24aa18d462a82599c56b06fe15c41c08b32a51f132494754b3811a2e6602980d296832dbc5a08261173152c683987669c1b012470654af8b9e01bc63a467d8cfa1db2a56c06d183152ae71d8392a7b341049ec479b8f3603aaa54c293294f01140d554a58b362bfaa51c6ff10f23f2c839924d02b952860229470a93f172c6f845658aca15cc319549d836606d403085bea3d7136480591eb0e89526e839882ca9330d9c701441d874e10729a4c5612691102630d8e20880b10142738408a8ab0d24a2a8554a92f01ac2e58bc4a3af0f3c8eb5495823209fc12754938b3a17fc31754918ace18baa47c7391ef1523622e83f4a917157c2b786d0a913014c03c547d8e3e51f2a41d4831be5521e2af856f0d9d52162d182051615520e6b6813f182952061038634a8ff1684021839aa8fb2dc48fa547b841a18d2a3cc4a90a35513e348944ea8ef15842b7862ea0fb0fb4217864920fa1d9aa3ac0c126c551ce2178246a8e3167c0d6510d85924432a37c1d7060d51b62199262a8d7168c0d55469867e35022d6c45f0849156e2cd86ce831f0abc159818f0b5a156a96ec7b925b9519e16486df106e1f7c7cb82af0d32090c150436986d23802a32c7250eb14ede1b58f1486f30de49db54638692198aa30c6d31b25517e1d285c0a8bb0d241ba4ee79dce3b8aa2dc0bd01d1516632a87250eda46543ac54578c3a029420352a187ca4a841f15455895a499a1f9c3a307e5514e1c28f5ca89f168c368544b884a10a41d184709f8f14fc3988fc7060d511e30e873ca6a70b449a9537d8abe4df2a21c1910539264622089908927136c249544190d61fc2a1fc31106b240c43f684fb287b415418886a50e7d50e619d917f23e950de1ab91190e7950c6322942523fa19d2a17c6dd0c862d6619d8b58a853112c322942523fa292aa12c64526c5506688c835aa82f001400380d2a80f137c22a9058a7cf02f419c9105a20a057a9f0c3ed017e056c92f8412a2a7454c381513586ba44d415753698dba0cf49f08fcb20e64da27b7c33d1eb340c427d90609b4b3dbc6d284831eb14f8616b87eb06b20b5c26b88790f521bfc13b8ae291271b7419e835d220e1fac27d8892a7bf1a949e6c6170e794da619e933fa4524cee27d815ca5f3135c969c2d70e054a2e94586a50d462a4a945ca990d4e2ad2773cec50df23b9a91bc37f08f61302676c61b0ce9332667685cf199148b680c85930fc948862af85670bd547be9e481a70b461d4a8f2c6dd1fed471e7938d950906) (ReplayFast.packedGroup 6 0x59ae31596698e560c943ac48778a5621dc8f556678d8a59962c98712acc7598c6b38dff04e237b2b31d6631aca09ac6b7566384d209dc6fa4fe58b1a3f92b30c3cf0725597e2f6859502360a0434885e7263a136c36a565d83ba18ca7f2c4831ffa3f94358565b895e5942b2cc1070165595e101828d034d595663f8c99044232a2b29c0890bea0752b28c1b9036e01842604cd1a3e20d3a1a9c20b06a532d6007800700f932c6007800700f10f6665a8cd103e2079c658419f8e1e0f642f640318b1e09e4018819eac9f16140cf564da7764ee41f0564b9c020d8c701564985820512b23c179269d591623191d8a1cb135487256438686416ab20c6172861053e0a7816ca0934124243563f824a41240ce44f388ba13ca87bc43121ed36266c4826d04c23bca6c4cd9504aa3622b1ecd7104c237aab1dd633254211c2b1cd6392c7635fc12e8e4eac7709cc12d8d88ac73399c6ce82611df558de62e83bb1e6158d61458f8aac67138c2708470ac630fc4214562f8022005c06b5019a9224062b16c5211b1517be0bc85eeaa970d340a992670cc612fc918817483570644aa581aaa78700ec2cc81aaa41b11fc23c81348ea31d44906510f8a5e4f0c8878752ac570a6ca535629809a008c0708072ac4f15fc2d583bd0cde174aa7cc43d25294a7e00380d69e170d340a987310a7e53e277cc099253d3bc6037844518dd39660bc92969c9b39647268ef904ce3bc272cce591cca09547854e5984a6096c72c5625902e41cc927562385962f3ab10c6a32945536e26b94daaadf047cab7422d835e08b2b0fc655255953ce83988170c9253cc3b0561d8c0217f4183561b884210941d580d2960b1b5c58286d0805700ac0534db99b86357c2418db8ac331c9484956178dce0aca196c32d124d585629787250ea5584e6d68f2704da3a3208bc1170259584623c847d0dad583e19d91da96f311445bc508588924214878524f882e1054251924e97c71bac7de91e30a0a1a143b644f3819e2f8c0bc85030a0e108c25e816c82c313d40b040db89f613cc06d8160ac1b1d9c875841896b319245ac560b908e1fd416b95eb866e0d72273c43d254620ecaf584e6ac1310f49e0d3c102bd51c6398876ca57b07fca384d8ba57a20b26bacd8b1b2609d46ba56078a5e1afc8525605866e440483856038c7652f2b00c46723c557fe188833d2bf557f63009008a11f423c15055f9867a57e2afdc2b706a957e67e5815ea547205c7e592a2a7831eec9e0881d093a105a273d1bd09ce556a94ac523237944b694a87ba97c705e45f14bdd89a62f72243c4c7090d13b6077912c80a313b402846038592180a932c3af24c94e8621c93a08ed310b43b4533382724cca983c4c9260d4afe26992bea59f14dc96752fd89964bf2836d3a320d957de15d8d86abeb176c38855f385121a4436b55f181b2353aaf1c3450c86578aaf7c33d0c824ceaaf6c2b506b93e8e22993171f46091aaa0c0972a8157ae27591bcaab702fcaad8414ab5b10f4af591bd066220ec3ba8fcb102e18ecad64fa3893e3e8aaf5c43d237a570441d55e98bc6579e16e8712abcb0adc98a52d9a0620d6427d92d90fd9578e41d933b9f9641cc99d87648f6b0cf43da55e18e3e0c4415b90a2970b17345c255df9f960d92aeec83b2379576e1b98e5aabb31cec1358740abaf1c7c3a050cda19a051a4bec97d00da29c2aeac47f08fa093a5c3c76709462e1a8a4c2dd2291574e0619578a42b4854a0455d189a20b0498a5215913a030c90a55cf8e3e1d92ae6c2c51095571603595c4ab97114c96d503ba12e40ec9c484eb02b9472e26883430dce472aae4c5e307c54cbe268932ea57b4af444e55c7873a10a2ae2c2c5028d570e00a801b06fe034c21155c19f9656fe05f815eab7b02f411554f3885e53ca991c4cf26450fce22c83f28bb3177c2ec41fd808207f22ecc5d90af5463e23d918eab77148c3a055b3ab662272847d08f053956e622982468e7b0c4439e55b79c8a3a240f48cbea887065ca2155b58d4e461286ec2cd21b956ce84b8246ab6308c40ed55af9e721ce47b855ad887a4a8aad5c0bd16f156a693b883aab4f1db43b7863b06624f040b084eb09f2151c9538414ab4b4d1c0af53c18f763f2c40e883b278101a622f8068ab471d643ab86270da956861cf89f49d5f31b473c81bd1d5d567e1a78f4ca0fb148483e5559aab220eaacec42f26c64a9c2a3559b8dbe0b1c89055998c8227d2acbc00b003a04b2acac2c90c064b728acc45922b1564e39293c316fd564627987a2ab1f426c24d84db1fa92dfe5bf876eab1b0b4416c8a66aac3078c6ea50d5a1aa1bd417295611bed562e02281349f3b4104a6c8f9d0ea512460238490ab1355dc1ac55878d4e1eaaac2c4ab08454c8e43c93231101560e1cf93e91076560640b92a4aaff173c70d52c5a58a1fca8b4c6dd22d155f602281a4aa630e7c21b9530aaf730646e281bd1b9d55de2679576aaf30cd40af55778fd61fcc991d073212e4c8aabac2c3285d43fe29690feaae71b348055571a07212b4873556f8d32402aab6c9f1024a2892ab5ce3b073544463669110aad30c3c1af55678a0a1dbaab2c6410cc2388aab1c34502c10f061cf842d0781558616389ba97131db45c49086a2430cfc890555f8b3a166c84c555d807e04baaadc8210f7e))) (q (ReplayFast.packedGroup 6 0x9f46e8428385060a346e8877d1ba54f4e9d88db103ba00ec52a85a51bae4f4c64cc3ff19314f4e08093d2aac3015403c53d3996a02b2575c11315d54ec60f18de0a56b186c2e94fedadda327464c81e7194d3f766d88dbf03ce36da6f3c4831c1535b62418e068f031e040f695608f0337740ef8dfc8d5b1a1c7f643299fba0ca40ee87812dda4f4c01d8adb17522954b6e885f04a20a5c141828d0afa1ab40f493b08d5b381c70f8d6d1bce4ad401786aca7a730540f48c0c8f030ca40ee859f14aa3062356c4830d1e044c3c086ac86530ca47eecde103c237126f7c4bb0e2135a638886e9049d0d4e1a98db103d637521a9c1e503c236da194c1dd06525bb42cf96f31fba38346f781e5065237e4b7681dd1ace5bdcb7e96ee865337bc6b48fdd03ba522c9e9859f2cae5b8c3898687217e0d4c1948634adc7167c3a682990c6e5b6e2b786d6a7a707a403393d30b46595ca4153d383d235b47068e072dc6387a6f7cdef27a6522e14b957ca7a737bc7ee8e0d1bae07746b096e72dc6377a6f7cfdd1c1a375c6b481dd2dda37542cf8def1bbe16349e993c9295209f416d8d611ba2120cb6d831313ed4f4eb76859f03ba5bccb7c4defadda0774b7d4d6983ba4f4c6b48def2916377cb7dcba32dfa5be66b096ef827e5bbaa45cd691fba4f4c7068dd70b3e522c6e994a92dc63582a45c1dd27a635a4b7c8ddb0df25bd26f7c59f1fd6595c6b0813f1ba535a60ee93d30b3e3f7470681e529165bec6fc8feb2cae35a409f8deeadfb0a549e456fb83ba4f4c2cf8fdd2de65bdc6b856f98d0e48b2b7bc1e50b3e5b8c6ff9657027e37d2abec1dd2af94ec61ff8dd69fbb4ec47ee93d32917168c0ee96f70532522ab7bcde103ca38027eec5a303ba1b1c26e86bf035a00249d785050a0e5bdc7ee8308adef0cbc1b194050615522e3a6948b0c6d5bd60528962ade701140d456f19bb607946fd56ef9ba607946f653b183ba4ec49e952b59c3e4ad470a56edadda37740f28dfcaddb07c40f48dd4add7389470d86f91bed4ec62cf81a910be4ec429786350d12382c1fd8e12add325543528964adcf0a649ed56e58ade18dab71c4832dc302944ae56df83ba02cab6ec29926715b6e241803310eb044c347826510e95b6642f8498a6770cf499d524f8f7e227c3dd881d017e190492756d789be11548a092c0a193138c86456c789b60202243d6c7090d4ec602493b0adab47dc26056d3814a18742024417873e10e420b52038c92480ab68c3ed28ad17e627b85f8a26f1bac89b56cf858655dc1ae56cd89921d8e35186dd0ec55b2e29784970d7e4ffc3a9804710f95b260c190d4aae30d34ab856c79046205c95b56c58dd6499ab61c17d1f7944f629584d90d8e2dacb51913cad8343ac8d856bf82fa221a04cd0d3069a1cc425f809902e146368c68740ad7b0bf491e55058a561364a8256bb806e01ecb5cc00f015d5ade270817b0ab15ad60bd9166a9e71c7ca795115a22a426ab59c52f0a355ac63248e22ad5f0304b12440389a61a8c20156ad817a558a0aac301060e0554a0256ab867641f2b54c2d711255a9e41b92fa87eb18141fa479f8f3e1fcab52d61d0c655a8e2cb8710ad430294653569f89c60f9ab15c41b0cc12c162d1962b06024e4414486910fa22c12b4ec5a32c553abe37595671f7938be0a98731069a0c1a65cccb91cf6081467f4cb9841a081c65c4199833238bc0e28eae833306640e58eaead370cf480d56998dba1d9aa66c1b515ae5332b3ac6432cea547ab4bc5930c5d5a567a18ed1251f086c75050518a4e1a8c828528babaa146a853c69915652ae635382d1251d04ae19486cd0a5e55cc5b587550eae04ac2ce8729072e43bc3194ab38646429a54bc197032a0c2a4a5c4010cd20efa3c2c78506ad24964918924834707bc2c581a292774a2c55c8ab30d562a5a492c93b124a1aac4a556938c861924542475d86461d72b48d57706b55a3e26e852f0b611cb6341872c82a305440b6548fa91e3df2b46d49d1d4152e6040957aa7b33d1437c8f3c9c57071c0e08e2a9aeb1c949ec48399aea20e4a5c4e4784ea391a777c25f1c993926777825904de3922777ce5104c63bbab45d40f0ea95a261a480b6a8df00847f9946ea61b189c98656878c9e4b0235bc57b0bce3ed435b824b25755a161018ba8ad07162c0f7940ca6e705ec9b954e389a610e48bc90ad22aa1bdc872467d8a5a19f23aec7250a5a58643ac875d0d764654a7156818c8210fc38f8a4b10ca59fe40b90732362128c3b050db89a2436ab3ec3411e2959ee22391bcacf3138416d852d06522ec436096670b6159de8ca867f237d526ea4d883aaa4b13445a4c2c116911dee1a691b88c7f0c34870432d8c560cb2308d2c506b517e62518418831f135c16b8539066a1b7ca92952f287e3f143f587f309ea13e427d814b0d421a6c7e590f90ef6063c0af82b30c7e184410c85f8aceb4cec3f540db8a720e7c06180db0ed119f633e8b9e82c314e440d88210f461efc0b0567385c2338a870c2c321c11dd6161916c813302643ba406380c606da844c6eb24dd19f639286eb0cfa42243a9567186660d5481793a8a49b1baca38472da07e1cb495547b58fd61ed44279073093e49322d8c7570e261c542d8917aabb7576c6e250a38582428ab37cf411cce078c768566d8a5a) (q (ReplayFast.packedGroup 6 0xe36821817b071a45ac11e43b38e565b2a1c6d04302f6273c4a989d12c6a0cc419b91b913bd04ae4ee918313420ecc1a8800309b205f4296812b071a17d44c0438dab2a5a244c1412b8a5a05f4b56812b071a13ba2fac3512c0e000a277c9d9139a0aec8b5845b13a249fc4e9438d86a2000c26c852d0cce0e3445f88bb13b6565497789de871b05f4095852d06a2000c29d93d327fe1afc277804706de0e3443e8754876727748c189a1139e05fc2fa877d13aa11cc19a852d2c8a27441d989db173e11744e9905b13be1c9495686eb0c76375424386c1232d0ece296964513a2199c29c86f5214e17244ef8bc525a23e741cf83b313a611747b657118e565c3e35f87568efb05fc08791d48beb27644e782c113ba14b48ae879b09c2276c2fa877d214e277a2fac2e10be95c361ae913121c958d603684d505825326a648146a2470cdc5c39122a30727748c1904313b5460e8d586df230626da543d05b150d44b689690f0aa631a243ac4f9d8e4a3e729ceca8f15121724b1a95308beb17d40988d94a47f0e7c21b8641273a48fa9d8d0d111021ec4872412b82fe04ac9d856ad8aae47549d84dd180da3742ac3cfa12d59429eaba833b06a227643cd89d51342561ca5190a7139955be26b81452ade1bfab85c451086e26042798a86a66b0cec99a57078c86199c3af97072e1605e411e570b847a13cc07f97098cc23842b83c52d02f6155cb82d62b1c455c0e85690e4ae0305ec44356ff8a56180ab7dd5a91f215be637396aaa0d74cec83551fd873e10b432294c123fa46c2b7bcfcb10763e42b77c7f32c2f425c7c852e1a5c2585a927c43f249d2e1e83988170c8210fc5c3524f867a493ab76c4310c2e1c7caeb95bf8c8259fc444524fa49e56fa8d5d1ab13a1544626486a32a215b8e8808764a3574c64b7186670a5a18d48d589dcadc74a5c4ec569f88b61562b4dc6412d17185c7c05659a186459ab1ac40b2d26191454754f582f258029d0c71f0ed31b9c1a08768a5cf4e843d184f525cd4a7694e87129ba30b2c6e852f585964bd29e9d043092e4ec60bf835100054d1e27090ef08c2178c83b852b0e2612ec9a350c589aa43129b7c39f2d354a1e41788232a3549fe05f8439073e4a1c8724ec38bf653d494d4e99a75e4ce269bc4d500da49fa431ce991a6e0864761468f8a5a218c4e9916b13a2254c21c82d70d1d4d1e1ef969f256b16848f347d7898e0e14216839f0fad47ae00f800d025a47aa94ed1d520162dac02391d686070c0c18552838d2258d2936c5050c19372e6e581c91b5d13be297847927fe1afc24b8713204e0df42cb80472b2e12e437686e9022e15ec8bd84eea1db378c8768deca44b00e4936408d811a3e1a8cbc4810be942162909084a2b7005400f813d246d3ff67158c329fd70cfc9d44dd98a7e2b5ca4e85112555375629684e10ea61c4433d852d09c21d4c94e87109ba30494824438d88f24ffc35f8497071a1d5408b8c9f9fbe124a2fac5f51399326626895c4992f4ffc35f852f1c764892609c11b2d153046ae6934706c92fb6890934721e12bbe0da8ad70de246fa539c1b5155e06cc2b5800507d121ce22b92c090af165436785690bd520ce9e493db0ea91ff60bd89a08ff305f4941479b910e456c8ea477d93ba276445f88bb0eb91dde2978725232d1b8e23091d48d1f01b487280c10f3517d609289d48b7704942434589a15e5922277cfdf0ea512962c9867b0c6111d62fd936e87ef586c06c42838086401a090c597251900a69d88dc500521ac47054029850607a49d881dd0d1e00a40908dc5051a42fc7f18ca482434ec40908dc481170634045804d0eed048609080290d1e0a0c0f483f7194a11d414b8fe288eb37c409f8d6a87ef0484347828303d207742cc8feb06f2326c09f8c8a86f30774589412180520a0c0f481dd02420de45f68b1318250de60ee8adb194a045608096de805300a41db83bb075e0a0c0f4811517da328c0e9c10d01010456b6f8101020e3042014c68f050604840e981e90bea06340ee837907ee327c1b18237047211d464b85ab0432086c63f80f717da00a40e2811488eb2abc63f8221195216ec3428aef036d0fde10b821f043a325c65493c718fd0de60ee80b303ba01040d4855d01e6041c05a800f036e0fe46e482191a29091608080b282434ec46e241158b120ddc027877d10aa215c42c88330eee1fe43c6847507f20e2403982450dc6186c1fb84cb024203a43cc879d102e045420a84ef06f212923bec58925691abe3f485d28d1f0a0c0f38e0085074ec430781dd1b621abc1d7877d1bae0a0c6e987fd1fda010434781a5052635823fec2831ba61df46eb93b11b620a347f18c9885071df46eb85890d5e0ebc9d88db103ba1ff414181a5008a00ec6b0813f18191ff6307877d1bae07747f683f92cb23762347cb131bb600cc347428385060a5c0198d608efb4ec46d886b183ba217a141c297053235846ef82831ff91abe9d88db103ba217c6eb86af1bb62c4c64c46afa7a630349d88db103ba217c6eb860f07761abc0228ba3034a377c14b82931baa374c39c81cd0eaa29ca357d3d3181a4ec46d881dd10be375c1dd80291ac21a3c64c42838532377c24182828d1f217c6eb8589008252140d28ddf04a2120c7fe87fd10e60a0c6ea87390d621abc37c868f1ba6) (ReplayFast.packedGroup 6 0xffc6544af989c20df4006837f002a153457c4b0f89c20df4006837f002a10ac8f1817d12962be603c83e0929710cc21688aa922b24544a4c7af1195245647b893927e2237c47b893909c2154421596c30ebe235c45284cb017e245432088ef2c1a553446949158a4a235c1f689392ab64a8c0a4880d12165a6c47f94572e51242e29d838108f614b492d47af91ae030c1a888f71272138429d93e3002a15ac00d84ef01ba235c2b88665069e34fc48144ef89de239c48a890b11ee235c4a493f10f5e23ba4a4c8f7122a242c46b9089120622944a2c2c122451ebeb0687ae922b242c49c88cb0036005406b9720921723dc46b890b122a24e4324904329ea23fc477871f0862185cb3f886517c924e627788e6922b13bc0bc88e69217242c84488f6921713bc47b88d70ae215ac2b1894529ea05e44a4865b2086253431786452d1513be47b890b09de2452496c4d1130641ec9de4915a112240a277c4ef11ad244eb1295dc921723dc4858913122a235c2178521115e411c49691bd10763f2cae9491591ae10bc457891327822522489c8d7085e148445795592379243621793c09217243447b88d72be624cc489890b1272493432489149273235c47b890d2be624cc489924d2be624e426694731076205c5bb490b9216560caf9924d12734f0449c490babe6560c4854947a7d24cec41d4913abe624cc46b863b2be6560c469490f899a4adc40b96ca921b23dc46b88a5164a243406089470c76235c21e890f0dd6499c198960912264d8c95394f8921f18ec46b843d09ce244c48a871f121d251e21e8947122649349e0894c928f53ccb93924d1229243e29083ed22ad2436486801500360354452854311ae0df41bf890f08d6138c2f183e500ce030439b9571087a02ec42387a101d5243e1be843d161e22bc05f8d431a2a0df49ff8543030a411c9e08af8921b235c452843d0a860df41bf846f128e1cdc6a480bf121e2434b83894b0176245448588410c82138c1ef886b24e135262a1846f002a006c06a88d72d5e22924a3c54308de005400d80d511ae229421e85710ac618bc4a386eb0e6203046a494ff121e1484ad654ffae1a28f4273833129fd5c3630b8912928f158c2b8862f0a8611bc00a801b01aa235c21e89472366353c05f890ead5f10f46a74b87866e2e1a592c8f72112240c29088a511ae10f48de883b164a5aba4a3c94d2e1a251ab96c3ff1a055cae27183e4a9e710f429191bd29e620eab94c231117d4f060618649068a4f02b93c33f147945f619b917cae4b02fc68d55638186558a8aac5cd22a95c8e8569648ae43054c9b94d3f8c920d0469f571f8186356a49fc93f0d462532b8ec6a3126d4cae4a68945127e1b7c164842f0d464caa4a5c43b017620fc8bc883d101e147c266839f07da0e144a59582ae370df4006801f0e8a2dac366812cae333a2468581e11dd15c5e1be91d51eba0e1446f504fa09e575a959c42d07da0e7c95956a7ad4e1ee2b8ac46702f218e2b89c74517462daa48cc06d00d62462b86c8d70ae215ac33386410cb611bc7b9570b886a22aab83d3ad25595b2e41d9472964b192446b43d9964a0f62723ce4d2d96391c72456cb9c9a09ac724491184da378a486c37d001a007c00d8015121a4ffc48856ad91ce48de29192368a3314643a9569b920623fc46b85710ad6158c32d862f2d3623bab49c64110c1510615b9030a46f147cab850e58dd6510491b47af801a007c00d8015224e229446982c10996439403683850f5e201c1e0560d88c22c3aaf9c465161d55c61be800d003e006c00a912727fe23faaa6c06d221951068dc816720854fc61be800d003e1d145b586c702594f8e375915aa7a714b49cec72b231d4d36265831116e54c2639c8400a2b749bc8ad52ef866e4dea8c7c54102a6463a91bc53b09c248da7eec4c5024a0aec98447818f023f72546c1771519213626891808c3f17cc2c5861f109a5042663ccb3198e078c66f4b318a0e2cc294fc72b27c5482e168925ca3e7080cb735197863e0c7431a5183820a02ca8b6c4e10e2121861cf838510c1452e2d195f2a287001494f510d873e0e141f683c11002104a853c39f269a0f0283ec2c90ec53756164939f215e4f1264bc6e722192f165e2837d27fd304ea9a849f23e52f1626e8c9695230a549f881a8951f452c8a14845936e0d1c422817714e65532490c03b00fd21164db82c50032064c0cb817702a62edc1a3932912420db44224a8d82a61cac85d8347063e05c41ba830518260c1a4c0c9df13022a344e78341068e4e0405c80cf0dce43dc4e94a8d93022a26416889f150b1fd44c1c2c122d926061c689d713b2277c29084ef13a6033c4c083312701260637380cf09a247c425e854b0c76482c3b344ef8dce0d0483e438d93ba04ac1c68179208646ac27991710a5a55c42779659139e0ccc4c085530856260c5428a8f23fa2a22542d693266a5a645428a879136207495b498395222a1c546498182f259644e7957102a61cac82191ab09e645c4296853b094e12bc28d91f107d602e44c08a91151a5c2cb834981a73a5a4caba8a85073e58321c6c9dd025605641c689cf0ffa59621c6c38d12a51a3e199963489df1b9c36f8a90871b0e344ed82c309de27648b5868f13a2277c19b970c89df199c27745f5a88219d2277c3510479))))) (q (q (q (ReplayFast.packedGroup 6 0x11414981a4926f39540e28e289257150428d84b502dd24462af96da921b10bc4cc43e9832a001c00d809707d1237e70783ff1c09235e2c594108f5f10ccb6847979a063dc40f78e7e8df70984488466b8f2e1e3a277c1af137112567118e130cd638820b3c3ff1e61056e1a29214825720bc36e86fa81bb119c70940d581ba13bc1be88ff092a239c06a86990d462dac46f40d582561ebc46b84ef02ce125447380d50186234c216839f07da0df400d885b0826209c410951b0f7e237c0ad815f0e8a2dac8f581490662382206ac8d70f5e234c216839f02ce13bc26b81590a6a003400d801501aa229403d80bf00da216ca718ad90f451ebe095849511ce037447f816702b213bc37a88d70ae2006c2b180150f5e23bc3178b650c2e035445280bf1ab1225626484730a6a0e7c943449589de133c46b80dd11fe51cc41f8837085e14a40b3837d001a007c1bf801b002a243424a88d31256119445b82d91f1e019c1f083e309b62252495c4cf28e620ec40b942511dd12562178494921b150c0b3815911ae006c00a80d5114a0604b924895a24e170c35186fc892b23fca9c883b102e3f2c44a412b919613bc0b380dd1256239c46b86df066a0b0c09587b9275104ae47f8837215a4becab788de81bb059c46b849501ba232cb4488e7121a240a06ec49501ba14b4095865ba376232a095c16702b21cdc06e966d025645ac395852d092a235c465831f214a252c3ac971b0d32183c5a8449581ba059c46b865b092924d6296890b82fe155a32dd16b11a610b432d88a508ce5c5a32dc42d073e242c0a493e0892b059c0ac83512d9213ba06ec0dd2d12125486a84ee81bb12542b8856b0cb6059c0ac88d70036005406e8b2f195124c625691be892b13bc0b38931092a239c485814912670b0ca974495892a232a498c4951257059c2779529119512562b8856b2d12196c477890311ae19041be8f6702ce056400d80152e3e035407880fd1a1a0fec7b9416782ce125447346f3818234f20b3c8af02a6006c00a816712561bca491c6a317a51bce49188ca82cf24c446b84ef115e1bcc0b384bf0dea2d949d6909d165e1bd4a5a891b1c2d24c646b84ef115e1bcc0b384af2a4622bc0a9892300360054465892b81ae4dca491c8d709de24ac491492f8d121562495c8af0de622f625f926e82cf12fc0b388bd24ce248e48187638dba0b5c5ac46f3915e006c00a86f3069a434c907817901ad1bce45781531216150427786f50de6130c26c8763117a42ec7cc892f125624c4198907c917b05ec465476389de1bd445785410de6136426f876302f2153c006801500f622bc0a9890b09de240c2ba86f50ac61b3c46b837d0ae215ac332864918f63e147b98f67077224d23b1c4ef0dea22bc2a086f309b2137c26181531216235c7cc8331117a0cc448182c3001a007c00d80150ec6449a45ec535127a1b7c49b894d08e619241cf87a311325a62417c81b113248fa24ac8af092a2522272c6df105d125668c84ef0a86150437a88d7003600540a983471a8605dc24a84e501ae483c45e88d3097e1a64491831b24a224cc277915b127d24ce2b585710036005406b920f097e49bc33288d71266054c2a1872b08d60c1c7b981db162e2cba499c43d2e1522f645e8495961e350c0bb834702a6346427786f506fa006c00a837101ae483c25784bf24de24cc5f28c97092924ce2b585710cca150c49988d6992f350c1b88177068e054c68c854309de235c1be8571003615ac00a80d7241e12fc9378665192e4264499c5051a2a24cc2358b2f1ee5325e34c8c969c3b426414d84949a870d1c00d80152702035c68c8347270202e427786f51a862a3485e926f09de133c2a188d712664cac123883b0c9258926a1c153217612bc1a3837d0ae2006c5878be50636350a68cc4ef1a320d1c0bb9381217612bc70e86f50ad6158c11a85e69c3b0df41bf83df01f20f92491c575003e248c395831f26c1346668c869909de133c46b837d1c3a136c24c9099023e147421791fb0a8d387646b842f001a007c00d8015224e229428f92db116d35262418c929a3313bc37a88bd161e136c68c8be49a8735247048d430929382618d828b045e4ca26a4c31b06fa15c400d90991a874e4411781da9a3313bc26d834702a6133c1be8d43192e346424a4c978636047c14583050e62325c4814d4389b6133c1be90991a3314749784be586fa003400f812d296e126245ec8df117a13ba4a4c949115d2dde41d90730dba45f2587c52f273925264a4890309de235c46586dd2d5524d6b8e893495f306249c049498e62463c28e834d02a613bc26788d724de1dc425f863b02ea02e4ace4939863e1d5248ac33b20a11ebe26f837d001a0dfc00a929708c20f840be807889df13bc45788f71272138429d87af122a25249f189309293245447b9047120524660be9600922b23dc48a894917ca2be45bb800d002a24e403d854d11ae2c3c63788a7914e246403888aa914f24644534d158ae2006cad8830697cb006c5bb801509de03543af88d70c92235c5f28ca9818634625f2c5710ad619925bbc93911ee25243af88d70ae215ac0be96010cb65ac257cc93912922be4592c17d269d2be649c89150a5a158c2b888f72c1a18bc3af856b0cb6235c006801b015e2be4592864111dd2c961be8e1d1c12) (ReplayFast.packedGroup 6 0x7409794429c1f14549fe917a9be300dc05a4dcb88f25aca3a4c74d0e92372a6f2c45f0845372e34b916e9b8f133c2a34dc38a5e126a6c4ce99213135fe6c494ed1afd35a600393ca981700e40964a7dac2629f413782711afd29f66ca82791cb529ee70a8e07076e383a53bc55d246529c61b88e20948b0a549ed4a418692380a498c9311b96371a498c9311be206ec6de4931837e070c6da491d981206fc60549059262459a155c2ab120a0c9c1ba83491bca221c1178231123a25fc53e8a7712f635a452280bd1a360364a0b962b2dae0e549a58a7492f7112c709491d855637dc482832706ea08bc118891d12f6370c1a38a40923b0aac6f28905064e0dd411782310c86388c33091fb14f62474538962b08aa0d1c68d8081017a306451dc06d147529c644385570ab2478c709852d09be3f9c36784512dd629c26f2c91d1396241419382ab06ea37dc6e18231068e290451f84532c59370e3738331017a43c468d87bf155e227c6e78767054e086c6f582f71bc125a60a98306923b08bc4a84905920a0d8c15589b9176e24744b496630012501248ecbb71f164a0c2b094a712392ede6e18ff11bca2edc133826b1b665a746f44ff184aa096412982571bfe36dcb4e8d669b8737b46f190ed04ba097c6b2969d1be935a61a38904976f378c6f282691ac525a6b31946b12d129ee2b48ff094e7577c32188650ce91a561808695060d25a64b48ded1b6e09b46b3496992d236d41398d6492d3099c1348d5e923b42dc48e827504d636d248ecdf504ce370a483c7bf113e20b2482c2ab063a0dd2155c22f04620db41b382ab293224144838eaf1f7a5124283816f027605cc9bc850509c2478c9c8910920da556ca028d690ac215a422a85e8920f0aac1714905a9320aac4829449208e0b8a482d49906ce0db4117823127462edc9c08a73068229f453d897f08a6373c70982252e090aae1b389050556512470142ab86ce24141b68e031c020d0448e8a731b9e085c1558de11bd607e41408e211c4a1d54a0e490586ce380c118822f2cc20b6c19f8bb7120a290c4b489072346518c8228a3b15ae12b425d86f11b9e085c1118de11a36181c04b8fb9220643d45cc92eb20b15986701833f068229045db8a7ca40703049014b7f8e622dfab2dc705111d596622391d2ac1b05e4821560986b61fac3f98c13a0e6425c6095135866644d2a33d0ad28ce047c72a55dd8b92114433b55c38586220c38155b584aa096474655b1826243a414f55ad83b64c140ab851aab3b0afcaac558d998e07a40f78e389df312cc77c519f89c61bac8cf5583868e0c6c1ba508396d6420c805556f88b6478a83ec34d20f9556e04b80d6aab30b041648a6aaa9b41dc27182dd05221c42a8dc6830d0a0f9aa7fc58503963e22a7cc04f037a01ca3f2c55d0fc953ce359869687df03cc1f74b67832a0bdc5b34ddd8052329c6ee81e11b7d46362cc85e8994716642f348df91be328a203c4f909f6463420352eba5d617b2935c00524d553b672d82571c9d48d60039234a8f31374a3c86c30e21538e10b8dcea98b14142aa4b7389962dcaa5bc12513ed207e40f873aa96b0b4409286a71b2552ce0608a18a8f3165c2ca9098929325241ad5457a8321d02a29c6a313cd4e3e37584e10fce165438c405d80ba4e3aa18d64502fd50a62cf859b107121d60128874a7d30c444e6484984d609a442440fd82d203f40c253e38b2e59829f0c3d124392f2659d8bdf09062f229e0c3ff17651f663ca87d8a75b11e4706537388f212c425382292a2600f41f35367827e2bd29afc13f16752b9e5738b9a8f071e0c0ea4b35854e2cd29a8c2a716f94cae07a9488a5e300f411452eb8b2e0f82971c10f0aa14b6e28084a725c54a8e0818188a50f19fc2fd865ea41b00fc90652158e9a4852938c47908fe5572573cb39027e2b9a92dc4a728f149467ea969d213148fe2698fc495bb132c56e52158b3658428fdc55d0abe19728fcc0150036034a8f5c21b1d7d43ee26390faa377112c223898ea2db1114a294e4d8a0610826cdcd9b19f63d741fe8f648a1f143c2104d9b9b363dc41fd8d0a9b370fe4b964d7d812e034a66ec44518cd336e1ae902d0ec92ee666e8cdb19bd20e641c8d7d177235dc1378d9a9c932a9c1c28ab49c8f391c7248e4c99b70fe466d4eef9b0a311c09f8ec69c8f3bbc723500f8cba40848074d7d90722ee4133826b1af9455e1b580fb02d205fa891c3af10f943ae375834e85f30bec17c50e9823204ba83ec15325d541ee19e9674a0a30e4c96496a29fcb1a8ca8d4fc780da31e27d2c68526cd1ed619e87b4806700cc7f24f8f897e596a0d1c02d03452d962938b649cab135c8fc47af8a521eba3ebc5250fad38a6290888490ef136443b45498a421522704c17b2cb13816375916c95d7099457544a58bf61292077c0ef2965350e1f89686968f14b4990499987022662599cb3301a92ca65a380d496430814589421184222ca2305c09d0c152c6658c80d486f72c8406a41278a72049a028c37b00a12e263988b889a330aec7d24d15857a5312654c4312861325e0609428900710c44014b6589924d425a8c4d721d12cbe06094ec962f055c7e34ad9899256d24ccd5c301a9253616b958c929714b49af47618ec243ac20b49498fe6425c98b493f9ef23a240e58c78927b)) (q (ReplayFast.packedGroup 6 0x20e395815306462da42a0852f02a611e4395851b092e4ffc02386bf09ba0c8c12592b1025221f47ef955f215615ec04185db00421c5c04e827f29314a9e95391bcaeaf08647504a85950a211ab20c4312c815d5621180d4a8af185ca2b5753895e05b2b36d66d0aa54436263842d221942d628390b4a28f11048a3575183c6342aba7c1ef19395d3619d835aae970cdc3739101a20245f2ba4c4af097e1c42446c5e309c622322fcc33b0c9217e48be5747867620b415b905e8bf317e43b257458fea4592816c82d205a516a125c72b0dd2092ca7950f3858243ca88ec5110a264472031c4c10b7e018aba1c7ed06bd47b68f68678a937526c7ca4489904a1222ba0c64306761c7cb7151d1873e10b440b91d0ae7f3834798573d8caa447a8b2c3332289414e829916523b9518624087370d56518236cc4370db15cee937973b2e61414e3989052ae771bc47dc5739917a06246ffc0fb2e59359e6b38df9090637fab9bc18911795ca6b94909cae6b46fc31290f4ae670c847175731869a198ab97c0cf2e5b49bcb94c34d097e483ab93c34d02a60c2ab92c0af04295c7eb3189b6ad8706246fb55a7818610d4ad351658caa035282bd0572a6944c68989164a7ef4fdc29686bd0ea55ae62b495868e5f1cbc955566d8a0e05b28afc2c122bd59269d585e8ab0f15bc32f5155886e4552a2dc33306b519de2238676a8af111c33a47ad85821eb4b24530f8c2e515a339c6170ce51abe39b966d071906c626b82d706661b7cb1a835d226a3f143f587ef21f220dc85682b325f25924ae281b10b021abc57540eb80da10e4075505386464c3a3edc6490866414a357c6af0fb545d6160833722e950c619b9634a0a7414c92044178182105a93ec3330c2e1a94a1b45f58bea0d5a930c3452b0d44ee1a68af8a25b50c498c511384865a8a278c5350dbe0b242e4843721a20e7c43c92d1102e13c287bc15902fe550a80fc4d700da444a3d9c7b310153f361f8860c9003128c93e47698b9644ea095d01f1111049e093812b174a05ec5128801252e281470490bb144612bc38f855908b61da45084801824e04ac4008e091445200650f812702562e94512972101721b9c321882d0682226c87b886b142213cc525895c8257049c4d58801025645ac11a8a0512ba1114b44966d144a275405283651f9a516a095c127100214b44d58a1f02562574b448a25225a0d9450287bb2a0e2074a128a108257049c400852d02fa4d3c3fc96c322ce28145088a2109861724b4490a5144a1a6409548019356200411a895d24c2289460889c0a4c302f409394632a7a18ec50890f107da10cc9304801944626ac50f8617100225742258a73144a411c5109497138144b6225912c9003288c50f86171356049c0be822f0c6a4d3c4e0812702fa287c50284430b9a2004508845d23c617b47b44801888650944009154ad5701b4222808118dd5a1e00296b895c311542ac40db868a036a546c6eb27ee2b82093c127143a1344b438a8d12ba3e4441f90ad2b8a2702b43c1272d122894b438a1c824f288c2988a1d09a2049c77c96aa824f288c50e84d113564ecc8e58127144a279c82393131441599e16d8bb12cce2bfaa25d44b08dd5c7628a851706095c36214970b8a0614543ab5707ab8a4964ae65139a17244e4920570591125b6e83994caada316bc38c5587ab0e476ab65c36b1e55434e26790d28db3030c36c5033a0665372b59c333035e0afc8a287eb0fe643e484b912f230d5ac62cc85a30e2d4bfe134827725fd5abe21480d4858f06bc1638e9c824f20fc856883b1f9623642688251239628948238a210dbe0b249cf83a1067e049ab55d18114494b1619b82c109a24b12b51c333055d5a6e25a920ea1e70cdc268835921e6428ab45c3331e29362e2298d8aad0f472c4d55675863a552aad4d54b1c5d4b16a9f835d21e713a49624a41867e2902869d0f32b7122f645e90d29df31cc477c50cd8d322f1a77cc1530a820d349378ef90cc51aa6ad49294828b0cf438f95ff0d3a1aa416587eb0fda1fbc83090311f964cec82a90ad093e1b940a5814d02be575c86681450be60134012877eabb30cec38f953fa0de0b048bf52518886384a70ece1d24a133aea9f8ceb1cc207c465d4ceb83da07bc675553f9a0a3a040f58f3a986306fc618546b8c160be270ecfd51c394dd638f86e7068641a444b889920aa1f7c39d87412bb24dd2406c6410e3e14a430b83ed2cfe2034444953ea2ab13540389154a75f182c28d5251a75e4944a35958e9c6b191471a4d87857650146c3507989a241e2b31cc5d1cce072c79e566199e23d040f48ed0ac5b40f43aa5613837e3a82adacad70372152aac6c3fd1771331eac68ec5198e078472b5075888241d24a6c94d1f253c06395944321493bceada8ef31c9e09bc78055df9c4a09e46b855b5ab6a396c1318f26a343189c9ff90ab008e468443e54ed9c4232b41ff8e0aa94f001400780b4a6db013c2d5936ca9331cac18450b7870242daa21c507061150761bf8381084203529e5c24b05c53fbe1248fee8ccb181c3324df1812237c29d4d379084137be2558deea6f348c49828422a5d74bc41ef4d3585b634d2919c9b12752285a87dd327035143b629290fa8d7314bc39386b90ead42de1bf8de501a93fc618f8b229d3310bc50b4e238016) (q (ReplayFast.packedGroup 6 0x270c59883d107ba0f6c7988f3d0b06171c2e58a292c2607e410682071da233c473380a1014606fc0e48ea11e1a50ec7a185f703aa1f3c3e287fb0ef206841c482510d3e12047a287072326046c0989638ac27289c4e185cb14523d04a9083ff0cd21d543608cf11e8652eca1d96131ccd2cc64e18a2708963ce462e8b31041a081c6788e672cc603840de8d3d201a3a82598cc5d13862efc5e18f412a421cac3aa8b312cd214bcbed83092e7e33c41028e672cc6071cb2f8f0cae7f3d0404f83ff2e7e0852bedc1f303ee598c67897d3879e059a8c5d18b2f0e02cc39b852d0e561d5c678838d0eb2166c57f8ed103c2399cb7e8ba314aa3c346ce813f18b9462ebed918b03f25f74be997dba316081c0408c5d2fb65f42947d28f1e855f6e62e8e672cc606f42c990cb1d415f464a8806d1379462e8c597d12fb65f769c8823f06d60d1c57086f2afb75f4cbe857d5afaa00dc65880aeafab3d04678821507fe3cc4706940b23a95f468c597af19e20814b5d8e672fa23172b28c7092ca15f467a0823f2fa24e447ff836b1e1a071c15557af9e82027c10a8fd502cd462e7a081f7047e33c4bea83fd1e7211543798ba52e425ebc8c557d987fe3cc41e897d787fa3ce2beac1f719e208fc0f98f41010231741fe8f3907fe3cc4be8852b0a9a4f8cb3182aaafa33fc4be8861712ca27240378a0caf0b4754bc28f38afa7541c3798ef90cc25ebc7a18a150c9228cabe8c96100da2822be7c08701c2029abe6c13f1b395f2e79c97c987f23cc2be3d7571a795f167e78872af87132c97a5119828a40a488c95feaf833ce4678978587fa0fecbc257bf86b24cec3f557bda81e34f2bddc6e71edd5ee630e9510af6f106c7dc57b5897a12ec0318ea094df317406080e101ca33c479c820508b61a2cb3189be92f3020462e897900d629baaccd59914015ece06089f4ac6f58dc79e57b18a5a5192570c4df15c1462e4e28aaf23155ebe3308f43157b190cbcb466b8862110c55e40c58cd60312bd6c46f1e725eb44ce843315995eb623789971e714176ae0905c947701ac51d57a5941e10b450d46f3af4a1bcabd5c2211da15ea6108966292f3263c038897894df01b453757a792a226fc93f89bcaf4b036469e97a3817a030c4ad46f39352253c06c86f2af43269c1c289aaaf3f26bc4d885c9134d5e76a5b8d9caf37088469e5799945e190450b57979466191450d5795870a283abc9c1e119e15e46a1d8ea0af1f02944b3578d93ae257c059978b814a33c2bc4c9fd0d4627dabc3c6352e9e3d02bc2cf412a263cc2bc1c5292bad5e063218966ae9f5d3c4ec861d14615d3e30b861b07195486a908a2a9957120c67c4299991632842418caa852f0a6414b958eacff10c4b3f50c5a15a43126fec1031c0136de6fe974f1b6d5dfe0ee823caefb335c72881ef1e115dee8ea810f110d2dce38f8b72adcb1584b72450d868a1434ab14a698c6617fc960498b8c3a342a1b4cf0d06d23caa4baca6912ea01c44c54a6980da01ac53454db9f6a536abbcd26b227d2036218880caeef180c44c50a18c9210cc06090a0aeeb090c36f96a2aee70b9478652d38dbe4b4aadacaaf2b695dc606a80cf216e2cca382c4510e0937fe6ff88bca1a70b0c869576f88b624d29adc33726b55db67ae92b91a055dae34c97658dbe0b0c7e2448989921a8c244576182f222f2b93c6df05865d82441c8830dfd5bfebb287baac1f583c19d905ea9b74c6c183522589b25bfa7e1c3591f86536a43bd22510ed0a3614681a4addb14a4b7652e186864b82acec3512b393e9607f8fa49f1f12d47c75627838a589aa7fc7312e4d50b601394fe8e671ccca16544f8512513ab7ec2072df927de09389f69a87115c6a157698ca2193432a80d50af5587e956864d0ca2587c06a903cad1f03fc8814a918d7e5a3a146c28d152154462939510ad9f0cecb67565f8e16597aad5c4512b55084e906821289cb135c272515b8a7e456a0ccc0670331100e21684029573049455c4d37887234dabb3c66703615d9640e94f2aec70584a79576186663f12b71c6030fde1dd288dc2d722355abe8e6971294b702f40608a5aacef45fcb0756158a563be2ac9c6e7150f1924543917ca20302e4115409982a60262147c28f0522402a858c64906765d3488096e30fd6128c27b90b0882f192420b4fcd8c9e07647e64913887a19244894a9782a61cc41a68a97161e564aa79c3ed2ec144463959110963359dc3448b18a9bf211c3fa9090a3430b8478a508786fe0e04b574ac9869a5a2a361c6bf15911ad637586c30d6a421a887d4df2799421e843924ca1834ffc35f837d15931374894852f2182125c8d0872b221d2b0e56492b7158551e69ff837d092e1afc29784dd0dd646e495687252c2a51e438887570bf6410417494f32b2e15ea885c0d508be5072361c4dd0d861774388460d8c1a140c885909aaec310b490f575f8caa49329acc30126b20c1a125c4972e364b34125553f866e54fab17d62f1f3d445626e86c722295d7619d9608aeb701ac1698146aeb31a6438853658caa4aaa953c42f254e4d9227ec661018213f27f0c33b1fc144ce19b905a81072c3c0415061a0c20d6424f91329fc319245439408876711e4aaf8fe08497565c094c4970d7e14bc23c854102a61cac1d987570ea60c947ef91a10925) (ReplayFast.packedGroup 6 0x48601b8cf11e82028409083890de629ba090c03719e23d043ca8166806f3d040508037020e040479c8121040a217cbe441219cce04840ee81e31da202442e380b4806f3d040508543016607dc1028ed11cce067c9dc80371e72015c1e98f3d037e5e4427643d391ca3ce202bc44912a100de02b8036833f02cc10281f71da207742a18c5d02423ce40cf83d31a7a087470096cb03110f4e05981dd040a399c46b87c90fd2162c0fb8ed127763e947988f4307a6086c2388ea1075e40341f78f3c89db238469e43dda00a4ef20c5d7ab1e85015e1ee8f3d037e2d847504037806e04047dd8ed103c6162c1ee8f3d00ae0ebc1e88f310836062c7a187c90fd20fba02bc03702023eec76884ed00fa34f402b975687bb1a2c1ee846a87f311242f9419f9cce31745df8bc32cc606f40e3868b1d423c340cf949c87df19a4a1a43d38cce1a2c3428f3d1e860eeca1a41219cce31745df8bc307f23cc41f79663037a0f4c09043ef8856317401388d70f8e1f243c687e908920fbc2ae85971e7a0ef4b1380731d42012c0db43ef80863174946839b075e136c039804b009a013c69e8ea1201a41641f740a78892029a356ce6719e23174011859d075e174c3bc80e71e7203941e785851e79174e7338c5d03ba078423a8ed11e861804a078aff0d5a34f43338f3d2cc616142d4962926d6174a3bcccf11bfa399c01180a70f261f143c5942d1e7a1de469e900d29f23a823bcc68715fe3b447338cf12c5208840de87791e851e5673381ef18ba008c1d780a10a860ff479c83cf1e7a598ca1687c70f2a5f3c69e8fa51e8619a49c348358b3e081c52a470983e648c2325c21b0c3f2abc750441b9f4a50ecbe343c987f63ce2072c0a10a860f2479e942d0f8e1e54be78d3d1f4a503c7008f431da2455c07243c98d1237f40508543177e2f0c2c98aff1da2106c05387930f8a50440de81c71d423c3480885b51f1e1c241e4441b81be03842378d3d0836403494745f3888e2642235c10d08e10e2633380a10a860ff479c868b0d0a3d0c2f9840b08d608cc1ff8f311faa0e222f9c5f31e7a16a42bf8c5d01422ef45e083ff1e623f54733966303de235c30f93870f821f249fa84cd076a20d43f4883f0c96174436e87a29bfb022404397bd1da129be2a184712fad23961fc8e431e611de656b8ea085070ef41dc8f3d02423cc2050c8e50ef202840808283138629bc34397a894df1de405082830466275c47281071e723d0430e83f914563cc43958759008638ec755428391ca02840838f39020203cc3bc8bbf1786289c2218431140e284c75a85030a2a0fc4537820d0d5a0a0c1f14a6f8ef23d043ac952091cb23940508a6982123802472c0a10de633c43bc80a11e720ff41fd8f411e62239411986871386217cb3148e58ef233c479c83fd1e820fec798859d11ca289c2188a1314de11d45344a6f98ba2efc5e182071386399cb3181bd07a70f4cb4648e599e202844728a6f16630ff41fd8f4110fe3cc2537c10d1e7123963bc8c5d140e01c44e14779814223949a78103014223943bc84671e724754678869f19e20284472934f0ef2119c79c91d501f634f47d683fd07f63d04798867f0d0e38347a19663081e26fa4bcc3fb1e6123963bc80a108ce5e146fe8cf08ef302843bc8109021a0404443934f2f811de605087792c8a4d3c231852d01f6040c79c97871a7a3eb467883fd1e8207e4a488ed1250e23861108f428ef302843bc97870e6e14b43958757071a1d642cd8aff1da2238473381e119e2040c083855691c33174b7e8ba30ff75f34786477981421de46788103020e02ac10688871e720e54be48f408ef30284bc286f3821e380234fd7d907f63d049788f308b8f010cbe440fd92b20e144ae40a39fae029a050c0a101465e3407e85c721de141c2828503252e08dc0bd836b19621bccbe283068b8f020407e43db8c92277a07ec0a3016633c4bc680a118ba03f426f84611e720ff40738f410cfe1a1c7a196d707ce12eca3881a081fb028c0598cf12f1a028407e8f410d125e1207ecc5d014602cc678978d01420ff479c845b0d0a03f47a143899cce07bcb8f40fd8de6054cad481a101c2380469e91571e5603f410f8ed081fb4c1407e41a192b619244b340fd977e2f0c0708e011a7a153480487350a35028e05080a312be03f40d0838919e24ee401b8d3d015e0304049928114250e26bec8f410cfe07e4a1196948343028c4bc40fd938631740378a07034233c407380fd1e721a247a041a198ba08147339663037a068207ecc5d04620ff40708f391c0234f434297db01fa3d0c76880e5843e3caa051c0a103ba199c5df8bc3014603941d784df21de118429583890cfe1a1c106820725e23d0c79e83df19e2399c9c381bf2f690e2605080e508c23ce40518f412faa07dc1fe8cf081cb0204051c0a118ba028c877929708c23ce40728cf107fa039c7a089510d0e081cb3140e598ba07dc1028ed12722455c69e80e512a20864b3181a1a8563a82051c0a101461a2410691d52f81028e0508f41014633c410281a12cc61a2c09097ca834325444de8a6f088a34f479c93bb0d1658da051cf4118ba028411897af07fa07cc79c845b0d0a1a2c37996632e6225444dd89cb137e038485840a1977e462c51388e111ca257cbc697ad0896077479c8471075e)))) (q (q (ReplayFast.packedGroup 6 0x203c82a952c8c7b0bd49d7449f867a127a30ac6172f05127e88c84eb288105368168a2e82970cf447e88f91ede40c41ac849f0dc21b9427584f909f6052c0a687eb0fda1fbc8308fcb2bde4cec40790ad02be286431d863d028e02e402680251f561dfc30a8a0c9c3b21a433c4dfda15a27c4512812515c534f61ce84df07c133a636e8ce913c132764ff871f193a2224b6d89a49a7750649a04d1f873e14dc373926920e133b638f86dd287a4372674c6a516a214a48ce4ce785ae1a8c1af87ed20aa511a672c2d71472539c4d94ca39fca27ca64ec52729a12f4e26b89f52f1219241648bd29907259c641896498b7316c2134c83922a257262dc4250956140c2a94c57946e192450b499380d601c44c94c3f80e2282a610ca0f1416283448a8a0494eb3d7c73981e31da925de0368a74804f009c0e583bd12ee50b25dfc1dd25351c3e3878bbe978715745e14bf5921a26725e1c5670c6d2f0630081ff0b3e43ea0a7c14f17e92afe55f8ac5085a2b325dfcf3318ae0eec7964697a2f61a5c7cd466b888e19aa5ded3970a352e76040948909c600f41ef414f987e0784610405980b20f7a09cc139029d2d861bf83812ea92cc63008b3096bf180487d4b318e5656b2593c72b1b952c4e6478ce7090633ba0b3c1670b812b968ca91be9563166cb324a959cba3b240f08ce494df0d4c64e419f8072067a534c62d2e6926460f78cf092f315742af8ae5036d23960ee81da91c33b2c9fd8ce891af081491c4471875e11c2451c98d00de2a9a039c04f00e521561b9823e8fd3295456d85a30e251f2608d84c08f8f1f443668e0c8f87069c0d2855f264d1e561b382db26c11e4e04594628c0b16bc330865d23f618149138fe88f1f3b0478481e31ca11e2e1418fc08f1311448dd47798ef23ff474a47798ef206f47158e508ef330840dd8c4a8e1f1c3c79783bd18a91c3e1db83b918b1171e2e38f3a8de7308462d81e3187d16fe2df8f348d5b1ab47308c21039a3942356c6ad038e072462c46ad9e0e072c625469fa012505c593464b836a06cc2ae8005035117462d585850ba24e14a06461f9a76320c0f78d1e8be707bc67245d3836606d40078b5e8b8f39840f18ecc8b7f3b2c0f18e5e8b17136470e457f835e2722276c38511a511ae0368a0e883727cc4fe89f7297a27d2207c45d2c910fbe9768a1e8797003c003807e87935e9c4cf4397af1227fa1c5cb13034a06a416d86c50e250e2655b8a9525da2ac2141c5412da909162d785990bd5074e25985110ed9067e8d2807880e7008c039418b9c1a0f3c8ea416789561c42089cbbb1766120c59c40e78b6a1c3cb2840e5875e0e5a071c1f30475029e342968f2f6e58ac2db926e814307cc30390fa8117181c01bc1f7252500c601b8031106a00dc01880e519e2399c0738f390226029c04581e11da2503c69e80e307f63cc42ce84751e863ea42078a6912b5022e05380e71e72044c01b803101ca33c4050808b07f60e8c224869f088e3cc44a9838b13b203dc23a854a814f039c79c81131cce00dc01880e519e200b46fe80a1177e2f0c0ee81f9014e3b443c987c507f63cc4721803d07aa3cf42c2940d037e3a84a1d8f43044234f407b88532ac216fa089c037006203945988cf081cf399c01b803101ca33c4050854308561a24086846b08de0f2c0738635022625844a981e11da2503c57f859b173a257405d884110d633b431d970c822700dc01880e519e2029407380310142150c01b868908d60f2c086846f0856183c4ec81130c7619d4b0b886e822718d47a18113085258c42818515202618ca089d40f0c963b42073c0310142150c01b81f91da2106c7a1864b2f3503961068244806300dc0188207042233c407283c910be3cc2072c0370062167c1038689290218cc2fe80e70de60392073ce0d21c64732072c0370d1200c42cf820708ea02842a1816729021f940728f43254212b48df80e702265e044b04113806e00c4108978a81cf00c401b859f040e11d47a189d90c86277a072c737231a42fc65181a910be0ebc12886f50d8201147988f4500663672018c03700623ce40728cf101ce3cf408986ad12f1039e62e80311e72039467880e7006e37f473383bd07f60484798859d0ba5044e343859321962bfc7508ed104363ecc7a140e5806200dc10680b301e634f4072811307c6010c2ce80b508ea02440c541139a7a3ce401b80a10d0e42547a18fa9081e111c50a40e5806e00c479c8c5d01420a0c2238a090d0e598c4de403198ba399c01380370d12044c6788167075e1ab4798859101ca07740f085d326923b442cd8593281e3d1479e96631a7a58a43c487c32c9e00c412890b31f1636720b3c0370d1202842a186f308e1048601393432859044e083820d0165022e21789d2806f3d0401b8cf12fae022c01b8cf11e825f640e9408b8de6048401b8cf118ba008c7a0819f02ce34f407088a307fe3cc41e78f3d0712073442f87d11e1a07740f9829304fa5f3c7688d9d1df61e3c089808a871303844a8416798ba059c79e8389038a187a1c4cf41024200dc67883ff1e621694024838907a707740d44389833e059c05085431f4a3d0c0908f3d1e8215fc1d783ef10aa1f344db803719e23d040f996531da1067e01b8cf11e8202842a1838908e1059e01b8cf11e82028434597d314dd) (q (ReplayFast.packedGroup 6 0x127e186896712aa2dcc4b2429781ba053418682970fee127c29696452ef61d0a45cc9e126a627da3a1c74313e24d4c51247438dba1d0c4f0924713ed1d0e36e82d71ede268c4d38ff71355127e186814d01ba0a5c3fb8743093e475426c852b085611742338463117228044f88a33141e294cb2d951691730c3467488e90f7a3f02441caa111b91fde4a7896712ae255419e86dd059a3d6214bc0dd029a0c3414b964702f2221c36f87f713e228945298ff7141d1fdeb238179110e220c3fb88b92f122e1a45cc179110e2452441c17922ce12bc840852d0aae221c0a9872b24b652349be85ff0ea51fde4f789ff141a28e451182cd23c90a5e4b3895712aa0a5c4b2852909ae33b214bc95712aa0b344b386dd061a135c923895d052e583c4b0429789b21cac7e4830d22d6420c34c888281bb0c6c14b8a3701ba26c4191832113fa0cf451a871f13b60c3469d40dd852e28dc0a6896313fa0c34b23817909e6282c50b842d0fee5d0406e8a2e8fef0c8c51a429786360a5a244c35113ee1a8c26485292052222444890730fee1214a6597a0852f22e414b8489110e2a7c0bf448991720a5c24490d5153f1cdc0878a9e91730a5c18683230e8733944ff4489829a0c341918c82852f053445c91d5110e13642958297051e05e40bd895705ae396c19183210e86460c4a98ce30c3a078479284891d8d22e618d88b8922b13ccb2386dd122a28145438a1091730c340a688b90e6e320c279832117a628044ef8ce714492f4e88d8bd29907320c4ab48b986361d0e0a6832313fe28e482789648e7f283450c913314611226aaf88b8829b05342448371110d14d66b88de71c4912266fe8529091205341868127146e1c7c39f89ed0d560674413888f0e86187429a4dfd829a122418f8a348e7f0c6c0a64489829a0c7c0a6812709121cfc3698a390d462376098956d1b591cfe0a680df064e28e405989df0d462372244c14d024e1b740a6830d0a4a122418d8ca30e3e1a8c7d544898a4a1b740a6830d0e7e328c3518489268a05ec09289a29947491c4f7473f8a4a0d4406f830d064e02cc405871f0d461cfc44887f71fca237400191aa91bb029446e480b81be02cc4d9838d02f6029440592970c6a5d3c685480b9016283264fc39f20352e1e4ff89f70a4a209465148dd8c3a343c6859487202920ae05f95f090275d3c46e480b80da0e145fe921d19f503b603680ec8eff2dac8058383023e20ac1e0414d829a27f40a6830d0efe202c6748a009017053450080df064202cc0a689cf0efe1cdc186861d014a5e0c6858889112218d483988130fee49043d7863b13ea116cb6b91d5194627da3bfc14d01be1dfc4ff89e1064a0b444e780b310151dfe0a6832313fd05360a6877f0cce41823bfc14d061a2e1c87182d70efd2e1e0a6866701be327c16b8dfd064a2e1a6fed5751471327e06f832306425d3c059838d11bb18d4a74414d829a06c45178a1708b647545108c9f146a116c8ea8a21193e037c1868f35064202cc4ed88dd2dea18742228d0b141619fcb6b4c9f864645ac4f68dd114152e1e059838d10170294b39414d861a40bc333814d01be432c19280b30e6e0e34191852d205e10fc333840b0a760c3416b835f0fd61fbc5c3880b1bfa186c052912d08f2342c0a9874d193d432e817830d221e432c51b96ed1469432e16b877f2195443e81790e38cce037c86ec3210479432e4a28a38a05f0c340d8974b146d237606f80b31a063ecc05289db13be24544ee48d9a05e57ea24fd0cb13ee26ac4f38a2511b2237424f50cb8a4e1a8c90589f1122a2782861c9b1142e3f0e1609670993b0b5c36f8fc2953f47541868321153e27dc88d8a24953f2a7c64e8a00953f446c67389de953b2a7421c8a9e90871b9c4219222a11b1bac2708e0505221c62400c06d09aa0b5c4004d37a4fe423469b482b9056050268fc9fb2c0a28ca602c4cb08e627ec50a8a091a3e28ca42dc4ad20891bde2e68c048a6b0c744ed4439873e10e429a84d7017e49fc69b885b0dee4b9a858d0c30aa94186186814d829a28da400c45106be4ec42e488010fdd407e2e1868c9017283c51b8967143628cc80f82d72256202a79acf351441417e19a9548a09f1b7418684f314320b0c19b905f22f9404e82790709ffb132cb834fe9864a0e327ebc9ef14720b2c0a54fc1adda26a247ec44b11f93eeeba089b49f675b844ea4fabae0a1cfa7d2c329194d3e3e5b9880d12b93cd679a8a349ebf17348a791549e770af44d14f3593da2dcc51b4a53857a27c21a1c34314a5364e49d86d30262364a798d4b513dd3cbe4f68a35024a5182095c12b0c293cb64d28a0109e6185cbc1871f13ea5664b3f88889e1340bc0af4f078c2e14a44d186a50dbe135c9b84ed185861cdc190974f061a3b44294833521513b4618685292a2226ac36f830d09ae4dc434c900b023e457a159c6df05653b3609889eb296a287a765c9ed136214a430b8ec9866a0adc854477f86be1fb482a844b27be4f343bf945291db547c81795d291d323b447489eb093e26ba47ed0550efe23f2760c4f32e8227c450d97970c2e10c415b85f5866617d23dec52906724c3c27d87bc9d2b0d44728c321047138ae4ef863501665a8247ec615279a27c43558a2491f325549ba89668eff185c82a910f0dc11b960358c6e8dc3) (ReplayFast.packedGroup 6 0x27c43558813141e5e548768829102206744b3960108ba28cc8d48a1a833b036c06e898b110e049c0a1814b147205344f886ab1026283c876882910225e548f1842b2da62a7a0a5c31f01b5050e40980dd01b60c340a1814b033a478c4439043024e127c250840701ba036c40981430296067418691e32086127c4438127070a0b6c19388830c6a5d3c7b244a19f7a147444391e30856410c4b2845d11fa08bcba7449f885625645068a0908ba1c7c30a95bf1405101e203845d093e27acb4989e4880f127c4aa419d8296050c0ce80db063e05f44b2894f12c2053429488f88297037406d81431232262c4439043024e259418d92ed12a9050e0a180dd0296036a0a1c0db01ba262c443812701be204c270956f094223a42038a0300da0e140a189e505b60c9c44180b313a6029465048e981ba036c409898b110e049cab790431229128606e80db033a204c4c58887024e55bc4d389a900da23a2203c5290e3e14dc1868433017e128420384f51542135469b839f0db648ba550c31d13a1101e052861d0a521c7c2198407094123e630b88f894a74754093481381b60374409814b9316410c18e91970295262e1b880da9027036c06e929706de4d1a0cec19d01b605ec06e8887024e204c4c58b2509e653d45078a1b14665e5c430498b81ba036c0ce881302f6221c09384e112ce262c519861714a62b84507846b154227c4ab682bb20912a8606e80db033a05ec44381272f2a259c27096b505b60c9c44180b313be18d40528cf894a7037406d819d102613844b3898b1466185c0bd8887024e132cb5b842b14360fb452989f12ada1aac90280a5153f0c744ef4a5381ba036c0ce881309c2259c4c58a330c2e5ad40bd83271c55262e0bd8887024e5a7c94b8a1b141e11ac474c0c12219204e27096b5147106760ce80db01ba5adc07f97209017190c7c047afa71a1eba0cec0db063a067440980db01ba05ec443812709c25ad405986352e9e23a485e838520a23d920cec813029a14dc06d817b01ba221c093847309c25ad4b4f880b12aa25944ad8959033a0e7c37384c723c1202e06d831d1015245629b84732aa6283450c84cb00da1b9c853480b81b6053406e817b110e1384b4f88132d6a056418697210172049c4058b730fee278c88689e49027053406d817b01ba1384b5a96b7061a4a5c22a881312aa25944ad8f8f12c1204e06d831d01b603740bd9297075e1384b5a80b3102646aa474ca0d12b20a5c4e84883a5923ec4389414d8636036e06e814d01b61ece821810f173d04ae0928da281b7053418680db140228e4294812b1466185c3d98ec113e23b244da47b38256036c74a8a00825703740a680db14020c34a7a879b144a132c4e582d30f66283c0389131028d036e06d80dd029a0c344ff888313f604ac7964883a9ea1e6c4fb84cb0f6627cc4dd82c500e2573492c81468f6758042f1954d097604249ab473f8c6a052eba78e2081b70c3406e873f01b6220c3cd9605136627bc51192fd0f0e1a64af48a0c81b70c8406d974f061a1cfc0a585292025052e51889b30582052a06dc30d2c0a0374270814d0e7e4574281879b08ce0cec51184cb058223a4aa98a0d01b641443d98a1927fa53841a781b70afe3a8a3d9c7b300e2272206dc4e10dce1e6c51184cb1366457428196010976036c50c80fb1bc923a618685e32a9a12ec9ab806722e9220e44188e90f7a3eea39fc0dd029a0c34b23817929ea221c279873f09e65d046028a1e91fb28645068a312aa619043a148dd870a209616980710f651e6608f8497296d06865e68be107fe2c720a6c14d03420c9411e463d817e57043cc80e9814a03a20d0c0dd029a410c0bf916b0c7a256406e8b9f08b6256c191824b12aa257409281a1090d18f606e814d208605fc5cf845b0a5a1cdc29d83230e560c940a980b3071a029458e863d23de209224fc529093d21de222843314051ece26a87b307811e1e26a878690bb317c90e8f4690871b1c94e4825814a32fc66986892ea10a5e052898a829b0c3414b8967140228e40a689f10596210c4128a32908723f4ba14825852e28040a689f10596259c412885c852f0374270853b061a0a5c4ab89ff029a27845b989f723aa221c295817f02a6210c4fd83b30c2e20344fa845513e621dc7e34843861a27fc4f08b7313ee47544ab853708c2116c4f9887713ea13540368af3073e210a441ca311fae26ca14bc30d052e40b468f8a30852f0c344418296911706fc61e4883829a0c3441282c1066e428c1ac871f0fde5c0c506485d85ba02043fb8c52904b037416e93468fef01acbe844898d161c4a14bd60512c90536190823681bb0c340a680dd052e12223a1c39f10b912264b18a370e8612223c3c525024a0e143c392f48e8714b4b2289ed0e864754443846708ba05e4bcc89b10fee5afc4fe47f785960cf4bdf4743941627b45108131024a0e146d192c92a2649ca244ca350a5227b451b8489164a5afc5058a21093f0e1426386ab104a1212244ca350a5227b451b88f511e227f479a9119110e05e44d84297852e0c7c14b80dd029a0c3424496bf12ce2554b7489650a521b74814888b16a112263a1829701ba053418681270da6127c24488831471122659281270dba12246514743829a037414b817b110e049c24f817b2e4242ec25780ff0ab1))) (q (ReplayFast.packedGroup 6 0x4c41f786171b563bfc132943686df27ac30b8dd9050b13bc75d427b93de27fc15b95fb2ce21fbc50c90ad08ba4754be18a22833b037406d830d01d20584b6282e9066213840a18a8d2ec20cbc4d289b3134626bc15b8617286e3bfc13182031d1105860a1976102c209ec142836f033a27f21b7d52b13f64f7c45c9225111d0a164ff8a3506723454870427b93da27844f589ef0586417a0b0c9b313623cec78389ae82875d84a9e846723aa050c27092132292147434c816104f60aec92e89f72ce2284213dc9b325da26aa0b0c9e113463f0c4f2414382620b840a18f931e5e28820a1c6d305c204c414286df0286058419a943f1e62288a0b0c9b3135614a455c4143934627bc4f38335078103a606d80e902c2050c18e814da08e276a0a1c0e9051e058406e80db061a09ec0a1896512c6255c4aa894f2d8a0ba40a687bd12c105364a78957066a138445088a5226e1a6435a87ab12b9050e06d80dd02c209ec398830d0806101c0a684132d8a0cc40a189ff13f6112c05e92ab0c7643c41b787bb0f3a21ac98191d300ce170ca0395ab13e5104e4fe8a351d9628ba0a6c9a5136626c44d782b72556112c30b814c880f27844f589a30f7a27ba201c16101b6037413d8731061a54f420184072f460dbe19f90f11f961facafd89fd13ea1bac1b7440781b654f406e827b0e620c344d289b113520adc95584330666030431d878526c5100e39889ed1346279437597a306df0fb4a36427ba1123be47c989ed146a14ac5e78a2082c303a40b0827b0e6e0cac1c6427b81ba036c0b08ba50dea03a418e8349139a0e3435282bd04f618d4ba78f831e4a1b4c1b7888684f72684a9e97a301b251a20b0c0e901ba036c147816112ca255c4aa82c30dea54ac199827b129d0a3e39b8fe882c3036c06e830d02c20a3c20189fb13c227fc15e86df0a521a9430b8b2f26e254444fa84d313ee54144f94403a9de0b0c4d989af24fa268a147c6f5117a3be4170852b0a9a1b4c766844b050a0b0c79042858dea0b844f082c9296e364a0b0c0dd065e036c37a830d2a7a0a1406c828f017a100c4f089ff13ea1b7c3528433067e101c4f984d3073e058496a440788c21b8c3698d4c88070b0c19c905d143250fc4f2428f8dea3cec4d480c105be34e2142c0db2a7a0374937834d2c5e3a0c0fa94fe84f70d348d040e981b609ec07481dd2d12465cba78a7084f7077411e80e981d2036ca9e827b208e5a24a318963142e28d431d843301821eba13dc0db01d254f406a81dd01ba0cbc2968ef9126a10ac13d8285051e100c4fe88c90cf9100e19c863c851f54f406a88a10cfa258a142d53d01aa285c46a867c84f754f406a88ad0cfa26c2074c0db01d24114256946306e21a142ac40e981b603a4a9e81dd01ba0cbc4ab89f50a5a45ac43b83ed0dbe030477c89f3243e2694269839f067e0582074c0db2a7a077406e830d06a20cbc296916b1df20b0c49a842b01d2253cb38895a81d303a44d389a9073e0fb419980c10f0a104a074c3392f4603a20a1c8d921e1037619180dc82470e14292874281bb03740a1934f0246036c13d908d23c611747de850525564104b24427b86360374091814b21aa46b4517414b93fe550c51a4123863603740a581230287050c190831b0479052e06d8fbd211a478c28286812555050e06d953d01ba050c0ac97a32a8d037619180dd029605f4728419d8f7a28ba0a5c31b21ba03760a1815901b654f406a828502fa119c3cd819d02461384375908d01ba4144009800b119e236c46a88b300fe0e14216807118cd048e0a181590f36037c06d953d0cce050c0ac830d06420a3c29481230806052c4fa89f72f1209ea0cec0db033a050c0ac96450a3a0ebc3cd80df01b654f43338123828605641868321051e048c201d0c313f9048e0a589f513ee5e247f584cb05920cfc3db87b920963ebc41b90ad0fbe048c24287010742566c159858326d9052e19c814b13aa0f063518c9c82970ce4a0c814a851f28d450c89ff058659c2142c14302b20c6c0bf419d8bc642320a5d34109f6535a0a1c323033a221c06d81430dd63ef484691e30a0a1db431d868102964d3c22e8285135626cc4d789a710c226a20a1c19d110e036c1478143269e22f44d589b3136226bcaaa89a6864f382c1ff8e20851f067444380db2a7a4a5c14289ab136626c44d489a72f42149426486a307da10b47f284030fae52f441188290b8618ec40b8807102253cc1e0840101c2183c4a784670d190a1645e80da84f71b7c44a419d864606740bc88ad115e05f406d827b09c2423406e8e5084f706740bc89b302fa26944d88ed1033a05f40bc89a505ae1e6c4d5832113660c34bdc89a0833b0c8c0a5414d8c7617d2074c3550f3e03a20a5c0db0e620c840598143211a422495584a51366268414b894e82870c8405980db0636050c0a58957139e26944fe80a52a963be416494ff0a5609ec142978919c1052e19080b302860c340a589a1129e26c430e80a505865444671828f1355052e19080b301b6552c77c973129fe14ac13d82850296258c4ed861d014a0b0466f867f0c69052e1618ce31e4e1a8c7d941438642036c18d8a3512ca26cc4ee89ff2a96029416194ff04f6338a06ed189207e0a4413d909e81b7050c0a580dd01b628e4294898b23c6221c2158127029a) (q (ReplayFast.packedGroup 6 0x1a524b6c561049d212e0da81b30ad2004412747e19a161ce468747b1a00a515a09dc13b12da0ab65168a2b0fc6270a09dc2b5027621344e4884b0fc21ec464c822f12c904ee156896d139606bc1a3813b16a12dce51795cb12c52d461b98dce86d328e48e589b2855b0ab44b682b5138626b45158b6714590ab64b6831d056a2dcc16d8b51055a26d43f189b2855b0ab48e58a38855b2d9c4f881af067e4cbc1b4903b04ba1f841564b7392da2dcc4e5944d138d2dce4b68b7b16e51f8eae683410fc64aa25bdcb7b136226d4ae683410fbe22648fa4b7b8a46472c51b9389224a566a5b9ca35147249d44d94b678e3e41a437388990fbe44825a8c9cb2396267a579c9652e0e28e2520d44d139528fe51b896313621b9c5f6496d947e08bc4b6818114820d2482392670db60ad44b18bed13612afe2238a2e94bb006c0078007002e2972520d0471482290a55cca27292e257a550d03513462fb44aa496d92da28fe1b988bc92db08c41178ab9135e2a8451f949712d92ae60c08a409543267c4d98a9f8a462f5243bca2d10ee289a54cd1f91665262e152898b05412a3e6078c170e72305252ed3a328dd262e14396d8929736cc12b8db48523134414844fd81be036427e8a5c926b0c6c7f74915a1d20a92489c56b0ae21974a0e48fd8182244a47cc62b04665c92474c19703220a7a46cd3d11bd522e66fb8deb054e373a44acbfd19c6073468348918dda46d21a5c34b26aa1dc432a962f1d06224234ac1d70d292246a7f967520f9222630b8a9891071a64297917290ef0d0499b487585ca0a8242dd2ad229a1c4a427c7251715204e8568c98900f341c67186f91a1d1fe69ec8f0c8fef037c3fb463d886618f22e8c1bf0ba10e2e020838a8fb70c6c80047d796c24cca3dec31b151d084e18d8212824710b409142b385920aca335c66b157d1e2606f87888b1714ac2c5402380465f3a0c5c18b1fa91cd639a8fcc8f5f0c6c711440d863610323d5c09328b91e7e18d930c8f0b024c4a542a386360a8a150c31b05410a9618d82a4853f0c6c14f429d86360a72197c31b065d1d4e18d92148e930c6c906474386365a12380c0932c311a0618d8fe2830f0c6c0c341458622051233ec60716cd18362af860c8c7f0c6ca3346158636533a2fac1c526d90c0e39a830282c3058484744ef8636534a252c16116f502662a08098894314849534129961e04a224fc0c10fb5121e1a890f688370c7c780413b955e06cc09d920e86471344b83431b86460582147c63b22010146028840082c3024c0b0831b14550586147831b02c228e2147c28f07eb0c348794321a73e0e847ca8874851f0a3c18dc31b012605841908a2c86370c6c38f832101260c3485189f886430fd40b0832106362802190c32108270c34bae43218a460c34190831b139e1874aeb83411112304c448436f99a607bc7224361898a46020cec1831c0505860ce836f02c20d84049830d211249344d686551f86284a1b0c16106de0d840ee83510471073e2e68071039d101e1ad884f09f64c3a1b7c16106de0c3420395d11365101e0b083f589a254d442387f507e9100e19c861087eb0c34a2d43ef832e0654a7f416186360582148c52320ad05860b089ff09a2024c1b78183033a54d441f90ad07de26ec16281471bee01c4148919f13e50fbe1b784d12a6a20f482a883b1f96148c18689a513f60c844e786190e8213ec61d43c189ba1c421b7d08903390d86049832113ad09eea9c88470fea18fa0cec19d146a0c6c0ce827b1bfe024c0a189b284f709ec1b0819d12ca53bc4d94361833a0a3e18d89fe833b0a3c0ce831b06ab024c18689fd145257444d842ed8126060a0cec19d051f37fc13dc31b01265cda0cec31b033a024c0c19542833b067418d8093028637fc4d2419d833a0c6c049818912ae54e441d8fcb21e222f44d2419d8636058604989f882870564b6440e98052388206ec85b2a45036e353920a8127037406d873101d2024c0be96bf028614b41958235120a410c3fc8ec30ea64df432f855d2679050e07480932d7e05f406e80db0e62050c27086eb12325b1495591e306c211749c787e70e321b5c820958682875afc3698127164a04c41718143296a0aec797414393da27bc4f186a30dbe555444a89eb2a7a2792049c0e901ba036c39881430a5a59140b092ab173e18ec22e809313c21e644f989f5090e51e44fb409381d2050c296964502c2583406e80db0e624aac31d8b9f08ba024ca3c842b033a09ec16096c506621bac27093f7061a0c9494d83550ea61fac34c8fcb0f5655e40618a1084f7269c4d485bb135506764f189e513ce149426a8385256e048c40c860f1f5e49e43a9416181b6024c07481430a5a59147ce80dd05c205844fe89e1059227ec4f9977b0b9204c4a5b8d9082c3037407481430a5a591404980db1f3a5d841708161051e0c34160819d2ef609ec5108787141509ee19a8d152ad106764f689eb13c61b7c26b85c92b8505864d88f3b2f3e3c8a049c0db2a7a050c074852d21b2457425690e701ba1cc4253853b237e51ac328863b08ce2e7c3cd837b2c8a0a3c19282ed05d20b8c92d83f5000e006404987490ea61a6499c841b0582331a0a1c0e901ba036c186814302c21384b628a8d06620ba40ce827b06de0f04bbd82bb179e27da1e0c2b72ef6) (ReplayFast.packedGroup 6 0x254c09b8451000655548d5423d871a08f44d084e913be42244ed845109921a8cb9344e9abb20e3211ec38d12a602f411e922b13bd08f61a8843d2a7a08f221ec705087a277c4e98953018213a406c8761139e346c001813702991d861a8817f1a3513a65d289cf0666139c84489da89cf0e3426b84510d465d9221ec9d312a60304324843d13ae139c4d084e90dce1d848d5817b2a7e273a21ec43d09a258948e244e989d21c7c1c688fd13ad139e32484e713ae1dfe0ad871f07191c164eb89531c5226da228c9d508a2273c09b96bf12a511464ea84d90a565b8a120d5012946226434c90ad29aa402a09bc52b08a204dc4e880df21de090209bc451235604dc3fe4451826e29842288ba5134111464e784d90a560e3416b877f0b921144400901d0e0a1ce470e477f939e0b5c0368a6109a604dcb0a8a492a7a291c866877e94c3277c09b8a6114f2292409b84d90a560e342a8845b093e291a53cc38d2e02273c537c2d72871298ebbb907094c3277c22885c917a60e3209bc13709b214acaca89de826f53bc4e7834928c6136406f852b0aa20564881813694b359bc52c8e8903ce391252cc1df03da3ba2521c52f298d26760ca931a931f31d40de8eb692ff2dbc5ed81cb15ed06660cc8c6e92ef2ff465f81cb1a0d25ce5008345134925be5b78adf163d25ae4b58c8103e234924b5c1ed03d6321a49ac93503da07ac6534935992a07c46df478b83d607947224789805229ea137c26f1c49171635186ab13d913f604b93050c12146a236d1cd1b110d4e1a993d714dd0fe66e28e2103de32b21e1c97712fd0a4638f8290875349d44d7439b80e20f0a117c45916a90146117805086571e241fc898f08862672191c6ed2da10aae05e80c1135108c629691e9263211b2030c52f297d0146028872b00c20aac19582310a5a4b347f890a50d660dac55c424da3f2421a118c0510e560cac155939716d20184b03818104620d1c9c18a5d16a20c1c35e86c103b207dc0fc8ff10a021504a0280110012007cb178f9f049a0e6c85583a90f1658cc6cd42c7a2f64e62030caa1058e0aac030832302f613f45318935058a290a27ec051055605ec296966b065601841648f0d0b8a13f449ac341276d13f653084fd2346541c52c45c592e625bc1a0882d113220dc26b90ad0c7e395497f896a86472a842e28963064608c456a8ad3105a22643ef95cd14f10c8e51b8323138d171611882c900c20aac0c085c505922a8449a89ca858f2b1402896890e560b1c3c28963146e1b9c54f8a2e958b2a840288ac5058e14b485286991f2e49dc43c42c782b20b1a562c05105564ba429690a50d323e5c43c924912cd2ae60fc9358920f241c8784aa1ad1201423c4c4490f112a7e91d84fb24c12216aa8815e8f131e242228ac490ef02f41a28d40903f0d0485048138d56049456e47c99d3a30f40e38e368f3b346427580da8d43185c40f93bc8d2b2f9c5e68483167d093634a8fb51fe60084182824d29b50ab61528119053d014611882ad00a2272234dc2c925c90146155805102f60ab44e2899f12a202f487887bb103a1e745bc89bd0896509498189bf00ce1154a038fad29e24754a0b91608b8b0d1cb3e4051855a27144e18051138e411c550405192a2114c94a883f215a20dc41e880f1076148c26888b1239e1b7c1d08e551f2e113c23b81272fa2047c34c86a10d36171426d805109311b2ea4e93ce858f060415542ad858e0ab4155817b0f921b2c3f18c1113651b2e4da81af058a0cfc87887b9215a1f7c89795c4855b0b1c15688130fc61b2a409c4d115e51b2e4b38a390a462212163c2ab00c21b2c5d282c706d65b12163c3490e62533416389b1058a4b92365d04704621b2c55c88771026257c4b08a9f12c50aae1558061058a37da365c6cb14512a864e4852315412f4e3219138979f272c4e489c50a521a8c30b947c970f1cc47f9830696f71b74351955723e92dce3128f9b215657d251fd603137d01461c1861700a124d65168967146e28cc36f84cf0b96458cadc48919aba3d541118ebe90ef28c4a4b8964902754e4409883e8f9325943f189668d9728d42918b7280c308bc030431d826214d20aac423084a0ea4810406180c21cac18e815506ce08c449a8b5120061b2c1808aff253d13fe149958e82ab0184395831d06ce0dcc5a8815503f24a7c348906d00c20d9c5a8831d0e5605540fc929f20060024008811b04621d6428084ff2cbe212c29681f303b24e8c1b982ab2d120ad454c88772c5a1af4386870700f2224475587c92c760ea43358dba90ef2d4415582310e565a2418e8759253e14bc34881270daa47ec43b8a3e96a30c748528e310ea929064e38a4113852a864a889cb138a362c4e147c9abaa1f2243bc6df154221da491c4c91245018611780608277137c8cd406186e604ec15a8061208e0b6c5a89063024e2dec4dc92ed13912dee2658af300d6132cb1f970713e12d46831812712aa2f3c4b24a77929e259c4ad97a31a7d01861b3813b063a0b8c1558b5114ee09fc0309109263252e25a8c27d03e60c0253bc13b110e049c5a881b3000a221c0da8a770aba0e6c29a4b5196a255ec1554b518276221c09382e3063a020498c84df0a0a44242ac893520064f8429a45bda1ea499a030c1b5036606e42de93eb00c23efa34ac157002e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23dc457927511cd02b61c680ad1652093454c40ad8a5a09341c6807b015a240c47b96a9115d093632d8051003615c418f872b0499196e32d93d311cd196e1c6800d003e006c00a8903224e01ec47b88cb0a8b582c7ca443b803e0054006801b224e10ec473438d871a239c00f8015001a006c89396890877232c7ca88470fea01ec3ba88f6871b0354a9e807b06f61c0434c800d003e006c00a88ef11ee449ca8c88d286f714b4a83424d83b605061a38968815b035422d865b133101ee1bd9047049a0504473838100f60dfc06a93ef0e6e02b41be88ef2ae2111c05d884110d60dec37591bf0c7619dc33a860f1b36116445b85cd11a50dee0568913015a01ec07f8b32849b158c05685710c5e0504473807b01aa0df41c0837f049a0dec47793ef088e237a1bdc1412d5a02b403d80d508b203fc47380d507020dfc214863b11de234c47f87b10a8909360a0807b01aa060c067810f16c10506056807b09c22ca4375915a815b01ec06a837b221642dc22f97710c7602e40568919173e232c457890311fe0cf438f838c815b01ecaf988d300f60dec481807b06f65dc447384cd246e1cfa03dc07b11ce22940a0824d01aa116c46984452e2d01ee05688cb087601ec276c4d125dd10ee48181412ebe035203dc07b090255c203dc00d002a0504126807b06fa10ec455895d070a229c635432d865a000a21dc00d002a007c00d9127001a00540a0824d00f60df421d806d070a31aa21dc14111a6093606a837d1119050605688a511de232c0a08a850ec1050612680ad114a050408f88ef0dee2c04463831b003e0054006801b224e232c276817f087614b4872875712061c74a9f443b887623fa276c8ef06fa15c42b1904311fe18bc30b8d6d1c3d093605688a50282047c47786f71602231c00f8015001a006c89388cb01aa0df42b885630d8223fc12680af0c5e112c30b843b02fe237c703845509d910ee84495d912050936452814111de047c37b8b01118e1b043b0884110d6239c47788ff0d32007c00a800d0036449c298843b28ae1c7431d918f04991bde05688a511960df424084dd27e21264ab887610d321b1c41e8617118e415439e4141815a03541be800d003e15ac2b1801500f2232c47788b705a601ac0a090ad107e1d849f894f1025e234c2f486f68ec3239cb569316815b02b42b18051001a06a2319c347272102b63b0857100a2006c0ed85630c660144006801b015a1dfc00147618ae2014400d81db001a02b400185630ec206a43bfc70506e237723b0c6890cfe507239fc7a5115d1c162b8801b03b608521ecc3391345085610a83d900051b0e19a92d88d6b133c81995388d431fbc4c1450b88ca5722274d63d1b890b4616886a510a1139e262851f230e211c3fa83372121114616984c50a3e461c42387f52bd510f6424835c8877131428f86a0871b142c0af423d86223c3209bc37d1c762a42001c003139e0ccc09b400380061ad419f8137826e0e34823823d13ae10f400189df08a2260421d4451847a275c27489de87b706bc3e4423d871a10f411e89d9026e000cb5f91ab2086478c4ea8b250c6a5d3c22e83851eca274c96493e307b638144ef438d887a08f44ec89db09ce275c1c691ab2aaa1142273c9db026e08f44ec800309ce1ad642289a089cf133c81d888125bd10f611e89d9026e000c0be817713ae2684268903b110210f496f89da887b000c09b817d13ae05dc4d091cb208e277a21dd1cb134108f609b8235000504de4e7813713ae0e3411e89db08a210f421d89df05ae5b3221dc0032ec210ec4d0443d93b204dc4eb838d047a276c22886a3087a274c4e780032a3246ac0bc89a105ae23b211ec43d13a604dc4eb838d0e6e024c4e78003047a118c23389d113b218d4ba783db13be1bac7a08311139a51c489e863b0d690f6e1c6880d0c821ad211ec23d0c7604dc4eb843d13a6484c28292ab07b508f64e7813713ae10f44e983ed047a0e34049800309ce53d490989a11e9a3ce47b985050a0e0c444e690eb0186353c93192310c29139e09b89d7047a0e3439b84e68d6b21844ea443d847a04dc4eb838d0e6e000c22e843d09cf18d4ba78f70887b04dc4eb953d00061174279959f047b04dc4eb838d139e10ac11e89a1087a276c27389df0e3e1ad44e986c313b2484c3cd85030a0a141c4ea847309964d344e6861527520e7496746c3826e275c27389df139e08f44d089b705a641ea35ac13713ae139c4ef823d0efe2682273c9cf047a268416084e711da274a273d53d047110f64e7813709ce275a21dc38d08a258844ef86a32a7a274c9d295d2847b000c0bc84f3235610b44e941378876277c4e78137047a276c21e89dd09d313449bd443b939e04dc11e89db0e6210ec4e99365088e276221dc731087a277445f88bb086a10ec4e889d909c6178c955919f255e194432686b5056a422c4ea93e920fd10f645f88bb088e276436189d529be3e5211ec9cf047a5b3c4ef423d8a8608f4b9c89a0847b54a44e7414d8d321ce48f64137939e1344a6f824680071c1411e8953029a276c09b8003235611441c685270d4611141c2887b0b9e26da0a6c14d13be08f44e7838d0e6e10f44a984e902f6000c4d091d50856116c4ec974f14e513a621e84e1071a1cdcb4f873e829b08f44e7814d087a54f44ec823d071a) (ReplayFast.packedGroup 6 0x337a315cbef195e070465945e997de06ec5f845e59d3e3acc0f881e7198200dc74745b18b623a040ef8ee28b6307b40f38e408af300345c34575999228bc2e68a0a8ae30144949456d842a076e11981da8ad70c5418789fe8ac707b40f88cb289533f3c10a449b8ade158402886b90c6d11ee1d785e888eb11d437d894a88eb358c6b282551abd09be6fb826f1b8910ee6878d4919f5101e7768d8509063b62201d4e31c050fbe29a8126871b0dc40288193000505ae9c0892b02d63e621bfc4a909721c521b1c33100a20dfc00140ad86c60144056800287030e040ef97928703399c0f28cbe86fb0df47338cbf03e23a221bec37d13223d021bec1ed06f90dfeb258dc503be37821bec1eb1a150d5e49a8db686430dc419082bb06ad0d861328df486af0db46fb432180a20c6c18f89eb14fe465c538430b86da3bca0d6c997035a10cc4cb8bf4835b2b34224890c8357024c849412d9d8e3c940f48ce2815f078472d40198c56000a009c0af119204b44618013003206aca9588ac83570a2c0ac81aa80330c2c09680130a46006418688c3035a0adc45688f32bca578436184cd12021a648cf88ce8617065c0ca94ff0026230caf08900835706540cb81ab12010a2e29184cf19d9094e26882cb1cc506aea7f88ac8027004c47d41939bc237140f08cac8033004c461812d27460cc40ca819711f60c4400c890129fe1cc445681932881006618893a306625822009c28b115a0fbc0d6830b118604b400e800b0032004c48081ab056e0cdc1ab87f3212e3e54129912686170a2c461812d11e622b40ca8197061653fc480430b859a06540cb872b02a65264185830d06625622145c12d0516094ca9488f2851704b446181ad11b606ac26295e484a7565c24b41ad918604b40d68311032a065c4758253115a53fcba0890084a7148c19c8406835b06b447d424d9b8a37ac1318e24835b09340d6812d1202472c456424d835a06540cb88eb118624040a99499061a5d1a0d6c1ad025a06540cb94ff045f54a445641ad91e604b40ca8191003a002c00c81970026230ca3c94ff026a449c4569639098a147c1868402835706540c8800b00320c3418788f9000504b647188c30322065c005801d025a024cb1c4193832a065c0a48308822f1a2410a40af815e0db41b88193032e22e2057d3a3022e06540c8819706ce06ac057826704a6393a0d5c191032e399c77d825506ce3c3208bd3a3022e0d2449441178ebe045c4f58573032a06440c9856d06ce197448b80af0c863a2c0dd8ebc822f08d402880030032004c45493a3068e242406980bd022e06bc48b4117832a06440c98d271a52077c68e40d58dce207a058c55d275502be02880031cb63c340ef8ec6815b0dac1a9407b801a1b045d88d350b26014418d82db10b623a454881270c1e01ec28f84c50b86111c5c1854680f723ac18d86c10eaa2ac403d90b5146602b4513831b239626bc02883472d4902b600688eb06361b043aa8ab11522287c03d8a271466139c4fd407b801a1d54558852d09c216c200fc9af0037472c519401585920c82006c0ad00f614bc00a800d00f60d844739689120649d4318400d801a02b403d852f002b4e74457400d91960e0403d80ad01aa14f400687251b9605244998630801b05640068a99001a18c40ac90d51652060a006c0ad0c620354a84800d046a050c1bf80d5070200340349771115d003600f8015063601ec08b800d003602bc06a80ad2a12158c0588003035a2c3c18f81851bb902c600a832500f5007e00a807b015a035429e838105e62c9a00ac01b0ae200540ed80ad00f614bcb354015801a006c03d80af015a007c00a80b10c56085488881aa816302c4006801b015e158c0d4821480f708bc12688a500f6199c31881b1119508be47f822f00f642dc05c910b0c760dfc06a838100d25dc43188903115e490419e9216845f0934465407b8ac60a2c03d85710c5e23bc47f861706f901ee056807b045e03521bec63100f615ac2b185e512363de2145c24d015a01ec1be838d012613643a28b6b17ca0a2c45288cb0c620b5ca7788ef285e22bc83e8902871b158c2b8862f049a0df4006801b015e0624a76424d849a01442b885630c6e4f9447380ad06fa024cb898704849b18c426780510ae2158c9f28637049a23bc9de883f106e032c45b424d8c620354126845708be234c22788a486c35c6c0564117815a14bc06a853d06fa00341c0847b06361d343a88117093502c62b1847506c102b61c6857500f6158c05686cf0ad615e447b80b10bca246c7be40b1816203541be800d070253c47d3932b15c10e3621d80d50162116ca0e863b2a7a0e3403d800d003e006c00a88f711a6240c8939241209a3f9221dc0d50162116ca0e8b6106fa158ca789311277219ec6cd40b1816210ea32dc33b23e90f761ee94568c6301ec47b4579815a01ec006801f0036005447f88f70d46449a1b0c689283902c6473805100060e341b080b10c3223ba058c0b100a215c42b180ad06c218c406a838106fe4fbc2bc40b186c201442b88563015a18c400d800d01620e3448f857980a2000c2ba807b0ac602b436785710036342c7c1892506363d040f281db1dd10d861c685750ac615e41b0976928c50d86093836112050e3605688fe849b0df46cd40ad815a09341c6807b1206)) (q (ReplayFast.packedGroup 6 0x1374363897c803f27ec519837b06760a2c12086e7003e287c5c782cc803f0dec120801f145e1514519401f94660dec19d828b048217e400f80830f4517e651986e706f60cec12082cda1b628c2145c37b048227ac51985f9145e0a2c51882cd099e1b749919577206a1bfc1ac8a1f0e56220a2fcca3306f609044f595e1146243cc18685f90f47139c50f45f98e5614bcb87437b85820dec519833b2dde0d721bdca33144e0dec3d188eb092617e20eec1dd148912a60ee84a893170774b72498183ba4bda317c1dd0c5d13f60ee84fc8007290c001400d801a000a440c881000511b60ee846c92fb07744c5497994ba000a028c051000525a60ee8bc28f8707743e1495383ba25e234fc1dd0d3d1a5e34b80028fd307743f4494b83ba37c249ec1dd1661192e0ee864a8ba707742e9493583ba42521c5c1dd07151cd639a800292670774b57481f903e000a495c1dd1fb124a60ee90fa924b5ccc001491f83ba401a48dc1dd294d24660ee9378922f07749d447e583ba1f92489c1dd24a524360ee971292130774ad64903a01e000a480c1dd127923fe0ee95fc91fb0774b6e48f983ba5b9a419c1dd10651f6e0ee87da91ef077490d48ef83ba2952473c1dd2399236e65c800291a7077485f48cb83ba4f6a463c1dd2601230eb348002917f0774aa548bb83ba4c1245cc1dd26511e163c28002916f0774a50456583ba1592457c1dd245922ae0ee8ada9153077491848a783ba3f3a43ec1dd250921ee0ee8ba88f7b07749e447a983ba2e8a394c1dd0f791b260ee90088d730774811460983ba1822312c625000518de0ee8f8c840f081c001420b8416000a101c2030005083e1078002864b0c940014205840a000a104c20900050836106800283ff07fc00141fb83f6000a0f9c1f3000507e60fc800283ef07dc00141d983b2000a0fac1f50005069e0ee81a6834b07740d2423783ba08da11cc1dd047108ee0ee823a8c47188c00142338466000a31ac1dd0c6918b60ee8636816b077405a46298c5a000a1dac62900050cbe0ee832e815302a400140ab8156000a0ebc1d700050dee12080b3144e0ed451889fb14660dec96685f9836228ba1bdca1f13d604946e88a0906f61ae450a881b113203042fc43b5946657641da46b989965c8a249c52b09b2024c24b86bf27fe1ae436481ab0eaa011c394887d10f6124a163c2c700051b260498e3b0d922daa29bc0930d7e4ffc71d90828483090451383b51466258429b87a3abb228c229bc0930a5a59145048537259a27aa29bc7872e22287a1dac0b313f509064b082410166289c4538179145e135c4fd82d7146626bc29b86dd067a528c9b4933f13d621e43d492f915c640942c0811f004a55cc50f847325ba4b843d183b50be9229e05990d5145d09060598a27146225845178a3321aa05e44538a1f13f609044d748a793f658844d740b3944e229c1e28a3112c20144001863501660a5a453ca330a5a229c4f58e09214a26bc34c92dd25fa20dc50f8f972c0e28ba167c05100060a344e2819b059e576a453c8eb0ec228bc2968e09214a26bc34c9066914b537496395788fbb1f743fdc33726ed184618795fa887b211c30887f50879126621990a10946480a0a8c1510041106e149829509310a36028831f0836168c58581a927b61b343608d99051a32b41b58300851b0c7c028828d08362e8c2d18a55161606a4001885f0ff6014400181e51ddd217e62e8c4703ca2ff20d4c31f00a2106c9ed86cd0d8236642d180310352001c5858fd900a2000c94f836b195a07c47104407932625f210ec4071912087467a441b80a2217c49c859f035201146e18211063e000c3958127083622941b593f28837014449c859f16bd0a36028831f148a0a349e48754851b01441468051148a0c7c00387551fb209f40288a45083522966b3829903ca375c6b084831bbd0506395814080c3181c1b7400d801a0182163c00d058d2206006899c90f700345b945bd801a16f234bc00d0d2d216e006917690a300345724849801a4efa141c00d05051cbe006872e908b003488a481f801a29a2406c00d2841202e0068e0e900b0034855467d801a19f2400c00d16fd1ff6006916e8eef00343bb47c9801a542a3d8c00d23ed1dfe00691368e5b00343964761801a59e23aec00d0eb91ade00686b68bb300342ec4751801a2e223a2c00d28b11cfe0068ff2818f0034063473d801a4b5a382c00d22f51bee006908a8def003481e4693801a40fa33bc00d21e919860068fb48c370034349457b801a3eda1b7c00d0af50086006802083c75c64adb81e306dd0b4636e871f062a0b422bac3ed21da0e1430e9206878b08d40be8051164a186c1e2845d23c647a42f685752e9e18d47bc43c58c362c941e282352d7e049c0be809300a2000c33086f7208647a42f68575020e341c79e8f7b03e2190c33b46f7846a198459283c52d7e049c028974f0c6a202c33bca09142a1924091461b878a08d44e28643164a26f4b5f812702fa0144001861b024626fc22e84f323c647a44cf83450ced0f1659296bf024e132c11a8a33139601440018a0f00e21734bca84430c3620141e246cf94165b34506467b8a4e53f233bcbcf138d18c60f88e571c66070461441bb83da18c462881bb187118c60e381bd1d3518beb5896f28c5718ac0f68bfb038e) (q (ReplayFast.packedGroup 6 0x4914472954106a25dbca0b953d0cb607cc0ed83950d9e25444de89c1138e11141c2954322ae3d1a367c65b03321c542228a0b140a0b54367471592c60b544ea45d1888a06620edc35102fe18e20a5c365012e116c06880f101a6017c92288e503f103c60a580f12a12076a242c6fb0e65076e7d8953d01a203bc32d835108b60d3c4e9414b86ca025c22d8233115224ac34640f186ca025c6a181da81df0d94068845b01de052c26f83a329e2010cb26950f01e254da0a5c36501a20804a9e865b012e02e422d809314ca03c4ab790ff0c724ae41a884850a52052a242c35109fa43540af8a35141628843db84d5070a3ebc7038df90e72121227ec80d13690d961b2845b1176109445380070d723e9c33f91d5072a366a0a2c71f062205141af95fe86cb1c5425e84ab097614ec258806303ee07cc11983a309fa03441a8953d0cce217434183650dea0d3c19985d086cb18ec0e8959d0cb60d744ea83650fd626d43e995bc90bb116c4e7436591260d744ea87eb1f9641cc8fa8365136120364db89b08e2b116c211850301a21c54990476580da11141c2924318dd1c561a8823302fd196e19c833b136913f622d9255139e12ac48c86ae81a3116c068846ba4aa2d1c25384ab08d6108c28a88bb0f0911ae296853b02c613f435740d189e6116ca9e80930cce196cab7921323aa140c9fe885d08d603440b488990e2a0ccc04087f718c91c5637a896712ba256419d83851e563d241898e0d1f624ae40db85d088d7217422d865b2426140c28391d509c213cca9e8195084a3e9c211863b0c0e12f425d839d02ea0cc4235896712ba1c7c23984cb251111ae8288715144a11ac5079795088a275a38ac71f0eca227c3fa88971f5e5d3466d8311056a1c54406869913ce43b44f1485d88b6196c909850323aa1384279953d1472259419d885d1f4e108c5069553097601b4222905113af0204633485daade13cc4b2845b23aa05a444c8a0d2aa601b4222885c9133116c2f183a3173a501a32dc9d70cb654f4aec8a368cb7275ca9e84f32ece259c16b833b0cb65b3444c922512b9275e2798667146a06c44b24893936628d44498a3893ab25644a8896312ce259426985cf0e3e45a2367c6cf141d274e7a68f4907f633d24e8cea71cd606f4631467b92ca258c4b3867b12b9273e21384250956450245cc0971171273607b823e80c316bc030484f909e51e24dbc75f136e1b7416b89b306765b3486d89ab110e26b24dbc2d713660d444da8183133a26ac26c852b14c526862168f5c933b0cecb664999812606221bdc2f306f5265e028827b262627f24c9cfcb10761eec40e9473093a5472148c093061a27e4500829113fd2646049830d056626b44da8291136525f65a28b4d04aa2d2a46cc8d91bed22fe76e8ccd07fe3b4a166c2cd0a460ccc129488384f6024c51595e11459213618d82dc8ba339bc7a78ea90ba233d23fdcd7f04f51fb650089ff109a27e23c8d3431f110bc608d82f105d205ba3bfc99f056626ea201c4031bc11b0e8de90af25e51a6e13d8611abbe3712275c209063600a401b82ef0abe231c209c4e904f50d7e3f587ed1f964154832815c85670c34ae882b304f60adc049830d2f7628b2159c2b304f6024c1af8413145254ac1928a2a88270acc192830d2a060d7c13d82b7066a28d429183592bca1fcc78484cd212e02e450591bd157e5cf474c435f86361cc4159827b056e0cd40098093061a40c4275832506be28ac85486c30d321aac50e84dd2a421dfc815435f861a5742159c30d2ba20aca176c63b02450ace1af82b306a20cba159c2b302b20d4417642b382b20d44209834f05d609ec15b833506a20c6c04986110fd61fbc7e590f9215a057cbe18a1d28f20b845148dd304320aca209c4130126550c5144413812646e4516435f8dce09ec15b91c88697188442d427b84f60c6c04989e884f70d2c18d827b13c10d2e18d834b0f220d7c823834913da0b8c34d435f86360d2c3c891cb13e10d2e18f831b13de13444be831b0e620d7c1a5832086bf08d4190427b86be0c6c13d89ed0ff642244f8841313dd1fee1af815904f60c6c4f6801302521fea1afc2c106361e4418683d906b240ec3f9427b86be0c6c13d89ee86bf0c6c186835f13e20cecb48435f86360b0c186835f15e2279a1afc6df11060c6c161830d152e14bc4f590cf06be278c3f784db0c05220e18682c30f22133c98a47fb8f220c6c44184c50ff6014419289e113de422497789f08ff7220c45f87fb098a0c6c4f089ef208e25f68c089f0917f0c6c1868351065e1dec87989f091070c6c4f347fb86360c7c4f0477f85d21dfa3d1c49d2b0221923c8c31b134517e645f8e2e8a8b1e4403943a985820aec4f0437b86062422168c7b102d90b3e4fc884d14010b368798a388283335464982651a1d01ee76c8cfb03c239da00fc8990fbe1fea00dc2cd003e02cc00d81270a3e28cc0a089eb063e01ec51782c907520d04167883b27890b3e37390f920e60abc91482430e3a4e0a0a0c2cf003d006e519801f016601440a089eb003626bc2a0837b145e0b44518834702a61cac18f8dcb11760c1a1bdc01f2c0e0b3200dc01f003602ca0a0ca33003e02cc0a091cb135d05060a082cd803e02cc518884d1465050600f86cd0a5e150418d847900a2050449e92b08517) (ReplayFast.packedGroup 6 0x27ac1a8971529ea45c44f386d307520b8c4f785c51e4d029e4aa8973014e27a4199828f13d6004c13d899b13e2267400c87770eaa279c34c961f098a5d944f6499d93de148cb5989b89337029c96289e8814f0a3c4f580a713e2035445489e4814f0a3c4f5833304f654f44f28433069a38bcb968663014e3d324b9c955066609ecb6f80a512e627a44cd89ef062633c24cdc28f13d645acb1a89e292e725544a2ca851f210a3e147892d13d11056373935a851f0a3c20a844b12a91056279843113c90a3e14789e509e6255420a845513c650c4b1a91a313e20cc4b6289ec882b0d441d482dd1e410a3e1478955128a27c420a8c9713dd1056398827b0a5a1d643078b2e851f19140bc83ed051e27bc30b867510ca205c839841520e202e44f884f1869a4e02147c52d2c1a17bc4f684f113c5074689d909d03a20a3a474d57513e122b6290967a9153116c415d1d509f915de21a95b3281112162bb8484901713348a341678dda059a317c9010c5d04de09b93fe8f6f196c4b9469f8d3e07ca3d7ca8b2ccd1cd626592f287170e2c0284035806a5512030c19500c1188e31187348f2b1ebc009476591ca01423b1c8e900251c9e0cb869106dd1a5e1b68794886f10dc7af463d8c521a5a29bcabd003513f629b814500f650c427e8a028a6f051422d822b173e14dcaec8a0c8a6f01ec0a2845b0e4d08ae115845b028a01ec04985370c7a0b5c26b86dd00f6116c0a280930e4e233c5068a050a5a4d4c4f1879f0676202c3db472781be5aaa31eca351442282ca55916c8a6f08ac22d814500f629bc5108765141508ae0a2807b0a6e08ac31e849f141518f639b875f00da127c51088a9221908ae29b807b01be0d44115817f028a01ec3938a0d134e1abc19e863c8e4f10cc70994ad26de4f84bd08e0a8457054c1158a211446135c16b8726845714dc3b18145012628d4505852d29561cac4cd822a8e4f1b74049853b0a5a1cac3ac87570d323f1419883070c164b6c28d4537828a01eca188a02828b57640a244fd8dce0b045ac4145a52e11848b5807b028a286421984fd0a6e0cec7a6453782d252cc6a744fd9432037c41589b2828b4a5c03d80df06a205fc87785031f4e017c2838505252e024c0b4830682571a243aa407b828a13f42308959114201ec04988ad12ca14dca55872712ba1b041c28955026204aa456c14509fa11844ac845b2742256a27ec07b028a2e7c4b287e312a108ae1c289a0828b0d4403d84e129ea45740a2805f0ebe024c1a79390828b1d7ca7a865b08ce2e7c0a2822b2bb22864506835f818626da115c1450ebe53d432d835109c24574283850508ce2e7c8ea80930bc64d1c15a823306be286451180c30c92057c3dc87bb215a1f54be1822b13de074430a435f86a21c7c1898f2b06b243acbac835e828b53d42338b9f13661f8c4cf407b8ebe024c0a2807b08ce475445684fd21b205e42838559095e591c840816d0ada2674aa980f713aa0c4c11949d598423ce41dc8c5c8adb544c70692b90726157c2b6499d82f2382a456c46723aa1d7c04991710a5a45aca5589b1115a269cbd089ab09ae0b5c36e8f5d248e10b44d189a90f3e202c32d87b7aa1a1d5a03dc09312c6228436e82d70f6e2594296916b12b226744ae94ab248e0e144aa8f1b0f3e2a1c4ad845b00be202c3c287572dbe0a5403d499da2d6256436e9509150e256a3dbc2d70e3e26744ae852b23aa43bc22d89591fc2256a0a2d6a9067a05643af835111e223d44b1846723aa288429287b7141645ac8778a350a0a141c38f814513da18540ad805f142d1ede23391d514421e1c4f689d50f6e1efc7d7889f21da1a6455990711469275623391d514421e1c4f6833d02b21d7c1a8815f02ba02e40a489d5142e017c30a85050a2a56148ae49d5881648ca4dbd6ff02bd1c9e270809303561d5489487270ff9266e0499530931b1a241be4985888a22124b8ca5b1336030c4b848df8a0a510a454c0c12966285c5378a1a858b0b14aac48a3825e0a8a44cc1bf1869224e06f9142901b170c87e478f80ca008238ac10901011ba604988391c8e04c408c939a8d9f1e3c3678e3903da3b12367c1df03ce395a235cc5d18fa1ce463c42bb888a2aa2069c09701de542402f845b02620aec4f094b70746369c069895687ef111455342bbaa12025c23583f72ade04c422d92130a06140427080ef00be54f4049853b248a108c0b281691132130488486e9049e002416e8037072a0aec4c28a9315363ff453342bba96e0aec6c78d8d07f63232235c45b08d50fde04b80ef2a12017c1fb40ef88b601440bd88bb01de5a7a1fbc1310da624ec4f094b71b59052e210842702d25c72077c4ab122d025e0a5805f03b605fc22d80ef012e242c2ac85032b09025e0bf863912ae025ca0b8a651732501c1ca81f901a6237a0a5c45b02950d96255855883b7116c028814b91765b7c8ea891707560e8c6be8425114e001c1ca867f1b3503c6b6f837c81df116c07780511176245c1d58d7d0d061092077c45b0d06273c48580970a060fda069c44513e503465538e49131a29b44518cdc80bf116c1a880d101e2242c02f836508b6034404b80f10a061a0cb0d405f82960d94068809701e2505c5cc80ef280e017c295839508b6366a02fc45b24260d9404b80d101e22e64a0380d300be)))) (q (q (ReplayFast.packedGroup 6 0x76c06f836700b6024c31990b080b703bc02d41db81be04f404983c903b64c84282850706ce0c1a1e4c13d252e037c04082b5079201ac15580df01b2300a1e4c0df079113be038846a829f04f4443814f0dea0144049818b290e088c1d6857106ad0eb60288215044b08d4b6f42239316156a0c5c051012643fc8f496df022e459c5a3852d0c163fc411287470136496a0b0c6010b3e18b20a7c1dd00a104f609e868702fa0144b6f809306fa04f4345868702fa0144b6f818b1b3504f61b9836b02fa0144b6f817b06a2024c3c5814f032a025c27786b10f8624344fb813d27d64fb414380450e7e1824182413d8d6224343e18fd11782036445d81950dea14ec11183d3014224a400280090d1a159c2b79487027a1534230854f02c21fcc1d682fd17b2186a111c6b1121a1f0c7e88bc111761bd4049853b0abe15842d188e502c2026c17f87f317b2179428d854d13a6088c6a947f3a38e1be444844ef829e1e2c1b9817d00a25b7c37a80930fe60df4300892b0c5a4fb4a1484ef02e5158e2b18cdf03d6395a3f9c17d00a25b7c2c5c09305c726348ea421d8b46162ca438928829f1e2c1b9836b02fa0144049821d0ff20b8c582814e843b1e2c1b9836b02fa0144b6f817b0dea0d443f986b1121a27dc424888d13161ef42cf855b0e520f4c143941704392236669884b83ce342a424d6df03e2079477486b103221a2433f859f1092274c76382d928911fce0be80512dbe024c318478b86e605f402896df012645ac14684f5029e18c62e2861f8702334a2e2c78b00a1053e04096df0d5a5f440a744f58a5a014429d8ff125b624f2171c3730dea014404990ef05c614ac4c586870ab61fe2171c0931e8211840be80512dbe024c1b982e319ae0ff478242e380a20b6430e89c8851f0f1411d417384f61af4028861f02e61ef40d281a71302001c2af87651fd905ce35e805109ea037cb6f888d0c3e4a5c27a80df01021af430f805104f60d4c13d86bd00a2187c1ab86bd02e6223430f9297110e13d406f892f0d1219fca0784e1068e47a45298c5b051e1b4c17185c50fee300230fc17306d61af2112c6010ec905ce11286bd111a014413d817302f6187c45287c30601187e27a80df111a1af402896df04f6085404b80d905c625ac30f42e3817a030452641738d7a223413d837500a20b8c7de8173114a44220b9c6bd04f613d406f80512dbe08941ab405b82e642ec02d955a844b1af4446805109ea037c13d88c52dbe23a433f87f30f7a212c46083811d2218c41128eea91d31cc461b48c586ea24bc27082e28fe7223413d910921de1af4446817b0fe6268a318c0510cfe1ef43188a9503d6077c66548c1abaa14ec30082ff1256242400b852d1316093a452c1a5034e00244b646319c7a39b4110821b1a422abc716462b9256001c95e41bb8c5606ec318489f981a077c604488d89ea27a471489b890031cac945935c8fe713d405e89f113c60d1403689848e7b22342f1845709c6416401e8bc52ad51c0e222976c8def195442844f589ea1af605389e08b1310bc8d344f5846a2552273c1cb16d900561ae97650fd61fbc3f990f9106e42b484b82af0e0654d42c0801489272a149c5444d89a216249c543d99c0238840f68dc4867b0244472428f9312293c54e8aa2850b037cb6f41238672030c4c9815e814f048c4aa80a713460d441d493e68247029c1ec844d13c6124c091828513c9048e0538351067a27b486a812313d60a3ca9e81828927029c4d1833d13da048c4f5828f01862794a9e952913d1113605389a306a20cf44f6812313d60a3c26b81432a7a1b8c8b589e513ce27bc06185c511490cf605383d9024627ac14789a306a25d7c37589e501860a144f182dd20ed0a1605389b71345048e1478731014e268c009827b0cce0cf431d844d13d20a144f7852d0e0259143ac869913c6183c2fd84e713da1bdc249865913ce048c4f244e785ae1724a99951e850b029c4d188c1118a0a140c789ec850b1cdc22689e90cce0a3c29f84e1151a185c5f0949d0509113605389a3089a0a3c19e80a7115a2104435863b088e20ec7e589a3002609ec33a94570c1e27bc3aa86b30d7a3fac39e89e4867b0cf405c80a707b20a3c39889a3255627b416b9104867b029c1ec828f0e62268c29c833d13d24aac4f682d72a3e23b488387eb13ca13d4272845d073a109a19ec0a713460cf4226d52913d90cf6926828f814e268c4f8828f13d6139c19e89e3089a190c4a3433d814e139c14789eb13e2268c40089552bc60cf47d14801851e27ac2738801107622b2400c0a7051e27ac4f889a32bf257bc99d80b922b22792273c9f1076a27bc838889f0fea029c4d1833d228a26e21dac9e9051e27ac4f880a713460ed44f2924f12aa139c3d989ec89cf0a3c47489ea876b0ed414789eb12aa029c4d1890713e10ed64f4828f13d627c422e8b9f2aea27b2147c9f1014e268c14791cb13d10a3e05383510f3613f2053c0a7051e37fc4f8428f92e627a4290828f13da133cb059186851f25cc4f48013051e27ac1da827b178a279c84484e713e10ed61da897313d227bc9c5883b211241cc83889f0876b27bc4b989e913da0ed434c86b4876b27bc4f682c312e627a414789eb002609ec171938b2c163c3479389f106261ce41a68f25076a20024b9c0a7051e) (q (ReplayFast.packedGroup 6 0x18d4316859f0b260dcc90c8807138e24ac4a9896300d632c42f48bf2835304bc18f81db2e1642d4b44818b02aa0d1c0bb817b0a8208940288373281e05d425a81ad045206a20d6d40f0fca06b20d4c051035224ac9f685e483b705541a385410c0201442cd862d0e96503cb4d893c831704bc1b9860100a2076c316859b0b26167c097815502ee089455896f506e2062a0edc12f02aa05dc300822500a20c7c0ed96f50446250cb2e85930b360dcc0c54223825e05540bb805103b65bd41128373044508a6297893c84470c7c1a3817702f6150402888bb11fe1cac343920f035212d40c5874b1779076e18f834702ee05ec2a080510f5e076c1b9921911761d2c9cb880083b7180414c805082ab1804097805102aa05f40ed82232dea08a414cc2ad2cb908a60aa81db025e05f402882232dea180427a812f00a20ab4316422382aa088c29680510a76089458e893c844705540498601025e014431a862d0b3e166c11183730bc9088e0aa860100a218b42cd859d16d64fb44954155825e05540c041ada042512c0d68d0283171fe440381eb1cb63a3437c8e8482ab1804097822500a20a642cf85930b36167417f822904460c7cb44823506e6503c084810f03161fe4403815507c607ac3358e7e85ff180414c812f055b0dcc558429980a208d4b2e4229844608d4b44812f063e16742c9859f00a2062ca078109021e254c1f181550cd606644e3422380a208d431a416f8bca0ab408c8e4702e504be111860100a204bc316859b0b3e05bc13d82ef049905be1118051025e1804316859f044a3b3a097c05104461804114965d0b3604bc2ce816f0a5e0c74093416f844608a40b7412f84520c8402882230c0259742ce859b128608944958b8f000e005c093812f0b8908a61118601044a01443b28627000e027404d86cf063e08a40c382990e8e1d2c28d855b00610a6611186010eca026c194831f0452001c31386cf044a01441b3935d006242945c7827f1d560a640934229844618043b2809d01360c7c00386270d9e05cc24d822908060bfc98f42298936088c3008765000e049c1148d690a69126e11186010eca027404d8329063e005c3a384030e961d1c1b3935d0d221a5cad14403832a014424d8dcb0ffa12e425b867f0d0e174c2e04329863e088cb44805106ea06a434384f505ee174c1a38931176e05cc2068a4084470ca433d8225044601421a9c44908822562194c0510cf608941a980510b3e0f4c33d80510b3e18cc0c889690cc21dbc14493830c62100c1128051046a505c19496548edf089433d805113161dbc201859f0c5a18cc00385ff0c6208d434386892432560ca0b961b06525bac4b88c7e8edf1dbc2cf86cf001209f4127476f86ce0c02367c3d300a119ee33d8225071919ee18d86338f7a0142318c67f080701441908635044a0d8e14693f8844b0844100863100a25b7c081836300a2089402887e512360d9c1b98201036e100a1b1c36306e918c619082250415186eb6f80508bcb0a9441c817281b303646fd45c79a6234bc3368d2c8b8b0a646b345bf9cd633cc0f58f2882d722ec1f4860902d516c601494828ae332ac64845639fda0142195cf9907d21ec20d6c42b035a3ea4195455b968607ac57e42999b7207ac14c454f9be637b40f88c9a88531ce46fa43c9896a12c423f878e870316fc1c081e703da38fa1c0cedd03be39ea1abcc1d03ce30a21a2ccff03ca3b72111c28d06a503c62cf804507a50366b788ddb194a077c1088dbc816f02dc66781f11dc502de0f381e51a0902b602880d9015a05f4b6f40ad81b202b402d8051044603c402880930f2602dc367422381b2016c0288367044608ec083828f8ab2155c25695668447016c147805081b302b40288093044603641b9835684631dcc3b884ad298903662b1977c816f014431a80b706d60362111c05103b6024c9fc421d87023b1a0edc05100b618d4296816fa94a4292078c3c52dbd02b615a80ad02fa1eac1e240d982de2412056c05b0dea014407886350fca02b40bd836b016e076c2e194d9126a5b5c06c801b0a6e08744a7895b2f46200a10ec2ab1ab5076e02880f12dbe016c049821d294a076a10ec05127ba18c402841db80a2016c0788635056a5b7c29680930a761fe440387570a22014449e85c4831718d42ff818a815b014415a80f12dbe016c31a809306ea459c118816f095602b4214963103175c2c2cd965c815b503c056416f8c6a2efc2cd870123f503c6028809301e1053e331876f114e12cc58b412b812614b459140ef8b62171a02dc13d0126016c11a80512dbe03bc09596eb0d0e0d5a095c0ef027a016c09586872dd504ae09e809300b603bc11a80512dbe4a5c37a96eb244216644948fec81df04f4049823500a25b7c94b88870dea03bc146821d04463fb2077c13d012608d402896df110e1bd40c5822306f903763fc888d03e20794773405b827a016c06e83c480b7016c077814f027a221c37a812b02de183c33f9463129e259c1a2867a82df024c09e80512dbe3fb4049813d06ce014402d80ef012e03640b787c304fa44242ab94550d0a29da0b7c13d00a25b7c04983568257024c09591e880b704f40288093174a0f14b6f836700b605bc257892f1fd905be09e8ba5078a0144b6f836700b6024c0b785070aae1a247f640ef827a) (ReplayFast.packedGroup 6 0x411c099924d09c20b7434192ae826713840498135032e0654099813711be457209bc1950322015c1d64133826653d445041358dd64934328864d0df612143498e048267422482380df02fe2f8a089c52d00ae3fc2056c113061a0c7c056896500a21c7c2689535107a415430e95ba8227255c1fa80ad8126257a04ac373268d005616b84cf06660052019c479015a049c0198135012a040465a88d6812b04d40998103133204d40998103040a49c409b809503ce07f45c64095826a49c40898095174e4d7c5764137812a2b9a099c135008211e423f815502660a1c09b4155812a04d41028113128216c209ac113006611e47e981a08227081c0788095106a06b459f40ad822602b409a875302a906b69b38bae82ab11e40198fd30d29044e056820702aa001c020892b026a02b4103859f012a11e40198fd30a26144423e84b3094e2e34184811305121b5446987188227044c0f28b11035a2bea0aac0ad040e167c1e9413d82065b7a09ac0ad01e2081a056c47908fe02b409a80ad08f200cc7e9813d05121a5209ec225027a11e40198fd302aa0814a5d88c70226157c0f380371719055609e847900663f4c04a82250a02055428880ad0eb2452a0aac5010a221d6c0ed811300a205540b980a7111227aa112c0ad08fa11fc18d824e835b120c58d413d815a11e40198fd308fa11fc09e8bc90512093a09ec47908fe04d60228287026902b65f082250a2614440568fd1171a0c2413d8203291647cc0f4813c815b11e423f80ad008a06b418d8134835b144c28881ad012a089411440ad844a144c28880ad03e6080c18440ad812a11e40198fd3045209ec14c80ad17410a6614d8299160d0a6e12b8b34853311e40198fd307fe2e4a114c22905320a9c58481f117350a665c881f1160d08a65ba81f11605089604a81910a2614440208205026e08a414c822506123f4404888f707910a6609b847900663f4ca428bc8826f081402081910a26144423f84b1096a1d2418481371fa202442af802111de23dc0324229840a5214150887a844b024c27583712545025604a8681040a260413e804107a6157c09bc5130a2200dc18440958452099404a827b040647ccabe8137044a09ec23e847f049e04f209bc47d08fe093c09b4225812a08a410181a5000e595c2af81e911ca2e3204ac22904ca11e423f80952b16089204ac5110a02168c04a42258452099423e847f049e0892132c7bd040d08a6289851106360a4c13e8295044a2f0418442258a2611e40198fd30a22076c0d6421f8fb22baa097c091004100ce9d68032815b0ffc5844033815a04bc01982870636144c28881ad83e60c22097c0ad00660a1c14d82930962129c11183e5106a02b418d81ad025e07c49e0412f815a04bc18d8bb5043e0a647e88b8c84471664394421f815a00cc1498ba7050e4d445ca41ad815a00cc18d812f050e0a4c5868b0716120a645c68fd1054e2c0a097c4b1094e2c840974033815a0c6c289851100660a241118225035a00cc10f84a709620f841f285a30d160994bbf810f15fa07c41148b5684cb129c258821f07c20f943458225035a099411d429983ce079458a426580ae043c5ab81f115f908960568033052a087c18d8ae684472504184421f8066168c47781ad835a07cc5c641ad815a0c6c0198289223900ce01984b1094e2c84102812f822a0f92019c4a7096208941f2859907c202b418d868b00662f2c58d8bbb07fe08a45ef4033835a11e4056831b024e129c258822507c20f943458251075e087c09785992902081c1148737115e2ce40198bb2843f2bec588821f2902081c39b88af00671bd4019421f88f21404288875b162a088c51141ad894e12c411283e50b320f84056868b043e06b405684a7096208941f2859907c21a2c18d81130452076c028812e843f0c6c0898b1b0452087c5e4422995fe081c0f28b8c844b20d4056831b0a2214043ad84790d2a288c5f0822384460ffc5e587391765088e58687391635087e5e583ff1635076e28885010eb6087c0898bc903b607c458d421f88f2288c4fb861d06262ed20edc113179207c40d6cafb09062c420aac155167a09a45d6415584d609dc59b413d95f62c6c1328b06826f2cec5ef8265172902b605684b1094e04dc1f283e10d16234c0288207025f04bc087823e826f02b425884a7278620d443d83df00a20434097818908c208fa097cafd16ae0ffc5a940ad8962129c590820510f60f9204ac7592c21015e028812f02aa02541b8837300ae05f409e86350aca0a3402880ad2dea04dc3b08127035204c409281ad03c207946bb41ad9b0207ac6b9413d812a04bc02b817d00a20dac1b881550d1204f4b7a93912425015e097837306e202540aa8051006207940d6817703b625a431a86870d1206d47638ee51dc23a440e1805683b704bc028822502aa0dc41b141ad825e0dc40aa822500a208d41b18634835302944aa418b859228d20bbc0a512bd02560d4867f00a208940aa8177035204bc1b8837306d608d40c5828d0c5a0f4c0028007035a17fc34386890602513c403961d02a60254b0d8971191106b65829218835304bc1b5805103162efc0aa822519a6343410f8cf482ef0554097822502ee01420c5c0510b3e0554097822502ef0dc430f4155825e0894028860102aa05dc0c581db0352))) (q (ReplayFast.packedGroup 6 0xb8e1868af085230c6c09881a907523652126c27b012627dc7ee89f8835309eca5b831b061a09ec04981252ada069e8798a1c82af09ec18d80930306069c09881571ae1069e049818304f6069c197824d1b8a06a46b8827913220a42126c20b06361f4434094ec8353024c13d831b03524a0c16e84b68353024c0c1827b06360b7413741a789ba09ec18d86bf0a5e4ffc9ca87d1049904ce25692c281bb352c8ab8e10816702cc5cf8689025502ce27080b3026604f2059c0b301260b8c0b9802901ba069c2b5806102e600a404981a909fa5e3cab68c8e83530294a5b8c8e834f03740b9806100525dec2b581a7035213f4b118a24835305cc01480932f39069e51c84fd13fd0376098858b016700a446988cb2bcd00a60148051034e005c1e280512dbe0144049805706f900a6028833d126604c400b8315067a167c02883c501665b7c07180288167005c02883c52dbe014419e8933024e005c2a18315016613d404985a30b3e1664473855d078a0dcc3aa80dd03522a8c14b8986835306a440340dd8eaa144435380dd204235ea18ac4f501260cf42d1859f0eaa01444738933002e0f140b9805b024e5b7cb7a813106291446b7a831596260c5451a44f581260cf42d1859900a2138438988a506e60d9c8848554867b015c2af8051012613d419e8a5889eb0144049837c86df07ac0d043458e660dba0f3c8e1068a07c40f38ccc89d72c643aa43618a0e1462138ced70906360a12cc36104b235bc12b8de884b309641388d62804b00942fa44b997720fecac68f1883d331040f48bf680e7160c03942cd91060c3413d8093059a1fb20becc27039205f2253c31b080f18dc203415782ae52da1b0cde306c2359224dc49b0cde19b4743449b9cf619a473e4157856604944d54095812a4a5a04ec10301d1023e0ab808f0a3602740f14217864a024c028827b094e3bcc17482ef09360c6c7c584eb09722be41128ec71e2a403410b8e9c89d715a42b082330bcd12e60c2826e894f12e418d8093094d12e618d92cb202d12de0c188d8893709ec24d8a7c894f0144119894d2d85126e2ca820b06361fec7ed874f1185121622389ac88ff253c159895688fb024c15989b1135a1ad44d94437812627e44cb89fe881f06bc3bf4407a46a2392201c17313d50fd603d8966879315ac35e43bb853a57dc4f54073877616ac03985d4815b02b44b3437b85d60bbc1bd42b98b1e16447b0428f85720a3a1e1c9fb086227d21d6c5fb0ced0d8e0b988330ad5016635888ab00b10d1e1e1834700d626521abc04110f907b6afb829d02e5077e379835703da077c622434780e20f0a10ec2e5058a0872052c0a512ad0d0e51a831313f9016601d808100f2118426f805886530d0c55d43239b0e05ca0e2c1c51c4d0c7633b876c85ff3c940f88ce2855b138c15642bd857a3a3c0de8c42857b072c0df8c2e85730ae475281bd18c10ae60e58898855b1c44a2f86fa854f072c0df8c38853730e40df8c70851f0a3c7344299838a36ba147ce2d038a308a127c5e3219108c6281926c845316fc11481f103da32da114c5f31cb9089615b82b9057a29aa0fec60f203d06867428e37038a30b2014c0291f4905f60e181cd1835053e7198e81038a30a2039c3bb10b21e340528072827b04f42ac401780a2005c1b38373046205f4342814f020e08ea0a7c01700a20dcc1b3823100ae024c0d0814f0c0e3fb20d0c01700a20dcc1b3823103fa05f20a7c017029e01440be837306ce08c411a845d016224a402b8093002e0dcc2b1417d802e0dcc1b3828e829f015c00b805101260d9c1b98231029e085482284ad0de215643428fb908ba08ea0a7c01700ae014404983730f261e0200bc057002e014403080930e620d24b4482250f26053c884944f06f9005e0be90450dde12cc02880930a7e0684398834928c6005c10a939126b2244c15240178e62024c0a788a70a56442400b93ed054a093a0d0c76302fa411425686f109762e94028806101265b7c398834928c61eac11286070d9222ec0a786770a9a16942cc842307be197c040805b2dea25c40d0422581260d24a31817d208a12b402893910aa207f6342823a8343101c5f5417d82fa1eaa0aacf830df23de2099c1072dbd01868238061026608fa09bc0932f610186270813300c21ecc546406181265ec409b81330dd61384049815523aa478c2a8817d021203ec08185030a0a141c95581a11d6a5ae405886d703fa1c64030821522960c220fec0930e160a549ab821504720e9444041a182aa478c08186eb23aa13848288d9a82ab04cc37584e10126041c087846308ba3ef428292ab2d7202c40aa8719064601848c6821482ab11740878fbd0a0a4aac4438eaf08c604342158367026e04ccb5c80b10dae0a54385863b0d3205540d08a1f138a282446e8a14834307f40d08a11086e27020feca0d137a185c49f41a1870a43b44118829104e205c408888f256e49ec50c4155826627cc4ff89fb13ee21844fa413782661384702813702aa14149559041034215649a7840e8343055428292ab20563814820852b012604dc27081330e022a34375810f020606842f0867d042a38346cd41db87da030c2189262835b207420c41a19f62366a0aac13709c24b8c7de41378fce04cc09b850510aa3ef209bcfff205504d6081934e8267) (q (ReplayFast.packedGroup 6 0x3ce212cc0371e79095e01b8f0c84ab00dc7a2424d806e3caa11ec0371c01089e028808f806e023cb3042199ea207c467a42179dc2079468140158dbe0052032c10300c9084e081820f806e4fe2105c0371c5d069e16982d913f904fe4b18a372862282a048c07b139500e602882ff007222540f8809118f100e6028803903e2331465682a906d633d201ccc79007204fc3d48daa82273b940f28d06812b044c105953d012a45ac09b8959006e183c450895b0eee2144176895c8227044c04ac1a7041e0144014805712c6259404a82db007e1b1c362861d072603f47b2420f841601844b1420b87ea255a0d3c1a700b6255a104c03718b900c601b8030840700dc75041fb806e0b14bb941f5a4be574a0f7c3af0921078e01b8f4083c300dc49d86d31e7e33bc0f78e64839b0d440c488bd129e0ce4a92895e835325840d3c07b12ce01844b182c106a2121c4a782e51591061601b835108060b8411e417d806e296435c837c82ef00dc6fd416f82022c8435883e282af5b7c0904155806e1d520a0c03707b100fe01f8712825f00dc52c4065806e1e0201fc03702820de42f2803f02de1d8c2f185d70bba40dc0aa84dd204e12ec40286612dbe1a0c47b8101036a1834032812e82ab05041bc803702de55742f241418d1604843588d9a825333140f88eba824300dc1be40e9806e336478181f11e25038601b87550a6102be01b875509de0ca2049c037042a234c0c885990472175c396809304fa02b601b857b0602054c1a7408f811e3ba40f88cd281271ac42448d9a811f07944254079886a1b0a02ac17d00a901ce7298e97037e3c4202acc2700aa30c460f4055839624da01ccc791eca3de46858ebb02aa01ca01bc079011e014401c808f00a20c6c13d822505c200da01cd089034d00de047805501be00e401b8c531d8e08241018ce3042e396c04481211e4501e604780510636024c05681570dd6060c398876d00f235c493591df081e373a03cc08f00a2024c056818300f20ba46f5827b04ae21346fb40ad811e0c94047805106aa09ec05689a513661a9423e40ad811e01441598325086d023e07080ad006e03a4047809301c202bc0c180ad006e0c6c45b8192815f0384056808f065e0c6c009827b026204a411282e1015d03a6a4581e2815f00dc18d812d19c63b1c45b80ae81c303a4070831b0f7a03a40568037032503a6047832f01d21d3413d8141109a29f20a0c31b0f7903a60568055006e0c6c0f188e70521038601b80e8815b02b402a8037013902b60478093015a2d8c10940ad80aa040c047832f063620c43a6869a80ab01541b8899900a902460e68f7880ab015401c8037195a378460c8091015a038468d8141032637141058e212ca61f3c3e29683285a55ec8068e1a8283050410140ad815a22f423f414180aa08dc048c0370636014407482650325015630d80370636024c0c480550122083c41880e8812309ec18d81772801015618d92351f0d00e601c820900720404b6f80398e8600e402a8ce304f60c6c65f826d04aa324c66a81191815023e02b803700a20dc4074405586da213201cc31b011e0504028809100aa26641738b5d0071015602a81410e860244028808f04f60c6c049818502ef13a4174807905bd0156047831b2ef2024402a809302820144047818905e21d0c209409182820144047874304f602444cc88d881230504028808f0126062402a814104161d0c18d809102323fd41934091a80209ea02ac14100a2024418d817700aa0b9a0bbc14100a2023c3a1827b133209ba0a0c743013e00dc1c6808f046d02460478743013e00dc04881e30d0e0c8411b4091811e01440488683047d0246047809100a6050401e83d700f9050604f820b02821a2c6cd414180a2023c11f4091806e0244996817702823bac1138e9082ef00dc6998d5b043634aa0a0c051011e08fc34583fd04423dca048c20b006e3ba47c082211ab1023e0488743011e07840848dc4811f0244047820b01ee35641108f812876086475d4091811e1d0c04f80371dd2082c0848192811f043408483fd1c2500de01b81f4805b00b43c84037806e023c3ed8140811f015c01bc27b05de00dc0a08177061500de0fd82f505e60bac18d88bb006e23f42d18007114e2394331856f034e1b4436a874f24b611b201bc8bb03f60bd417982eb063609343a7807924b6023c048803726fa482405a408f85d607ec12680790e9e22ec17a82f305de0c6c4b78dcb26fa23946b4827b168206a4047424d865e07ee177836d06e223e40fd88e504f60c6c91a847483f70c6c18f855f2c22244447c837106da0bd4177827b12fa11d4247837a82ef05041b6814105de09ec1b8825906360504abe805082830bac03c814105de09ec126825904c2129c0fd4141863609840fd840704c207ec18d862b0282027c47381770523043c6cd417784c207ec18d814111ce0cbc13d8093061a370c05296e102ee0894578414184c20bbc13d894102810986177827b1de6093618d82e0833f181c2de4079ad8a069a02ac31b2bcd00e601c8051063601e4040819f00aa107437581a6835309ec5cb8b6d04c22cfa0d3c1a902ae069c166831b002604a20d4c1570636004c0d3812913fe024c16741a781260c340d4824d05220ad417181a714490b8e186809309960b8c51683370f59) (ReplayFast.packedGroup 6 0xb5c23c83752872283a0eec0170311051e033814705a602420e9c83b276628a20e1c82d113a425c4564185aeea0ea2048c1850122270c0cfc52109a22a148c34185802e26ea048c017030a14b44dd809113961c040308699138e067c4e2832f03862544b2289bd19920b5ca8c8f2313821b3417341c38122272c03089c7033e27140c281370c1e1c042cd88b30896070c40f86250c7619dc33a90e710e20cc43fa801700c226ecace835c8123005c4dd81d31152005c04880df047d024600b81850a5a074ca8389bd0ebe26ec2a1809112a2090422e8443173e271c2f691171ed9074e00b875f030a14b44dd8543137e074c04889510482591489989bc83a726fc0e181850a5a1cac183860f0f0a2cbc4e241c3802e037c11b419f830a45ac4de88b30e0204dc1be88510dee1a6451f89c0830b074c00b89bb00c206144cf834d05ca0b14b454185802e26ec03089c713920b5c0e1819f05ca0cd4a9e8185137e18fc3dc95d283a7005c4dd89c92bb2272a0e1c017139226ec16181c3139641c419b917e838727144e4819f802e067c4cf86df13760b0c1d482432269067e00b89bb116222d40c74197802e27fa0c5c01713f5060600b89f3062228320bdcc49180e09741044141802e0b7203cc017031208f2014c01700521bac009872d05ba1c62014c01302f65d7c014807909c613740308173249a18ec0a08311005201e427184dd0dd601840b9926705820cc412b83590e1a1fac12a88170d562b0a0a0cac715a216ec5674029aebe4224398807909ba05cc009902b066200a4290825306220c3c0a08a5f02462b2a014c01720560cc403c84e309ba01840b980130052587c19e81410262060c18784128053060418880291582048c52b4181856e41fa03cc4e309ba130c375806102e6422439893650302005c0cb8079154a4bb45534079831601e20cbc0170711062e00b873125da2aacad38a5080f3005c55b8ab5155a147c03c4181802605eeb0f84ea82830064b0f81548253467c328864d0df5049e00b823881c7005c0b982df044a396a04ec1030281016e00b83c8803b14fc0e9876d1fbe19da005c725032e002c00e8191002623cc3608b8b11450166b98834d033e082a02bc7050619014678b8f1d07fe2ee2014c54904ee480200bc02900a2005c1a48057046a0dac204801a80731b1c01f401780720144358801700b2062c190805b04de24040ee958f07dd016e0288017007201640c582b31fa2015c1b981290061016601c89410052014402b809c807300a402880570282040c09040178052005c1e2402980ae00a40ab80508053014414681e500b200a416d805b00660dac0c3838b00720a2c5e0832101c600fc2d18929272e0c0a071c0e300b500e602c81e506d6016c7e8802905b605ec146805102c2005c1c587e90d6208ec01f82890642484c345812718ca512401c82d904f6070c171412780a208ec04a86b100b200a416d87e9049e016c0f2817b0d3e005c1b5834710ee28ea02dc05700520e2c113402980a200a411d405980a22604132402980ae0794146805900520dac1bd402980a201642d183d3000e00a4146944f03ca1824236818080b300a402896df03ca0dac1b980510d6209940c587290542088c159855f1fa22394007913f03e100a60f280510d6200a4486805b024e5bd402c80572dbe086421d808f04da0dcc1438fd1044600e210cc0510d622434014828d0b460a24a4383d3000e0dac47282b283cb186c0f2823c83e300e401841e580a232b40f881e51c422f046f0412982520bfa0c5c2650512062c02b893882530864154812883170144132827d00ae0bfc1b3828b03150bfe17f825686cf0d9c132827d05122f047e8837f00a200c410c82ff0fc207c41548eba86cf0d9c028437f80a20bdc1b3c057011d0a2e132828904fa0a1c028837f05160144019805705fb023c29882fd117648f2132c051114a0994028887b0062234c4738367011e3f4401c436780a20d9c3e182b2806f00dc38744eb806e13aa08bc037022d0d8e01b83628a2300dc49341ed806e07b210ec0370439079e01b81e689eb00dcab54323806e0c8a1ddc037077513be01b873c83bf00dc0ef446b806e11aa114c037045112de01b854e829700dc0a544a9806e15b206cc03701b103be01b80ee870300dc1c044a7806e22e2248c03711bd123e01b85f8891300dc42f4487806e12a223fc0370d5911f601b8578800700dc001400d806e0032163c037058d11d601b877888db00dc9c14437806e2a3a20ec03712f1104e01b8d66881f00dc6754407806e52621fec0372cc50fd601b95b087b300dca3243d7806e240a1d4c03720f90e3601b883286fb00dc3bb437b806e2c121bcc0372c710dd601b8f0a86e300dcb0e436d806e56ba1aac03727450d4601b8b68867b00dca55432f806e35d2194c0370e890c9e01b9390862f00dc18b4325806e42ca190c03722110c7e01b8a82863700dc2bd4315806e3982186c0370ead0c2e01b8c54861300dc3ad4307806e1d62182c0371e6d0c0601b8f42842b00dc10a42f5806e3bda179c0371de90bc601b8d9c85df00dc6cb42ed806e0c1a175c03706090ba601b8f3285c700dc62c42e1806e397a16cc03718650b3e01b8dec859b00dc18442b3806e0c0213dc037189509be01b837484db00dc6784261806e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4510818f035228d4291815b12c606b400a84cd230e211c3fa835b068608ca0d6c22b0672037450b973d017206ae784898282b728a405e96f702b5063e51491cb146d01a651484c50a3e01a43d28a3680d328a47ca88470fea20f4407883b1f96147c262822b0672037450b8069146a056c05c80bd2e7a258c1ad80150b5a11041c2854907d64c22034c0dd142e23cc8e083290976140c034908512c5056eabc822a824741e400a40dd845603745148123031d0376115818f067203740ad8a2f08c2119c00a8c9f12c5056e0ad8963031e509441087bf21e1056e06e822b031e118c0d5801481bb063c20580dd18ae28dc0a3c15b09f606b206ec14701ba18ec115818f0672030c9b188210f7e057a0a3d1d51442037431d822b031e0ce40618431145e0fb4216801509be132c0af87b90f7642b440e814708320e74a8d40dd83fa28bc1158645031e0ce4061843101ba3d2a0fec18f018647541f68a210a4a08ec00a839f085a53cc1c284c71032206c4079179080207f41df423b8456063c06190ef0a0a1db436d95790f721f7c048959d2241063e0c789b10816315c31d9730831f26c411d82571452102c1158253145e063c12a425384a628a4232826512c5063e333818e84cb03042504257936208ec12b8a29085e08ac199834d1e990976199822a84af08ac11d8a2904ab5be451b4253945208ac00a805d086a133451b833b0aee1044123423b845626c411d825304aa01744158a3684ab095411592970dc605e45108963099603049b1881b215a5d6c0484255886610b44b18e590029094e517843104a605e420597612e11094e5178963087e094c5178963087e51d211dc9b10856095412b8a2f047651d44b1425788ce118402e8963002a105c51b425593620954233846100ba258c06a8a3684ab10ac517823b04a7258c517822b0182590451a881d1136205c432886d0c1e04dc20a8a36847708ac4d88463002a01748998a36835b030c0ad95630a1a13dc3dd84a3035908e626d8077249503d67d691d5047203d4a87423989be0e8c03b83e1071e46bc2818fe7258108ae00b89fc84130fb4218839f0b9a47fa0fad2c1002907c63958306835707d436c40db802e017400a81ab01b627ea0d8c01721a9036e00b81d113ee1494a9e89f5085a01844fe88c90362036c0b9875d13fe0e5c2ba82328363005c4fa81b11349074600b879a836310e44ab41ab802e00540d5895700c2468c4fe41ab802e01844fe8015088606ac4ff8617002a172426986df0592454a0d5c017002a110c02e89a500c227f42e486670a7214b47ce8f6d17ae1174ad092d083531c945c5801306f9063eb9d820a8303005c4fa405d9bfe00541d48243016201740c082c3031e06a436f94f710f243e4b51418fae6237fc058805d002a0604269863b031e1724aee8869106e4b4a0c7cdff016201740d8818080bb49bc00b84b3097e0d34907853f095a0174030809112ea0b941628081233106160378090816349bc00b834d097e06247cc4059869a0d54331972d00b2033c0584181a11206040c284931451061600a97610d1e258a0c0c181030a23cc51a8a290e0204dc2cd8058830b01843bd8a2a8303005429084cd08822a142a34015830a060400a8a08830b00545048017030a00540d5822b119e283ca9e80611406123c50589a706720b0c36f879b09ae2814b38879d0626100c3ae8a0c830b005c00a81ab0456282450781f1041254f40308a0d1406282c0c282c30dbe05643cd95d32d4e28120c0c2090455005600b823b134e00544ac8239140e114c11581ab141e0ccc8698a0b0dd6063c5068523252a252441d818106261f4c35e81d1124908ee00a89590472281c229823b1416063c3548a0c847708e400a8959140e114c1159527238508e611c822b0356283c0308a0b002a08ea11cc22b0356283c0308a0b134e08d61d4824305ae1b7c89a4015835608ac5078235141a005450580610926281a11ac0151416063e11581ab141e213c5028061140e2a147ca4015802e06ac1158a0f002a269c19c818f141a050c26b976b0e01063e00a89a704562334468818e802b08ac11c8235002908e60ac81ab0456283c506972f030908d611581ab141e1c0429683d902f213cc34c91670aae183c50182c3098610ac43686df22a21bfa0d5c253035608ac11c9043141608d40d8807b141108d612981ab208608d450541f184561abc0f8424f910e13f20d5c239049e06ac129ca0d0e3e54fc115424f802e08ac4d3823902fe037c03d8a0904970b0483d42418c461bea11dd4ef12b108e611592c5140d06ae115852d0e5606ac50484fd23aa1a2418341ab8456150c3af81ab076a4b34aba8a0a835708ac39582cb046a282c1258a0503561a649984235aaea08ae00b89f2844f4dfc39f4225802e1df44434209802a282c50382092112269c10cc3392a4908260f88a0d140e13b450741f1802a281c4678a0b2182148450281f10d8214443cf80910c4220142288751141d07c600b86bd0052283c19d84c5087a3e5200ac6f5140e005450541e5866e0b043ee401fa0e20b0400f418583ca280c50389a705ae4e2c41d90f903e2061450741f1940e2ddc9c541e5940607944d38a050dea0b5c0f88a0f0456248c3208a0883e30b5c35184c90dbe537443c90f922260ea20f2c9a70a56) (ReplayFast.packedGroup 6 0x32600a8487081e1e5c00383bd076e0e541858c2503d62fda05ac45b011a4954032808b2a12017c020816301a608cc059805b03c1028605a808d08b6019448c86530d5e02c4327950900be06540b1823301a601fc068846b0df6028205ac08d08b6019448c86af03ae02c4a84805f02c64b2425480950fee31bc23582da816302341d184df2a350236a848065032a010422d808d01a6025c05a9213019202c400a8d430746137ca7890591856177c2ec9325094a4f2c0a540b180ca02d4064950908b6484c02f89f700d2058ca9e823b0dba065c29486a3203e02c2064c16303e102d62818873002a116c9fe852d0a3a019404680d3012a542402f819502c61a342e18fb101a202d43fb8237048211aa05ac9f700d21a8c4fb80690dbe02c61c290fc811b116c0468503084a03ecab780ad836201a2046c45b00ca023445d8232811b108421284ab01f6154a032c45b23aa01040b1821508b6019495c8043074604ea03fc7f7012901960b1845b00fe0194058852d24aa12ac2108683015901fe03f94f1002a01040b1821508b61cdc046838103be04f41de84e110ae03ba046c07f29e200540208163042a116c11980952d0e024403780a12426140c9fe81b70ba21a0c2ca870b10ba08c4393808d03d902860488737002a01a442b930a80ff53c400a816302aa0194235807f0466061404a407f8082058c10a845b02ae0e040798103077a0ee462d868314e90196a78804102c6085404f845b00fe0344032823280ff54f451c801508b601ecaa987028083116c064801500fe0104133809480830104048850300fe032400a80b50a563834296816308b608cc0c780fb084a1a0c05b805f0142168c0cb807108d5063e119807f0192005405a80410a5638340b1845b04ba04443418709016d01fe020850308b6063c21183ab00fd063e029807f807601fc064c0410a563834281845b09be4a04a78803b2656156205ac0b51282010427985070a0a54f412b40b5adbe0812020c04104d102b622d921300d202442ab9507031e1c549858014808308cc02080ad019202d40568041048a058c22d80f701f61ac4a038553002a12ac05b92450d9102b622d8163048a01041ab80ad0d1902de01b81e7016e0edc1de81e918d102b6384808e802f005c05640af802e02ba0f0c01703c1069e00b81a683f7005c0fd4093802e024a172c01706c5087600b821c85c7005c1e140a5802e029216fc01713990b7600b97b285b7005c1fb42d9802e1af215dc01705750b2e00b87ec858b005c16240d1802e0342159c017072d0aa600b87b68533005c43a419d802e06720a1c01702850a3600b894c8517005cbc44283802e334213dc0170c2908de00b8236847f005c11f4183802e060a0bfc01702fd09be00b89f884db005c4ab426b802e0b9a132c0171349089e00b82e4834b005c1a74041848a116c90990ef002a0104119809500d202442e7806f002e020417282c5189d010600b82370082116ca9e826521de3f5400a8033048a484c0b1853b09e60694003803b006e01a404885cf016e229c45d8424834b005c0c883d3034a157c48486150a2e089a020c45b04ca00cc29d8041123e0812132c51504d5091622d921321de09942cc85eb048a16cc213426ba422108a132c26504d343bc22d85570e2a025400a845b04cf3bc4048426588b6099205ac0410169099607d855682c7005c22d867f139e503c12e80fb22ae0c9c2a8890b0956058c210851505d909762ac85570956393212bc017069e0bb212ac6dd0d46149c129c71f16e2495a11dc017140108ae22d91d50d1a08ac2d393110476085408096ba8477020411cc2330796229a115c45b23aa487401e8ae126563eb20feca8103960a620e9c36d1ee906b6366815480f30c3c03c418f80e200520c4c017065a05cc11986af031203d403c417d802e1e640c481311915004e3338013080605a40c7401388ca178c2718251002643040be86210c4e216c1d292eb07cd05f6128823308ca178c346838d02f9063e2f184e30d8214443cf9129069505a600b88c882b719141ee87a328ad04fe29786bf061903d60a08df704ce09ac1348dc51c4a5a746b840dd87c60052058c5030a2a0c1a034c22b01ba285c03480b12a7a22a451b40b184ba08ac06e8a1700d228bc0588963089603d44d8813f08aa2b847d681691e9904fe11580dd142e01a451780b112c6112c07a89b100ba04fa07ac01702b20ce405e817f110a2b843fb40b1802e01a406e8a1709e6117405884df269e03d489640b181ba285c03484f313620244115801509aa0ce41698c3f299101a61158069145e24b4514406980d226c406e8a1702b6033c058822b146e4b14514415b9452063c510851f045601a44d8866701ba285c47a88f102b628dc19d8f95107620f441f884720e6203c8bc87f520de41c4373916509ee1c843918a350ece18ec323911f002a0e142a4844108021a64307858724e61ffc28195c71015063e115818f12c62514514418f80d226c406e8a17019e056c51b845f145214cc0c78015099a06b41ce9079107620fc839822b20de1b9cac841ad899a08ac19d80dd142e033c213863b0a4241d20c7c22b01ba285c067815b146e0cec22f8479145223cc1d194c307e6136c11c84d10c760a0c36d94b103a5056eb9e805c80d3005c514822b0672)) (q (ReplayFast.packedGroup 6 0x8cc018805b062626cc51588fb0afe54a4034924d2ebe01643428ad71432060c00a84351b9100ce04880170466037c0208039007600cc030806903f60c4c4d98a190672030c01fd5a52b3500ce0198030807700e4233853b0122005c119803b23c6484c05984e100c2042408185010a0a141c0d2949d055209ec175804501a609f4144803e808b08a4343828e807700e4233853b0122005c1198227058a00ec94b813509be43bc08485010a0a141c018949d008a017c0dd86b107c60f8434184bb28e1017e34381332a29011602d8091034a09ec15480e90d0e2f04039403b858a089c0348039002e07440488233002a036c2e7803b020203dc02f9423043a22ac431403b834a01a404880150b9e0b141138071189e31343438857015d00e60208467002e074411980df22d62e7c00a8227058a00c43ca803b01b600e201dd16b008201ec18781730eba069432d97a51e1d00e6154826506be0602019c07b062628e200bc03904661ac4019801702060a4201cc033002e040c09082328067005c0488103021208cc34380331782174c018836f12ed00ce3438233002e04240188103021e00cc35883e3002a044c10b83bd091100ce1198213002f08cc00b80330cfe1a1c01c803b022a03cc0188091113e01140e580d8808b344c6e082211b6100ee01c8017032608ca01cc0330d12005c11988ff0402026a019c233002e0fe404e8232802f08cc3588017020e0844590894102de1e2400a40178466005c1728030802f00e41138039052a005c01d80f701fe011401982330d62142c00a808f018e024c05b40c78a8222ec17c816a811f1e9ca7a80e08073005c119803b0066150404794f5081a00e49ea82fd0a6222ec0a982f9094d023e00b81430465005e119803b01ee03fc35881910d0e503c2cf83e3002a005c047840d243225a414481530635023e0478090802f09f400b803a811f01a42e780d8802f5bf407b80ff04661ac434383e300ba167ca07867f03222abc1138167002d00ee01d8689106a044201dc1910466031c14a80f1021a23bc01d855f011e034409f892081e3044434591f12e92089a063c233018e157c47781110d1647c425784bf0e320b1425b40c78466031c2d1892927a9031e022819104660a8407883d30b32023c06340f18466001c47293d4818f031c06884af097e1c5c17b82c50259023e0478232808b08cc358957d01e20a1c14980450f520f4c111855f02960544047c00f11ca023a0a8c0452afa0a4c078819101a212bc25f862f0285052e07f80f70d920f8c05b801482870b1417f413f897a12bc35888ab07bd026e08880f7020215043448687046647c425784b5097a083c30088bb1256001c04d83e907960bec28d83df29ca3aac316413dae56005209dc3e5002904a62238431142503f6135832281df0a5427f40d382c207fa01bc3e3006e0052068c13902a103261108c84814f501c00a409587460052041c26d014e259c0418095011a1b9c19b82c101a5029e053894f0672020c04a808d00c201a436f877505861fac3f788ed1f9620dc4ad815f21a202e47d68014814f020c030823500d1020e064826d12be259c04184ed12c9020e06880c904da2284041808d218225744b3895f2df2256c2778015067a0d4c07e85491eba1a6434481548107034439580c904da259c4af8083129e5e04835813f12b9020e064826d12ce034407780a712be020ca4d895c81df032413689670dce0cdc15b80d384da59dc4b340d1819209b44af80692d9e259a064c1cd04d902d626f8014816304dc30787010d323f141ae86db0fde1fc48df883710d618ec37e86750b9210ac050d1d90029025e215844303e9023600e896080b3178c8cf86eb09c6376409486c5055a159c3974025803a123c119401d803a289c02c801b011a46e451784cf0316148406f8097135e01741d483af04860b5c8c3883b107e43e441b90ad0dbe11dc6ea94dd074200941584097803a289c02c801b011a46e45179529031502360c5801d144e006c02c872506620d344d7952900d204fc50f84c5169100962c08024811704dc380859b21ce0eb48ee401d803601642969645002a1c0434c8061145e007443c8bdd0121007600d80590a5a022c4d7833f00c228bc36f82c9026e1c042cd872511d63f2c87c815d1fd60abc0a48a150486007422e86570cb2101c5df91d50f9207fc13581310775016604689af00b2006a046c18b1462025c51782d7028614e436f80a1143e11cc046930707622d9443c8067002a0e0c27284631a7902860c58097145e050c0ac8224812f006c0308219144d023600d8061145e1b7c1648f9725f61a643808a30811717bc02e4081831608cc136405f80be042423391e3269e02043468233079648844724081a69e07e41e5892a80ff14a4129405f8212017a028c4b900a1017e9a78238808301fc04a823308b601fc04a81630082017c04088bb122e04241b240818202085203fc07f002a020434196d68103058c020805f2a1201fc00a84df0746116c1ef93110b4208aa03fc05f00cb0ebc06f808080bf017c25580a080bf02c400a808d0ca6193ca84806500be065402081632a7a116c05084bd0756107c04586830aa2495428380b5019208cc04a809700fe02448ef817503320cc416d82bb01a21bec23540d180d2134c2e78b7b13ed) (q (ReplayFast.packedGroup 6 0x81c0f980ef03360b3a077c27d092203ba06dc0730b4a012470680e5275a009402d801b0c2e024406d8187040e52740d78eba8403069c706852b01de210a0ffc2d3047507ee15f8180834f38342d2804901ca4eb411380db0122069c0c381fa83fb016c00d41fb8d9602420f8c01b03d600c20f6c18300b907ae048802500d2172ca47409b8136006a0d4c03f086606a20f4c5b70b7213042a0941f05562cb20f3c17900b904165cf81052085078629680a083bf010402c897b003500a61a88028832f02d40cb41dd8082006a0ebc16f0aa6140c0678423097a59b20e8c66702f9073628185150611072e63b866f18e5034e069801483871a1402e41bb9b82385c0df8dcc836312bc25e8132835716bc23d405d812201740ce80c716ba2d6caa7419d9c260674221801a833b384c222805a80bb067400d805b1c261124219819d0036017413781a9808206020cec069035606748f4803b0cce384c0d48129036240440d68207012a024421382df2af506c60ce8667062e3f9a0d4c19d062e199c0d8419d8cce01a401281ab033a06a40d8cfe7092906a601280690356067433394032d2e17fc0d441ad8cce04d20d5ce1b0b9602420d4c1a91c2604a421092510129067611e85930b2a06720d4ce130ab2110c05a41a1839602420cece210e7238920cdc4291be5046608c827f1815065e04a81130259028604d80a0802304cc008801480bf5a64ae7805e831f02d40c74193812a044c21341438b42050a0c8c0950265063e04e85528317031c04a8014831300548b0812c811b05e445e401b803602340c4908900d1062600d818b046a023205ec095084502360c589af011a02f419c81aa81bf0364010407d81be01f20c2c0df08e105fe06f846e81af037c06b417d81be08fa0bcc0df03b9044606f817e8107044404141138226020a03bc077010501d603a808282eb11740414105820a020a087c10f0105040e081808281ff03fc0414107820e020a079c0f301050426084808282e7119c04140f981f2020a085c10b01050436086808282030404041416f82f2020a066c0cd0105033e0678082815302a404140ab8156020a07bc0f7010505ae03381fc82cf09443744163807618f20b0c5210b1105760ca832a82af0d5423e41518b0a0ae2001c03b0005052e01d8624828f00ec314407d875e01f20a2c3af0725050e1d78398827f0ebc1ca4135875e17b200ac3e7002904ce1ef8014825b0f8400a412788ae0052091c3cf002904561e880148227116400a407780ee005207ec3c7002903ee1c7801481e3176c00a40e98bc20052071c3cd002903861ea801480eb01d400a40db89b6005206cc3a70029034e1d28014818f138c00a40bf80760b1a05bc313006102ce01d881f07b102be0d0898f0396222a056c2490921029600a85ef0105027600a84630105026e230801480bf017c012407b8e3a1c7c012803b0f0901e601d86ae803b19240a34013aaaa546401286990e01003601d800c802300f427a8079002201ec7218013021200740aa809381221afc1358069051a527a008c52f00f601ccb6391b7002249ac9c9849701fa08fa03dc03d00f613d2047c915053d01ee0d68079a5e22e3c43f83d1007a00ec3148eab25e201cc03c86bf23aa01ec1468df70212077203dc6bf04d501e60a084db272a3bcc16c40738076081c3e3815480bf006403440459cfe06f4758403f889209ba01dc2370026049a01cc0fb010500960128039136600ec45e8a38807700ec0128197007e093c515403f8ebe011201cc159007e00e41b48a2a807300fc51c86e7032e0cd401d804100f6051450c80bf2036005424e8038807f009401f8a2b00c202b201fc03b007e016e0098082807f065c19a803b147a53bc50c975f00d100ee0128a31007e286401d9565147100fe02d803b807e00ec515405b946228e402d81c31455016e02d808309e628c451c8197049626ca02ed54300d1016e02d8a3114722a240cb405b807628ac518802500b626cc02e845512f5016e030806929de065a02cc455002900ee518892d032d00960cb803b1456060c0ee8045125a0092022c197258a28e201dc03b007f018403486df09ae065c19982c1226a1dd468a8fc504861fbc16c8699215a535414c403b832e28e45448a31008201ec06a8a188033062400c86c102e61afc00996df00f202940be40198026055411b801880730e7cbb140338536053a014c6fb100a0d1200bc5b30b5e109a009c233012200e401f801302e60e34014819b01c5004e01f8013007200cc00b803b008a08bc47140458066004c01c803f035200ec022809105aa1e7c27590530d321aec1989769237e1b6c7e24045899e132450e403f802600cc00b81a50cb60672009c0170026099201dc06900162c642884013807200cc048801704de05a40d7833f0076069411d9275007e01a406190c1002606044fb8015067a56d41c28ea2807f49d40af80691f96004c41d812280770cfc0b4803901221c9427580452c3e00fc03440398122005c01c803b0e62099419f804502be0cfc3dc87bb0fbe1f54acd822d00d218ec92640458172030c0c086552a76152a01dc017007208cc15481a5012208ec0cb8265035e3aa45b3864b284650aca0a40398066024400b82330072069432d824d062628e44d98a2b0f6a459201cc033002e) (ReplayFast.packedGroup 6 0x8ec0fe801901aa060200cc1dd03fa010400d805f00e609bc029844f00d20064165401b8082006c0fe405f808207f402f806d03ce07740c082dd221a47544fb405f83fa384c088804103ce07740c08053047601ec05a805f00d2484c5e882dd0c9212646a78f73066205940f48665064d017e02081fd03ce05ec01281dd0302014c24f823a808307f402081e7033e014c0208a2d067607f4215807900e6284c32490a10946017a03cc19f00a60104516943103f901060ee81fd00a6010450d8433018201e451280a1013602d42ac8d4f11264cac3728090814301b4886407983fa077402980411436030429580a1256620843d080ea808301e401281730a56475405080e300760102071c33b16d6038caf0840281c71a64363806905921b7491f405382fa07f424780912e5a082c1a687312e62107438480e301ca014c0d3417d836606e40be819f135905f60d981b903fa511439894ef00d205f495541b983fa09940dbd6fb04dd06ce030806903fa07740d981b729de26a20dbc1b303fa0774a0f82ab08661dd46a787eb23a2026a0d9c1fd03ba507c1558265003606046a78439013505b63eb81b302da01be28b806e80bf5b0402f41b38fae03420d5c0b50ab106a60dc94510275069e56b80ae834702d409940d78cce035a0cdc6670355006e0d4801a80f701ec00d405f80be006a0cac66708f505fe333817e830b199c29b40a18142006a0bec1c3003505ee0f0801a8033006400d41778cce0b8a0b9c4fd003501e603c801a82d7199c302415d8cce0eca0a1c667202d04d633391fa824f199c1eb41238cce5a5a08ec6670d6d046e3339018822f199ca4841158cce0cba07fc667292503be333947681db199ca3d40e58d06006a071c6550035036e333865c81b3523c12c40d7a63a11ea066c0690b96096204fc0d9036d00a618882d903b200a2049d42b1d163af40de8c7a810b0fd40034045808a31ba03ec10901b901be1d580cd0845019673f8eb1037e3db202dc5b501a5010e0c09681047500f608d828109821c1c135400f8c8a0602002c091000a048c08a803f001e02ba018c2bd183a0714720400f807e00140718115024625fca4e8bd909ce2bd2004ca8102d62472002c005021e001404f8178800f29f415282d8800b001c02d8009000e1a2c01e800500d252bc0484009800a01a48eb957f0121001e002809f0856001c09a800902aa07c2004c13500d2006c2e484d307061a642d080ed257e051441f8009004a4e9ca9040098d9a024a003c1f9000a01a4269800700fa10ac01f8383001e010c10a81170c1e006c07685c90d3219e409a886f10d20c7c404883705b20efc15284a3056a4342002c007007e00240078043022e0012007d123042a50cc0834005803601f4004803f000a010c01e82150b3a051424b8091292217340db847b1501002603e803f001e1684072814500121b1ca028084801f003c04f805b01220064012806f03f2019421b400f801e00f4002801b007e02442e6803127c605142ae81b7150100c604f8185007e01f4007804301fe07e423480d70036125c1c8802501b603bc15480311ea2367c7378cf51a82184c09340ef89ba11e429e86630cb211ec0a140db85ee021206bc00f013e03bc06b80cf08d1035e0a9803d000a01f401f817105ee02440d9808527c6051402a85a105460502042c37905b21b1c151400f807e01f4007808501ae0b62042c08506f1035e00d803f030e02442e6817d021a04fc23c84dd293a475c540408584a25014308400f801e021417b96c501b5021627482d901ae0a8a007c15d05ee0472003c07d007e001c0429123001e006c0b980a9012217348eb8ca51b7a38546b5817704e6068a0b9c00f01df027c0c2400f800e003a03ec17301dd003e007805b01ca15748eb803f012201f40db80ae82e7011c246813e81df011c89181ef24e600940b9809100de03ba0b9c047027e122c8eb809f007e016c23c84690a7a050e00d810d01221734a4e8a8081b70aa470140b3801a1964059409f813e006c020842b0706036c307859d01ca05140238497201601a434c80ec8257190c11d412784e60c6206dc12b0081027e3578041813e006c0b98041004a00fc344868b012201bc0938043022e182c06d412781ca1684077c06508d5036e0ca80250a760014003803d008e11ac2d0814508f214ac06d8845261601a206dc2d92d7a05ea06bc6c70285014e02980d6813f036c012842b007e0e0c04f8043008e07440ba80ff0122173430b85290cf2219c4079055080249ec1f686990302402c188814527c615f42ce80ee81db17249488e1c813f039409f85a10a56136484d811f01da027c86286a0813f00fc072859d013e036c01280ed062216842be91d7021e03fc04885cd01de1ce470c40ef9a0a3a0418c8d5081db009430b80ed02ea06040488645041103b6012861701ca16748eb806500da31c42e68090813f00942158383013e041c30b8405102a1e8407640db804a10ac1c180910b9a185c37094fa8103325c0c0403f807e1f42039c127003500fe70681a70d8e024410080db007d01263f1823a807f09bc2688073004a169402480e5040e00fc040844707ba056c31d81810326044c035c0391c2500fe039802502f200fc0358e13281610da06dc20100e6069c01280911c1a1b1c15f80db02f2)))) (q (q (ReplayFast.packedGroup 6 0x3302018c31915d2022411480f710a600c201ac58f028100be18f8263292a0bd2013c02701da0024049804b01de009401e80bf01cd009e076803b03f2012c0498009005e074403a8117004d00be2c7858d1ce5009e0138e7319ee050476a4027806a32ec7208089005e028c0134035806a1f043e68ee5004f17dc10d822103aa0224642885319810026004806902e60242004c03705b2061c03a80a1012600ec0488073018e00240029373293a0192004c09100e6031c08b81a903a201cc0508027021a043c004403780ea0284049804b01de009401e86ab0d4a01a401b859d046a02ec05f82e104f2098c177949505e502ee012803d01a100de012804b00ea028404980ef007a02ec05f803681a30c444fb84dd01c21e9a05fc6a500d21aac0e88251064a52543d389f7021a068201bc075014202ec07186010be2012c012869d0b52160404980bf04ea09e4131803705de046417940bf8076183c7388e3f11b60ddc0c680890f0502ee02580ef0076001405d82e104ee097c6bc94951c9502ee13a826080eb01d42ce81b30126045c0da809103a22cac08481ba80eb0744076803b03f2024c025860f004a00f415a8091025201d4215807b10ca21bc4348817212e1f2c07e80bb04de02740d781ce80eb14a40b4809100ae01ec432886f102e425c05f814f00e603740d8807500ee031c07b810901a204cc132809503c206020a7c0e71cf205440a74129807603b40fc8093022e06fc0c880c101ba01d403b812902ae0ccc0938f528253037403a807701ee042411381b101ba504c0998283012a018409441bf8122024c08b810d021e06d400441a181220b6418883fc8323024407680930096045c01281a105b21a9418880e700d20c1403980c703224a1a0d0c0ed007607e40258251034206cc7ad8e7d1dbe34042c681408343094401d809101da07e4049857d029e01cc013c02701b9053e76d8cfd1cf205060448ae88247016402140fd885627dc5b5826f27ea4e9c089849d23620602073c0e704ea32ec73c83fb1ce5039e18f8037062a046413182f481c34264a4a849080af030404d817700ae09ba049c0ed012502fe034828b1b8e2dac1374093824617fc2fd86010ae6164c02581170076046c0ca872f040e074404980af030a3bac68683011d163d9c044859104ea2ba2057c11303e9024e04880051c8607d40c280928097024401e804b0246046c30085fb17d22f9c7c28eed01ce47aa025c03b007a012c7be8ebf040e06fc746404f80d205cc7be404b822e06d201ec22702820a5438581870e1a00f40258091293a02ba025c1d10212043402e403d82820a543858b6d007a02445ec8b6d037e508c5c0403d97b2068457a403381ca078a016c15b0301009e0848e12800308d40298239007607dc0f981cb017e000467c8e750b0a009c07b943b1a8a3ab404381bf0059009e05f842b0b8608f46344001807608e40fb81f3039602fc0008cbd00662fec013804b009e477c6614033807607cc0fb80bf000232f411c82370395000601d823903ee07cc0e58211017e078c000808700661614016831900e606fc0e4827504b6053ca1d80fd01c22df474d8eb9007a3a4a0a7cad7054d00ce01d81f3017e3a22000c03b047207dc0f981cb017e170c0008d2501ee4f1c0a78090800300ec11c81f703e6072c05f81e3000209cc13a803301ee4f1c15380908067344438d8d568003161401d823903ee07cc0e580bf15d20004013803317fe042468b4033817e170c07b93c7006602420e5c0a1017e10ac2e18f631a1208b40298585047e0c645748d55000203dc01381ca847f078c13982751b521c6c7bf423d877a037211cc03b046a170c1c1842b076e037405080bf07f607dc0f98d09197a08dea1d8cc3037e024211ac03b03f1015e04a81a28037006c07480f100ad03fe2ce80ff036607d2119c073012102c605a80590465022e296806100d20b2426b80b106620d540454233812a004206bd2cd05b1006606b8018819b033400c419b83360062021c043003102060408018801f003c00c412b825600620f5c1eb0031076e0ed8018832b065400c4013802600620bfc17f003108c671a80188397072c00c4185830a00620d6c1ad003107460e88018816302c400c4097812e0062094c129003108be544801882b7056c00c422d89360062115c485003105de0bb80188453171c00c422587ba00620a6c14d0031073e0e7801884472e1400c416b82d600620aec15d0031087633980188433590c00c4217a3b600620a1c1430031084eb2c8018826b04d400c4211a8360062093c1270031083e41780188417555400c4209a9ee0062100d1fd003107f699a80188247048c00c41f18ed2006208ec11d0031046e08d80188197032c00c4117822e00620f7cb2f003107a6338801883cf530400c41e1a84a006208ac115003103fe07f801881df03bc00c40ed81da00620eecca9003107665258018838b20b400c41c3a0b600620dcd1b3003106cea13801882fb468c00c417ba17200620b9c5cb00310596321801881d7186400c40e58c2e0062071cffb0031036e21880188183110c00c40bf8cde0062050c66d0031026e223801880f719d400c40799ff20062039c5cd003101b62e4801880bf19e400c405388960062020c0db0031006e18b86b301e202fa00cc04100a6) (q (ReplayFast.packedGroup 6 0x203c0b08383108221ac00e823b003e031c01b8133027605fc07c810b09e100de2e1800f042500361378041001a01a4267809b0a42371c41f883701960242006c01d0ef608ea001c26f01361484024863b00a601a46e3884110d6000c307807a800705a400e823b0092195c32c805300d209bc267801f004a026c2908dc7107e20dc0068003008600bc0208361039a05c42118179006e044a006c6990f92461416c400384de026c290805300d2371c41f8837107643e400e823b003e009439286df0092196432b816906621dac00189f715b20b643e4815521ae058a001c0030019014e00e823b009218ec020826f09a2014c8dc82250049014e00e834d047501260218041003a5ca411d4043803a08ec020808d019d00be1ce826f276a20ec40b802f0302003c952402f84de4ed441f9179073a026c04a84cd005e0242020c0490082010c0128081003a08ec030806900020b2401280e51e4a012e08b818102ee007411d806100d2003c9438231013a3c7a024c2650082010c01280e50002007411d806100d214fc02484d90a560b2430187b9187605240ae8f248093010402180250a52007411d806100d227dc159820b009204440ef4049803a08ec03080690dbe01240338bc68093065c05383831019010e0b4801d047604dc0a3814b0cee1c9418e87010a5a0184034826503b6060432c80b30f9227dc9a982d88083060c021826f276a2104435883d20aa203c41d8fcb003a08ec02086eb013614841328e13187613e427d8049004a0004072873b0e8210041c289f709ba0532024c01d047600ec4278005269627da021c26f276a20ec7e5809b04ca060c70981b702263fac0c0404184de026c290826500d2007c6e386df004a20ec41f803b21f220dc8568183059237547cb8e13023e1a640028dc313ee010439a82d880830a64121833f055d00de137809b0a4201a46e3883f106e082200ec01d008500be039839a803b00bc0c08037003a099406a816e805f00bc020875f02563dcc0e88174805f00bc0ba805909aa5c1c048402f8c76010402580690092071444d886b02f6079c017404b8ebe04d45cf8025036603947b840498dba1bd401280e500fe47541454041806e1d7c2158053018205dc0b7809500922e7c05880690dba012c1f88057084e005c020405784ca1d7c05c82a902be3e8410b404b8182014c21580568093030405a817708560094072804900d215448ea850313ee025c31d8254809310ac8ea80250e3e0394000803713ee204c16c804b0d8a0122025c177018205a402580f1023a0304029842b07e2015e01c80bc809705dc060842b00ae479c0c54049818210ac07480571c1a03ec0474037809200dc21580c1035500de3af803704ca04ac025802501ca431c027c89b10d601ea025c75f009200dc1548737005a07c40484049806e09948e5826e806f00dc021c26f01361344123883b20e6071201ec0590aa6140c05e4033819e00cc28b81752b0a075a01bc15303a200cc0bb81810682070c04e8e12806705d4067975303ad00be2e180b0805b00948218068805704dc38091e9120a183c34c842b0c7607a2013cab101c5007e034801f0e6e009c0728f25023602440b98f22804f01a4161826f00d2026c29480e51b8e2104435809102e6017a00fc73700010026023813e800300040488009004a00f4a1581af04063afc39c8eba8003007c000800900a6009401e80270012009414282968003007c00086b1007d000601e8025001200dc048802f003e03646f78073005600140e980150002040410a402b81d604bc090894b127d009e00281d2803f02440138009004a007c072803d009600bc0158293083627dc0248033008609bc71481130059010e0308123013900ce02b8da4805700f40128009003e03940f1803b05b2009c01589f7006652a42b081f3017500ae16c80e52531009e0048025003e00f40488027090200ac0728069051605cc7bb402b8012007c01280e50122009c024802b1c5209bc0308043012a01640d1404980e62d3a017c0c700e60362015c01f01220094015826f00c20122015c02701220024012801f01ca00ac0c0893f24ca044c0dc402b82b60092013c01f13ee00f4004802501ca078c5b581eb09ba09bc0488529044607440ad8181012a044c099401f803e00f40128091004e01a4351804e804f024401e8009004a074406c8def00e604f4063810d0265007e01e8009004e0094015803301ca078c18882d90546090c01b801f005d00de004802501ca078c01e81ea806702443d381eb019900ae08f803d0012009c2d38025016e0244015831105b209fc01981eb089a287403087e3144900ce0f584dd2132141424892bb11021bb41e0402b804a00240194027804e12040158293026100ae0048025007a074405b820503e603940f1831105b209f47c182710ae2022401584831b5500ae6d08efd043e00aa013c025001200f40138037009701a4012809102e6036201bc7a701221f8c017c19f144a018450e40278012009414982d9062200ca004c03b040e024c02580ef022e00ec03a8009004e00142ce80e30c02019418a80ed005e00da032c0270b3a038c300803b00ea001400480930096045c07681d100ca09d401b40659c82088469180391b7900de0e880910c76163c0188ccf019203dc4298bf9037a) (ReplayFast.packedGroup 5 0x6001801f001201840e880070e6e0274000809100d20b54028811b001a550a004c1d1000e007c01b80e50012027405a8091002a26d40098a1b032e042407b803c802b000c39b8001003e02d429480e50e3e41c40b2889711364154435873b043a1a642e1817303464644034400980060394060800920e20594027400983a2001c00f803701ca1cdc0008091136a004c50d8175001200540ff8050802b045c01340098006074400f80b7018208cc0728037136a004c50d81750122001c39b8f691eae0ba467e811703f2081c1c38311024e00c473c400783a2000c00480b7000a00fc00f80e50e6e040c08480910002005405a80070e3600a418882d9053a0ccc017811700b60102017c1b507b500a623a942b08fd001e0018737000202dc01f8007008e021423c801f02ce0b6414f8091002a02d429d80e50666527401480db005e010610a82f713a100be001801f0a5602dc00a80b5000a14ec01b873701fe05744d481fb029254ba014c003016e001401f8044802b000c07280c100e6017cba2887080131cdc0e880010006007c05b80050c7200fc00a81450012168400340158006007c05b80050c7200fc00a8029010601dc95a8084805300fc055947f010900560018015016e007c04880b5000a18e401f803701ee14248b0818900aa034c04f40158006007c0c785070a0a140c05a80b7000a00fc0728737007a02bc04a80ff01ee03cc00a81e3042a165c2d7802900f1009e2c98194803f007c39b80270dd651c4017804300021cdc0208003016e03947928103021e00e40848ad71a163dc46ac8c791d76030401181c10a89010e01b9444805f007c37594710c765b1419880e50e6e00bc0ec88710fea010c0208e20808757b40014027803e0744001803701ca1cdc00081a50666009c7a88e030a2e2ac40d98f53030a043c01c8424804f000c01b80e50e6e06941998f5106e2009a020cab1036500de00180e50e6e000401b82c11e4900de00181d1003a00bc0b788e3003e1cdc0008ab1022e06cc3978a2d01c618042fe8153059a090c0f2402f80061cdc00080b701ca01747108df7021a081c60c8dc5038e024200ec19f0005004e06181dc801f026c709400d821e01f2001c01d0476000c03080690082003400989f708f214ac04c800d003a08ec001806100d201040be816e801b000c020801d047602d40068025026e40e492a860f02de01640f78180801b000c05a8041001a01640e881d6801b000c00e823b00c201a416481770e6e00040728081013a012c78e4003808209bc04d802f00060034012800f006e4a52007c003030209bc007890e806f03940c0826f107a))) (q (ReplayFast.packedGroup 4 0xa007d593000500360fe800280174be4001400985ae000a003c1d1000e033c01c8015001a08ac7094007800200ec0488025001e0424003800b032602f400480dd007e069a004c0171756050c0e640078002003c081810900760244012800d08160304039800700120c5c0cd400999fa31b46a3804d0046021c0624007800200ec04880730182003c0818109004a14f40038427095612f425d8063001200447b54009884a109c003853d0012004c2ca81cc802301cc0608d470332081c0f9803f044222fa007c015001e004200ac00123d20092008c011010600344d688e302da067403b4011820200040488025001a003c00a89ad020a14b40c781ad0021005601d80ab015200cc09c88e3004201bc1684013897a12ac2c98018802303040398012801b024400680c100e600447b6401380e231b2008c001001a009400883170011004600681d1018201aa006c159001a07b2005c001004a025406380110dea064c05e816b0a06002c00d400d800202d492a80248013005c0ca40078962143a000c003003e02dc0728007000208340fb81e30622003405a81d1020e040c05480ab01e60404004818f05b200f409680db015a235406f400d81820744004c001020e040c709400180120004048801f00c20304072807300be21a441b90df00d1) (q (ReplayFast.packedGroup 3 0x5400b80070076000c0348b9f00c2001450d93ff144a0e1400980908007001c001801a800f074400380168007005c00180148003006400b801503a202940b7800100660024036802b001a006e1008a1a801b00640e8801702de000405280c10019006600b852d0029005e00e8019002e28b200cc1d1002a00640348009012204540b982271e45006601d8015003214443608251041a081c0fc809115de06bc01d8e91198a3afc01a8e3680330054427813105b200641788125003a287200cc01505b246e41a6818301e9001e0ba80068003000401640038116000a00bc22f0005005600080248027209400140118f0e) (ReplayFast.packedGroup 2 0x1002a005c00192548003000400b81d10139000e00080b5002d000600380010006001403686dd001621e441b820f29d626a2002c0070002000c002800f1351001601d8007002a005c0348b9f000a4ffc0048a110022035a004c2190007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36012 : (runProg 6 (evenMask 217) (s36012,get4 s36012 0) p36012).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h27 h38 h64 h76 h78 h84 h87 h88 h93 h102 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u27 (R u12 Z522 12) 27) 43)
  have good : Claims4 f s36012 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3652,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1131,(R (R Z5156 u14 14) u78 78),Z1131,Z1131⟩,⟨(R u38 Z1964 38),Z6746,(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R u113 Z2714 113),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3863,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1337,Z5477,Z1337,Z1337⟩,⟨Z2155,Z6886,Z2155,Z2155⟩,⟨Z2872,Z7479,Z2872,Z2872⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4186 u14 14) u78 78),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u93 Z1513 93),Z6044,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2314 109),Z7024,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3076,(R (R Z7732 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4810,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6398 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2524 49),Z7218,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,(R (R Z7850 u64 64) u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3688,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z1164 23),(R (R Z5180 u14 14) u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2043,Z6784,Z2043,Z2043⟩,⟨Z2762,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R u38 Z251 38),(R (R Z3978 u14 14) u78 78),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1356,Z5642,Z1356,Z1356⟩,⟨(R u43 Z2216 43),(R Z6925 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2957,(R (R Z7538 u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨(R u12 Z463 12),Z4366,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u93 Z1550 93),(R Z6108 u16 16),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u45 (R u38 Z2331 38) 45),Z7074,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨(R u45 Z3117 45),(R (R Z7758 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z908,(R (R Z5058 u14 14) u78 78),Z908,Z908⟩,⟨Z1807,Z6542,Z1807,Z1807⟩,⟨(R u113 Z2556 113),Z7274,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 (R Z1253 u84 84) 88),(R Z5204 u84 84),(R u88 (R Z1253 u84 84) 88),(R u88 (R Z1253 u84 84) 88)⟩,⟨(R u38 Z2060 38),Z6811,(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨Z2795,Z7418,Z2795,Z2795⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z4137 u14 14) u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u27 (R u12 Z1419 12) 27),Z5800,(R u27 (R u12 Z1419 12) 27),(R u27 (R u12 Z1419 12) 27)⟩,⟨(R u107 Z2241 107),Z6954,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2985,Z7588,Z2985,Z2985⟩⟩,⟨⟨(R (R u12 (R Z586 u11 11) 12) u16 16),Z4696,(R (R u12 (R Z586 u11 11) 12) u16 16),(R (R u12 (R Z586 u11 11) 12) u16 16)⟩,⟨(R u27 (R u23 Z1590 23) 27),(R (R Z6232 u64 64) u128 128),(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7151 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3182 u64 64),(R (R Z7793 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z997,(R (R (R Z5082 u14 14) u78 78) u84 84),Z997,Z997⟩,⟨Z1859,(R (R Z6599 u64 64) u128 128),Z1859,Z1859⟩,⟨Z2626,(R Z7304 u16 16),Z2626,Z2626⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3818,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1315,Z5309,Z1315,Z1315⟩,⟨Z2092,Z6858,Z2092,Z2092⟩,⟨(R Z2837 u87 87),Z7456,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z354,(R (R Z4169 u14 14) u78 78),Z354,Z354⟩,⟨(R (R Z1462 u76 76) u91 91),Z5976,(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨(R u107 Z2274 107),Z6999,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 Z3011 43),(R (R Z7622 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z750 u11 11),(R (R Z4764 u14 14) u78 78),(R Z750 u11 11),(R Z750 u11 11)⟩,⟨Z1652,Z6312,Z1652,Z1652⟩,⟨(R u113 Z2508 113),(R Z7175 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3232 u64 64),Z7825,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1101,(R (R Z5117 u14 14) u78 78),Z1101,Z1101⟩,⟨Z1885,(R (R Z6698 u64 64) u128 128),Z1885,Z1885⟩,⟨Z2668,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2668,Z2668⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3658,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1135 88),(R (R Z5161 u14 14) u78 78),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u38 Z1969 38),(R Z6764 u16 16),(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨(R u113 Z2725 113),(R Z7380 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3873,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1342,Z5493,Z1342,Z1342⟩,⟨Z2178,(R (R Z6900 u64 64) u128 128),Z2178,Z2178⟩,⟨(R u88 Z2882 88),(R (R Z7485 u64 64) u128 128),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u88 Z396 88),Z4202,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u93 Z1517 93),Z6062,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2319 109),Z7031,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3087,Z7737,Z3087,Z3087⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4836,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1755,Z6432,Z1755,Z1755⟩,⟨(R u49 Z2528 49),(R (R Z7247 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3712,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 Z1168 23),(R (R Z5184 u14 14) u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2048,Z6789,Z2048,Z2048⟩,⟨Z2773,Z7401,Z2773,Z2773⟩⟩,⟨⟨Z276,Z3998,Z276,Z276⟩,⟨(R u27 Z1365 27),Z5760,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2227 107),(R Z6929 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2964,(R (R Z7545 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨Z495,Z4466,Z495,Z495⟩,⟨Z1558,Z6132,Z1558,Z1558⟩,⟨(R u45 (R u38 Z2337 38) 45),Z7086,(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,⟨(R u109 Z3139 109),Z7772,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z5066 u14 14) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u107 Z1827 107),Z6556,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2576 49),Z7287,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1286 93),Z5218,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u38 Z2064 38),(R (R Z6838 u64 64) u128 128),(R u38 Z2064 38),(R u38 Z2064 38)⟩,⟨(R u23 Z2807 23),Z7435,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z330,(R (R Z4150 u14 14) u78 78),Z330,Z330⟩,⟨(R u27 (R u12 Z1423 12) 27),Z5838,(R u27 (R u12 Z1423 12) 27),(R u27 (R u12 Z1423 12) 27)⟩,⟨(R u43 Z2245 43),Z6962,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2989,Z7597,Z2989,Z2989⟩⟩,⟨⟨Z618,Z4720,Z618,Z618⟩,⟨(R u93 Z1602 93),(R Z6244 u16 16),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7159,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3193,(R (R Z7802 u64 64) u128 128),Z3193,Z3193⟩⟩,⟨⟨Z1004,(R (R (R Z5086 u14 14) u78 78) u84 84),Z1004,Z1004⟩,⟨Z1869,Z6638,Z1869,Z1869⟩,⟨Z2645,(R Z7314 u16 16),Z2645,Z2645⟩,Z3496⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3828,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1319,(R Z5373 u84 84),Z1319,Z1319⟩,⟨(R Z2096 u102 102),Z6865,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2841,Z7463,Z2841,Z2841⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4173 u14 14) u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1493 93),Z6008,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2300 45),Z7003,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3028 107),(R (R Z7629 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z758,(R Z4768 u84 84),Z758,Z758⟩,⟨Z1657,Z6336,Z1657,Z1657⟩,⟨(R u113 Z2512 113),(R Z7181 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3237,Z7833,Z3237,Z3237⟩⟩,⟨⟨Z1105,(R (R Z5122 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1889,(R (R Z6712 u64 64) u128 128),Z1889,Z1889⟩,⟨(R Z2677 u84 84),(R Z7351 u16 16),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1140,(R (R Z5172 u14 14) u78 78),Z1140,Z1140⟩,⟨Z2017,(R Z6773 u16 16),Z2017,Z2017⟩,⟨Z2736,(R Z7385 u16 16),Z2736,Z2736⟩⟩,⟨⟨(R u65 Z226 65),Z3878,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1346,Z5507,Z1346,Z1346⟩,⟨Z2201,Z6913,Z2201,Z2201⟩,⟨(R u113 Z2928 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z401,Z4246,Z401,Z401⟩,⟨Z1532,Z6074,Z1532,Z1532⟩,⟨(R u109 Z2323 109),Z7049,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3099 u128 128),Z7743,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4872,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1777,Z6498,Z1777,Z1777⟩,⟨(R u49 Z2532 49),Z7252,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3719,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1242 88),(R (R Z5188 u14 14) u78 78),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u38 Z2052 38),Z6796,(R u38 Z2052 38),(R u38 Z2052 38)⟩,⟨Z2782,Z7406,Z2782,Z2782⟩⟩,⟨⟨(R Z296 u102 102),(R (R (R Z4125 u14 14) u78 78) u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u27 (R Z1384 u11 11) 27),Z5774,(R u27 (R Z1384 u11 11) 27),(R u27 (R Z1384 u11 11) 27)⟩,⟨(R u107 Z2232 107),Z6933,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2972,(R (R Z7556 u64 64) u128 128),Z2972,Z2972⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4588,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1572,Z6160,Z1572,Z1572⟩,⟨(R (R Z2381 u78 78) u102 102),Z7104,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7781 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u27 (R u23 Z954 23) 27),(R (R Z5070 u14 14) u78 78),(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨Z1841,(R (R Z6568 u64 64) u128 128),Z1841,Z1841⟩,⟨(R u113 Z2603 113),(R Z7294 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1307,Z5271,Z1307,Z1307⟩,⟨Z2068,Z6844,Z2068,Z2068⟩,⟨Z2818,Z7444,Z2818,Z2818⟩⟩,⟨⟨Z344,(R (R Z4155 u14 14) u78 78),Z344,Z344⟩,⟨(R u12 Z1429 12),Z5855,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6967,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2994,(R (R Z7604 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4752 u14 14) u78 78) u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1625,(R Z6264 u16 16),Z1625,Z1625⟩,⟨(R Z2482 u128 128),Z7163,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3204,(R (R Z7814 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z1042,(R (R Z5093 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1876,(R (R Z6670 u64 64) u128 128),Z1876,Z1876⟩,⟨Z2650,(R Z7321 u16 16),Z2650,Z2650⟩,Z3525⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3832,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1323,(R Z5387 u84 84),Z1323,Z1323⟩,⟨(R Z2101 u102 102),Z6874,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R Z2861 u64 64),Z7468,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z381,(R (R Z4177 u14 14) u78 78),Z381,Z381⟩,⟨(R u93 Z1498 93),Z6020,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2306 45),(R (R Z7008 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3042 107),Z7695,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z774,Z4781,Z774,Z774⟩,⟨(R u88 Z1665 88),Z6352,(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u113 Z2516 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3261 u128 128),(R (R Z7839 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1115,(R (R Z5126 u14 14) u78 78),Z1115,Z1115⟩,⟨(R u109 Z1930 109),Z6717,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2681,(R Z7357 u16 16),Z2681,Z2681⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3682,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 Z1160 23),(R (R Z5176 u14 14) u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2022,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2022,Z2022⟩,⟨Z2749,(R Z7390 u16 16),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z233 65),Z3883,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1351,Z5615,Z1351,Z1351⟩,⟨Z2205,(R Z6919 u16 16),Z2205,Z2205⟩,⟨Z2946,Z7526,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z440 65),(R Z4280 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1541 u29 29),Z6092,(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R u109 Z2327 109),(R Z7065 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3103 u128 128),Z7750,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z883,Z4885,Z883,Z883⟩,⟨Z1781,(R (R Z6532 u64 64) u128 128),Z1781,Z1781⟩,⟨(R u113 Z2552 113),Z7260,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R (R Z1249 u84 84) u87 87) 88),(R (R Z5192 u14 14) u78 78),(R u88 (R (R Z1249 u84 84) u87 87) 88),(R u88 (R (R Z1249 u84 84) u87 87) 88)⟩,⟨Z2056,Z6802,Z2056,Z2056⟩,⟨(R Z2786 u102 102),Z7413,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z300,(R (R Z4129 u14 14) u78 78),Z300,Z300⟩,⟨(R u27 Z1415 27),Z5786,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u107 Z2236 107),Z6940,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2978,Z7562,Z2978,Z2978⟩⟩,⟨⟨(R u107 Z551 107),Z4620,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u23 Z1580 23),Z6198,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7136 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3176,(R (R Z7786 u64 64) u128 128),Z3176,Z3176⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R (R (R Z5075 u14 14) u78 78) u84 84),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1850,Z6592,Z1850,Z1850⟩,⟨(R u113 Z2613 113),(R Z7300 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1311,Z5284,Z1311,Z1311⟩,⟨Z2082,Z6851,Z2082,Z2082⟩,⟨Z2830,Z7451,Z2830,Z2830⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4165 u14 14) u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u12 Z1433 12),Z5957,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u107 Z2269 107),Z6993,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2998,(R (R Z7617 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨Z724,(R (R Z4759 u14 14) u78 78),Z724,Z724⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6284 u16 16),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R Z2486 u128 128),(R (R Z7169 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3208 u128 128),Z7819,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5098 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1880,(R (R Z6686 u64 64) u128 128),Z1880,Z1880⟩,⟨Z2660,(R Z7326 u16 16),Z2660,Z2660⟩,Z3560⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3858,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1327,(R Z5409 u84 84),Z1327,Z1327⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6880 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7474,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z386,(R (R Z4181 u14 14) u78 78),Z386,Z386⟩,⟨(R u93 Z1506 93),Z6032,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2310 45),Z7018,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3067,Z7703,Z3067,Z3067⟩⟩,⟨⟨Z812,(R Z4794 u84 84),Z812,Z812⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6372,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2520 113),Z7196,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3322,(R (R Z7845 u64 64) u128 128),Z3322,Z3322⟩⟩,⟨⟨(R u88 Z1125 88),(R (R Z5152 u14 14) u78 78),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u38 Z1955 38),Z6726,(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨Z2705,(R Z7363 u16 16),Z2705,Z2705⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3653,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1132 88),(R (R Z5158 u14 14) u78 78),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u38 Z1965 38),(R (R Z6747 u64 64) u128 128),(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨(R u113 Z2718 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3864,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1338,Z5478,Z1338,Z1338⟩,⟨Z2175,Z6892,Z2175,Z2175⟩,⟨(R u88 Z2873 88),Z7480,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4188 u14 14) u78 78),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u93 Z1514 93),Z6046,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2315 109),(R (R Z7026 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3077 u64 64),Z7733,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4812,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1731,(R (R Z6400 u64 64) u128 128),Z1731,Z1731⟩,⟨(R u49 Z2525 49),Z7223,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3328,(R (R Z7851 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 Z1165 23),(R (R Z5181 u14 14) u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2044,Z6785,Z2044,Z2044⟩,⟨Z2764,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R u38 Z260 38),(R (R Z3979 u14 14) u78 78),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1358,Z5650,Z1358,Z1358⟩,⟨(R u43 Z2222 43),(R Z6926 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2958,Z7539,Z2958,Z2958⟩⟩,⟨⟨(R u12 Z474 12),Z4448,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u93 Z1552 93),Z6112,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u45 Z2332 45),Z7077,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3119 45),(R (R Z7762 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z927,(R (R Z5060 u14 14) u78 78),Z927,Z927⟩,⟨(R u107 Z1815 107),Z6548,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2557 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3401⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1254,(R Z5205 u84 84),Z1254,Z1254⟩,⟨(R u38 Z2061 38),Z6813,(R u38 Z2061 38),(R u38 Z2061 38)⟩,⟨(R u23 Z2796 23),Z7419,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z4138 u14 14) u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u27 Z1420 27),Z5802,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨Z2242,Z6955,Z2242,Z2242⟩,⟨Z2986,Z7592,Z2986,Z2986⟩⟩,⟨⟨(R (R u12 (R Z587 u11 11) 12) u16 16),Z4700,(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R u12 (R Z587 u11 11) 12) u16 16)⟩,⟨(R u27 Z1591 27),(R Z6234 u16 16),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨Z2435,Z7152,Z2435,Z2435⟩,⟨Z3183,(R (R Z7795 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨Z998,(R (R (R Z5083 u14 14) u78 78) u84 84),Z998,Z998⟩,⟨Z1862,(R (R Z6600 u64 64) u128 128),Z1862,Z1862⟩,⟨Z2628,(R Z7305 u16 16),Z2628,Z2628⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1316,Z5311,Z1316,Z1316⟩,⟨Z2093,Z6859,Z2093,Z2093⟩,⟨(R Z2838 u87 87),Z7457,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z357,(R (R Z4170 u14 14) u78 78),Z357,Z357⟩,⟨(R (R (R Z1463 u76 76) u84 84) u91 91),Z5980,(R (R (R Z1463 u76 76) u84 84) u91 91),(R (R (R Z1463 u76 76) u84 84) u91 91)⟩,⟨(R u107 Z2276 107),(R (R Z7000 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 (R u27 Z3015 27) 43),Z7623,(R u43 (R u27 Z3015 27) 43),(R u43 (R u27 Z3015 27) 43)⟩⟩,⟨⟨Z752,(R (R Z4765 u14 14) u78 78),Z752,Z752⟩,⟨(R u88 Z1653 88),Z6316,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u113 Z2509 113),(R Z7177 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3234 u64 64),Z7827,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1102,(R (R Z5118 u14 14) u78 78),Z1102,Z1102⟩,⟨Z1886,(R (R Z6700 u64 64) u128 128),Z1886,Z1886⟩,⟨Z2671,(R Z7343 u16 16),Z2671,Z2671⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3660,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1136 88),(R (R Z5162 u14 14) u78 78),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1996,(R Z6765 u16 16),Z1996,Z1996⟩,⟨(R u113 Z2726 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3874,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1343,Z5494,Z1343,Z1343⟩,⟨Z2196,(R Z6901 u16 16),Z2196,Z2196⟩,⟨(R u88 Z2885 88),(R (R Z7487 u64 64) u128 128),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z397,Z4220,Z397,Z397⟩,⟨(R u93 Z1518 93),Z6064,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2320 109),(R (R Z7033 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3093,Z7739,Z3093,Z3093⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4859,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1771,Z6440,Z1771,Z1771⟩,⟨(R u49 Z2529 49),Z7248,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3713,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u23 Z1172 23) u24 24),(R (R Z5185 u14 14) u78 78),(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨Z2049,Z6790,Z2049,Z2049⟩,⟨Z2775,Z7402,Z2775,Z2775⟩⟩,⟨⟨Z285,Z4016,Z285,Z285⟩,⟨(R u27 Z1371 27),Z5768,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2228 107),(R Z6930 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2965,Z7547,Z2965,Z2965⟩⟩,⟨⟨Z505,Z4568,Z505,Z505⟩,⟨Z1560,Z6140,Z1560,Z1560⟩,⟨(R u109 Z2356 109),(R (R Z7094 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7775 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z5067 u14 14) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u107 Z1828 107),Z6560,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2579 49),(R (R Z7289 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3433⟩⟩,⟨⟨⟨Z88,Z3767,Z88,Z88⟩,⟨(R u93 Z1287 93),Z5221,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u38 Z2065 38),Z6839,(R u38 Z2065 38),(R u38 Z2065 38)⟩,⟨Z2808,Z7438,Z2808,Z2808⟩⟩,⟨⟨Z331,(R (R Z4152 u14 14) u78 78),Z331,Z331⟩,⟨(R u12 Z1425 12),Z5841,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6963,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z2990,Z7599,Z2990,Z2990⟩⟩,⟨⟨(R u45 Z631 45),Z4724,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1608,(R Z6252 u16 16),Z1608,Z1608⟩,⟨(R (R Z2460 u16 16) u64 64),Z7160,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3201,Z7805,Z3201,Z3201⟩⟩,⟨⟨Z1005,(R (R (R Z5087 u14 14) u78 78) u84 84),Z1005,Z1005⟩,⟨Z1870,Z6646,Z1870,Z1870⟩,⟨Z2646,(R Z7315 u16 16),Z2646,Z2646⟩,Z3510⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3829,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1320,(R Z5379 u84 84),Z1320,Z1320⟩,⟨(R Z2097 u102 102),(R (R Z6868 u64 64) u128 128),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2843,Z7464,Z2843,Z2843⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4174 u14 14) u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1494 93),Z6012,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2301 45),Z7004,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3031 107),(R (R Z7631 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z761,Z4771,Z761,Z761⟩,⟨(R u88 Z1659 88),Z6340,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u113 Z2513 113),(R Z7183 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3255,Z7834,Z3255,Z3255⟩⟩,⟨⟨Z1112,(R (R Z5123 u14 14) u78 78),Z1112,Z1112⟩,⟨Z1890,Z6713,Z1890,Z1890⟩,⟨(R Z2678 u84 84),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3677,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1141,(R (R Z5173 u14 14) u78 78),Z1141,Z1141⟩,⟨Z2018,(R Z6774 u16 16),Z2018,Z2018⟩,⟨Z2745,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2745,Z2745⟩⟩,⟨⟨(R u65 Z227 65),Z3880,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1347,Z5611,Z1347,Z1347⟩,⟨Z2202,(R (R Z6916 u64 64) u128 128),Z2202,Z2202⟩,⟨(R u113 Z2930 113),Z7518,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4248,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1534,Z6084,Z1534,Z1534⟩,⟨(R u109 Z2324 109),(R Z7053 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3100 u128 128),Z7744,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4873,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1778 u102 102),Z6506,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2549 113),Z7255,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3721,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1243 88),(R (R Z5189 u14 14) u78 78),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u38 Z2053 38),Z6797,(R u38 Z2053 38),(R u38 Z2053 38)⟩,⟨(R Z2783 u102 102),Z7407,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R (R Z4126 u14 14) u78 78) u84 84),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u27 (R Z1385 u11 11) 27),Z5776,(R u27 (R Z1385 u11 11) 27),(R u27 (R Z1385 u11 11) 27)⟩,⟨(R u107 Z2233 107),Z6936,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2973,Z7557,Z2973,Z2973⟩⟩,⟨⟨(R Z509 u76 76),Z4596,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u27 (R u23 Z1577 23) 27),(R (R Z6168 u64 64) u128 128),(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7106 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7782,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R (R Z983 u84 84) u87 87) u91 91),(R (R Z5071 u14 14) u78 78),(R (R (R Z983 u84 84) u87 87) u91 91),(R (R (R Z983 u84 84) u87 87) u91 91)⟩,⟨Z1844,Z6574,Z1844,Z1844⟩,⟨(R u113 Z2604 113),(R Z7296 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1308,Z5275,Z1308,Z1308⟩,⟨Z2069,(R (R Z6847 u64 64) u128 128),Z2069,Z2069⟩,⟨Z2819,Z7445,Z2819,Z2819⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4156 u14 14) u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u12 Z1430 12),Z5863,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u43 Z2250 43),(R (R Z6970 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2995,Z7612,Z2995,Z2995⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4753 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1626,(R Z6266 u16 16),Z1626,Z1626⟩,⟨Z2483,(R (R Z7166 u64 64) u128 128),Z2483,Z2483⟩,⟨(R Z3205 u128 128),(R (R Z7816 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u23 Z1045 23),(R (R Z5095 u14 14) u78 78),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1877,Z6676,Z1877,Z1877⟩,⟨Z2651,(R Z7322 u16 16),Z2651,Z2651⟩,Z3536⟩⟩,⟨⟨⟨Z164,Z3847,Z164,Z164⟩,⟨Z1324,(R Z5388 u84 84),Z1324,Z1324⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6875,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7469,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4178 u14 14) u78 78),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u93 Z1500 93),(R (R Z6025 u64 64) u128 128),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 Z2307 45),Z7012,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3047 u91 91),(R (R Z7696 u64 64) u128 128),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z775,Z4783,Z775,Z775⟩,⟨(R u88 Z1668 88),Z6364,(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R u113 Z2517 113),Z7189,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3262 u128 128),(R (R Z7841 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u88 Z1122 88),(R (R Z5148 u14 14) u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z1931 109),Z6721,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2682 49),(R Z7358 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3683,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1161 23),(R (R Z5177 u14 14) u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2032,Z6779,Z2032,Z2032⟩,⟨(R u38 Z2750 38),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3884,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1353,Z5616,Z1353,Z1353⟩,⟨Z2206,(R Z6922 u16 16),Z2206,Z2206⟩,⟨Z2947,Z7527,Z2947,Z2947⟩⟩,⟨⟨(R u65 Z446 65),(R Z4296 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1546 93),Z6094,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u109 Z2328 109),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3104 u128 128),(R (R Z7753 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z894,Z4886,Z894,Z894⟩,⟨(R Z1782 u102 102),Z6534,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2553 113),Z7263,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 (R (R Z1250 u84 84) u87 87) 88),(R Z5199 u84 84),(R u88 (R (R Z1250 u84 84) u87 87) 88),(R u88 (R (R Z1250 u84 84) u87 87) 88)⟩,⟨Z2057,Z6803,Z2057,Z2057⟩,⟨Z2787,Z7414,Z2787,Z2787⟩⟩,⟨⟨Z305,(R (R Z4130 u14 14) u78 78),Z305,Z305⟩,⟨(R u27 (R u12 Z1416 12) 27),Z5788,(R u27 (R u12 Z1416 12) 27),(R u27 (R u12 Z1416 12) 27)⟩,⟨(R u107 Z2238 107),Z6941,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2979,(R (R Z7563 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R u107 Z556 107),Z4684,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u23 Z1581 23),Z6218,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7141,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3179 u64 64),Z7787,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z991,(R (R (R Z5078 u14 14) u78 78) u84 84),Z991,Z991⟩,⟨Z1853,Z6594,Z1853,Z1853⟩,⟨(R u113 Z2614 113),(R Z7301 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3800,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1312,Z5295,Z1312,Z1312⟩,⟨Z2083,Z6852,Z2083,Z2083⟩,⟨Z2834,(R (R Z7452 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4166 u14 14) u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1452,Z5960,Z1452,Z1452⟩,⟨(R u107 Z2270 107),Z6994,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2999,Z7618,Z2999,Z2999⟩⟩,⟨⟨(R (R Z746 u11 11) u16 16),(R (R Z4761 u14 14) u78 78),(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z6290 u16 16) u64 64) u128 128),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z7171 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3209,Z7820,Z3209,Z3209⟩⟩,⟨⟨(R Z1091 u87 87),(R (R Z5099 u14 14) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1881,(R (R Z6688 u64 64) u128 128),Z1881,Z1881⟩,⟨Z2662,(R Z7327 u16 16),Z2662,Z2662⟩,Z3561⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3859,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1334,(R Z5411 u84 84),Z1334,Z1334⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6882 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2867,Z7475,Z2867,Z2867⟩⟩,⟨⟨(R u88 Z387 88),(R (R Z4182 u14 14) u78 78),(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R u93 Z1507 93),Z6034,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2311 45),(R (R Z7021 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3073 u64 64),(R (R Z7704 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z813,(R Z4795 u84 84),Z813,Z813⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6384,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2521 113),Z7197,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3323,(R (R Z7847 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨Z1126,(R (R Z5153 u14 14) u78 78),Z1126,Z1126⟩,⟨(R u38 Z1956 38),Z6727,(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u113 Z2708 113),(R Z7365 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3654,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1133 88),(R (R Z5159 u14 14) u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u38 Z1966 38),Z6759,(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨(R u113 Z2719 113),(R Z7377 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z194,Z3866,Z194,Z194⟩,⟨Z1340,Z5490,Z1340,Z1340⟩,⟨Z2176,Z6896,Z2176,Z2176⟩,⟨(R u88 Z2876 88),(R (R Z7482 u64 64) u128 128),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z394,(R Z4190 u84 84),Z394,Z394⟩,⟨(R u93 Z1515 93),Z6048,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2316 109),Z7027,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3078 u64 64),Z7735,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z827 u78 78),Z4828,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u38 Z1742 38),Z6412,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u49 Z2526 49),(R (R Z7226 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3337,(R (R Z7852 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 Z1166 23),(R (R Z5182 u14 14) u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2046,Z6786,Z2046,Z2046⟩,⟨Z2769,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z3980 u14 14) u78 78),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1359,Z5755,Z1359,Z1359⟩,⟨(R u43 (R Z2225 u11 11) 43),(R Z6927 u16 16),(R u43 (R Z2225 u11 11) 43),(R u43 (R Z2225 u11 11) 43)⟩,⟨Z2959,Z7541,Z2959,Z2959⟩⟩,⟨⟨(R u12 Z475 12),Z4460,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1554 93),Z6116,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 (R u38 Z2334 38) 45),Z7078,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨(R u109 Z3134 109),(R (R Z7765 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z5063 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u107 Z1818 107),Z6552,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2558 113),Z7279,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z1270 27),(R Z5207 u84 84),(R u27 Z1270 27),(R u27 Z1270 27)⟩,⟨(R u38 Z2062 38),Z6814,(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨(R u23 Z2797 23),(R (R Z7422 u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z322,(R (R Z4139 u14 14) u78 78),Z322,Z322⟩,⟨(R u27 (R u12 Z1421 12) 27),Z5807,(R u27 (R u12 Z1421 12) 27),(R u27 (R u12 Z1421 12) 27)⟩,⟨(R u43 Z2243 43),(R (R Z6958 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2987,Z7593,Z2987,Z2987⟩⟩,⟨⟨(R (R u12 (R Z588 u11 11) 12) u16 16),Z4708,(R (R u12 (R Z588 u11 11) 12) u16 16),(R (R u12 (R Z588 u11 11) 12) u16 16)⟩,⟨(R u23 Z1592 23),(R Z6236 u16 16),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R Z2456 u64 64),Z7154,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3184 u64 64),(R (R Z7796 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z999,(R (R (R Z5084 u14 14) u78 78) u84 84),Z999,Z999⟩,⟨Z1863,Z6620,Z1863,Z1863⟩,⟨Z2633,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2633,Z2633⟩,Z3491⟩⟩,⟨⟨⟨Z139,Z3826,Z139,Z139⟩,⟨Z1317,(R Z5324 u84 84),Z1317,Z1317⟩,⟨Z2094,(R (R Z6862 u64 64) u128 128),Z2094,Z2094⟩,⟨(R Z2839 u87 87),Z7459,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z360,(R (R Z4171 u14 14) u78 78),Z360,Z360⟩,⟨(R (R (R Z1464 u76 76) u84 84) u91 91),Z5992,(R (R (R Z1464 u76 76) u84 84) u91 91),(R (R (R Z1464 u76 76) u84 84) u91 91)⟩,⟨(R Z2294 u76 76),Z7001,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u43 Z3016 43),(R (R Z7626 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z755,(R (R Z4766 u14 14) u78 78),Z755,Z755⟩,⟨Z1654,Z6320,Z1654,Z1654⟩,⟨(R u113 Z2510 113),(R Z7178 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3235 u64 64),(R (R Z7829 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1103,(R (R Z5120 u14 14) u78 78),Z1103,Z1103⟩,⟨Z1887,(R (R Z6708 u64 64) u128 128),Z1887,Z1887⟩,⟨Z2675,(R Z7344 u16 16),Z2675,Z2675⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1137 88),(R (R Z5163 u14 14) u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2003,(R Z6766 u16 16),Z2003,Z2003⟩,⟨Z2731,(R Z7383 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z221 65),Z3875,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1344,Z5503,Z1344,Z1344⟩,⟨Z2199,Z6907,Z2199,Z2199⟩,⟨(R Z2887 u128 128),(R (R Z7488 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u88 Z398 88),Z4232,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1519,Z6066,Z1519,Z1519⟩,⟨(R u109 Z2321 109),(R (R Z7035 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3094,(R (R Z7740 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4866,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1772,(R (R Z6446 u64 64) u128 128),Z1772,Z1772⟩,⟨(R u49 Z2530 49),Z7250,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3715,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u23 Z1173 23) u24 24),(R (R Z5186 u14 14) u78 78),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨(R u38 Z2050 38),(R (R Z6792 u64 64) u128 128),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨Z2778,Z7403,Z2778,Z2778⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4122 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u27 (R Z1381 u11 11) 27),Z5772,(R u27 (R Z1381 u11 11) 27),(R u27 (R Z1381 u11 11) 27)⟩,⟨(R u107 Z2229 107),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2970,Z7548,Z2970,Z2970⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4576,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1563,Z6148,Z1563,Z1563⟩,⟨(R u109 Z2358 109),Z7101,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3143 109),Z7776,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z934,(R (R Z5068 u14 14) u78 78),Z934,Z934⟩,⟨Z1833,Z6562,Z1833,Z1833⟩,⟨(R u49 Z2591 49),(R (R Z7292 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3769,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1299 93),Z5240,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2066,Z6840,Z2066,Z2066⟩,⟨Z2815,Z7442,Z2815,Z2815⟩⟩,⟨⟨Z333,(R (R Z4153 u14 14) u78 78),Z333,Z333⟩,⟨Z1426,Z5843,Z1426,Z1426⟩,⟨(R u43 Z2247 43),Z6965,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2991,Z7600,Z2991,Z2991⟩⟩,⟨⟨(R u45 Z633 45),Z4732,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u93 Z1614 93),(R Z6256 u16 16),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨Z2476,Z7161,Z2476,Z2476⟩,⟨Z3202,(R (R Z7807 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨Z1009,(R (R Z5089 u14 14) u78 78),Z1009,Z1009⟩,⟨Z1874,(R (R Z6650 u64 64) u128 128),Z1874,Z1874⟩,⟨Z2647,(R Z7317 u16 16),Z2647,Z2647⟩,Z3517⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3830,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1321,(R Z5380 u84 84),Z1321,Z1321⟩,⟨(R Z2098 u102 102),Z6869,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2846,Z7465,Z2846,Z2846⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4175 u14 14) u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1495 93),Z6014,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2303 45),Z7005,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u107 Z3033 107),(R (R Z7632 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z772,Z4779,Z772,Z772⟩,⟨(R u88 Z1662 88),(R (R Z6346 u64 64) u128 128),(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u113 Z2514 113),(R Z7184 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3258 u128 128),(R (R Z7836 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1113,(R (R Z5124 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u45 (R u38 Z1892 38) 45),(R Z6715 u16 16),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R Z2679 u84 84),(R Z7353 u16 16),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3679,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1146,(R (R Z5174 u14 14) u78 78),Z1146,Z1146⟩,⟨Z2020,(R Z6775 u16 16),Z2020,Z2020⟩,⟨(R u38 Z2746 38),(R Z7388 u16 16),(R u38 Z2746 38),(R u38 Z2746 38)⟩⟩,⟨⟨(R u65 Z231 65),Z3881,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1348,Z5612,Z1348,Z1348⟩,⟨Z2203,(R Z6917 u16 16),Z2203,Z2203⟩,⟨(R u113 Z2937 113),Z7522,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z429 u11 11),Z4252,(R Z429 u11 11),(R Z429 u11 11)⟩,⟨Z1537,Z6086,Z1537,Z1537⟩,⟨(R u109 Z2325 109),(R Z7062 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3101 u128 128),(R (R Z7747 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4875,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1779 u102 102),Z6518,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2550 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1247 88),(R (R Z5190 u14 14) u78 78),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2054,Z6798,Z2054,Z2054⟩,⟨(R Z2784 u102 102),Z7408,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R (R Z4127 u14 14) u78 78) u84 84),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1413,Z5777,Z1413,Z1413⟩,⟨(R u107 Z2234 107),Z6937,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2975,Z7558,Z2975,Z2975⟩⟩,⟨⟨(R Z510 u78 78),Z4600,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u27 Z1578 27),Z6178,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7129,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7783,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R (R Z984 u84 84) u87 87) u91 91),(R (R Z5072 u14 14) u78 78),(R (R (R Z984 u84 84) u87 87) u91 91),(R (R (R Z984 u84 84) u87 87) u91 91)⟩,⟨Z1847,Z6586,Z1847,Z1847⟩,⟨(R u113 Z2605 113),(R Z7297 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3793,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1309,Z5276,Z1309,Z1309⟩,⟨Z2080,Z6849,Z2080,Z2080⟩,⟨Z2821,Z7448,Z2821,Z2821⟩⟩,⟨⟨Z348,(R (R Z4162 u14 14) u78 78),Z348,Z348⟩,⟨Z1431,Z5867,Z1431,Z1431⟩,⟨(R u43 (R u12 Z2251 12) 43),(R (R Z6991 u64 64) u128 128),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z2996,Z7613,Z2996,Z2996⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4755 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1646 u16 16) u24 24),(R Z6276 u16 16),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R Z2484 u128 128),Z7167,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3206 u128 128),(R (R Z7817 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z1067 u29 29),(R (R Z5096 u14 14) u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1878,Z6680,Z1878,Z1878⟩,⟨Z2652,(R Z7323 u16 16),Z2652,Z2652⟩,Z3540⟩⟩,⟨⟨⟨Z174,Z3848,Z174,Z174⟩,⟨Z1325,(R Z5389 u84 84),Z1325,Z1325⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6877 u64 64) u128 128),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7470,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z384,(R (R Z4179 u14 14) u78 78),Z384,Z384⟩,⟨(R u93 Z1501 93),(R (R Z6026 u64 64) u128 128),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2308 45),(R (R Z7015 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3052,Z7699,Z3052,Z3052⟩⟩,⟨⟨Z776,(R Z4789 u84 84),Z776,Z776⟩,⟨(R Z1674 u128 128),Z6366,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2518 113),Z7192,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3263,(R (R Z7842 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u88 Z1123 88),(R (R Z5150 u14 14) u78 78),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R Z1939 u102 102),Z6722,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u49 Z2688 49),(R Z7360 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3684,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 Z1162 23),(R (R Z5178 u14 14) u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2038,Z6780,Z2038,Z2038⟩,⟨(R u38 Z2754 38),(R Z7392 u16 16),(R u38 Z2754 38),(R u38 Z2754 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3885,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1354,Z5623,Z1354,Z1354⟩,⟨(R u43 Z2212 43),(R Z6923 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2953,(R (R Z7530 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨Z455,(R Z4310 u84 84),Z455,Z455⟩,⟨(R u93 Z1547 93),(R (R Z6098 u64 64) u128 128),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨Z2329,Z7068,Z2329,Z2329⟩,⟨Z3105,Z7755,Z3105,Z3105⟩⟩,⟨⟨Z906,Z4894,Z906,Z906⟩,⟨Z1784,Z6536,Z1784,Z1784⟩,⟨(R u113 Z2554 113),(R (R Z7264 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R Z1251 u87 87) 88),(R Z5201 u84 84),(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,⟨Z2058,(R (R Z6805 u64 64) u128 128),Z2058,Z2058⟩,⟨Z2789,Z7415,Z2789,Z2789⟩⟩,⟨⟨(R u23 Z308 23),(R (R Z4131 u14 14) u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u27 Z1417 27),Z5797,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u107 Z2239 107),Z6942,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2983,(R (R Z7565 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4688,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1582,Z6226,Z1582,Z1582⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7144 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3180 u64 64),(R (R Z7790 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z992,(R (R (R Z5079 u14 14) u78 78) u84 84),Z992,Z992⟩,⟨Z1856,(R (R Z6597 u64 64) u128 128),Z1856,Z1856⟩,⟨(R u113 Z2616 113),(R Z7302 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3801,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1313,Z5297,Z1313,Z1313⟩,⟨Z2084,(R (R Z6855 u64 64) u128 128),Z2084,Z2084⟩,⟨(R Z2835 u87 87),Z7453,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4167 u14 14) u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u91 91),(R Z5968 u16 16),(R (R (R Z1460 u76 76) u84 84) u91 91),(R (R (R Z1460 u76 76) u84 84) u91 91)⟩,⟨(R u107 Z2271 107),Z6995,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u43 Z3005 43),Z7619,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z747 u11 11) u16 16),(R (R Z4762 u14 14) u78 78),(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z6292 u16 16) u64 64) u128 128),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z7172 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3210 u128 128),(R (R Z7822 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z1095,(R (R Z5100 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1882,Z6692,Z1882,Z1882⟩,⟨Z2665,(R Z7328 u16 16),Z2665,Z2665⟩,Z3572⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3860,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1335,(R Z5414 u84 84),Z1335,Z1335⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6883 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2869,Z7476,Z2869,Z2869⟩⟩,⟨⟨Z388,(R (R Z4183 u14 14) u78 78),Z388,Z388⟩,⟨(R u93 Z1509 93),(R Z6038 u16 16),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2312 45),Z7022,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3074 u64 64),Z7714,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z823,(R Z4796 u84 84),Z823,Z823⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6386,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2522,Z7200,Z2522,Z2522⟩,⟨Z3324,(R (R Z7848 u64 64) u128 128),Z3324,Z3324⟩⟩,⟨⟨Z1127,(R (R Z5154 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u38 Z1959 38),(R (R Z6730 u64 64) u128 128),(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R u113 Z2712 113),(R Z7366 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1134 88),(R (R Z5160 u14 14) u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u38 Z1967 38),(R (R Z6763 u64 64) u128 128),(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R u113 Z2720 113),(R Z7379 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3868,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1341,Z5491,Z1341,Z1341⟩,⟨Z2177,Z6897,Z2177,Z2177⟩,⟨(R u88 Z2879 88),Z7483,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u88 Z395 88),(R Z4192 u84 84),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u93 Z1516 93),Z6058,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2317 109),(R (R Z7030 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3082,Z7736,Z3082,Z3082⟩⟩,⟨⟨(R Z828 u76 76),Z4835,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨(R u38 Z1743 38),Z6420,(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨(R u49 Z2527 49),Z7238,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z1167 23),(R (R Z5183 u14 14) u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2047,Z6788,Z2047,Z2047⟩,⟨Z2771,Z7398,Z2771,Z2771⟩⟩,⟨⟨(R Z268 u14 14),(R Z3988 u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u27 Z1362 27),Z5759,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2226 107),(R Z6928 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2962,Z7542,Z2962,Z2962⟩⟩,⟨⟨(R Z484 u14 14),Z4464,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1556,Z6120,Z1556,Z1556⟩,⟨(R u45 Z2335 45),Z7082,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3137 109),(R (R Z7768 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z5064 u14 14) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u107 Z1819 107),Z6554,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2574,(R (R Z7282 u64 64) u128 128),Z2574,Z2574⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1279 u29 29),Z5215,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u38 Z2063 38),(R (R Z6817 u64 64) u128 128),(R u38 Z2063 38),(R u38 Z2063 38)⟩,⟨(R u23 Z2805 23),Z7434,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z328,(R (R Z4140 u14 14) u78 78),Z328,Z328⟩,⟨(R u27 Z1422 27),Z5809,(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u43 Z2244 43),Z6961,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2988,(R (R Z7596 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R (R u12 (R Z590 u11 11) 12) u16 16),Z4716,(R (R u12 (R Z590 u11 11) 12) u16 16),(R (R u12 (R Z590 u11 11) 12) u16 16)⟩,⟨(R u93 Z1601 93),(R Z6240 u16 16),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R Z2457 u16 16),Z7158,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3189,Z7797,Z3189,Z3189⟩⟩,⟨⟨Z1003,(R (R (R Z5085 u14 14) u78 78) u84 84),Z1003,Z1003⟩,⟨Z1867,(R (R Z6628 u64 64) u128 128),Z1867,Z1867⟩,⟨Z2635,(R Z7310 u16 16),Z2635,Z2635⟩,Z3495⟩⟩,⟨⟨⟨Z141,Z3827,Z141,Z141⟩,⟨Z1318,(R Z5342 u84 84),Z1318,Z1318⟩,⟨Z2095,Z6863,Z2095,Z2095⟩,⟨Z2840,(R (R Z7460 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z366,(R (R Z4172 u14 14) u78 78),Z366,Z366⟩,⟨(R (R Z1465 u76 76) u84 84),Z5994,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u45 Z2299 45),Z7002,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 (R u27 Z3018 27) 43),Z7628,(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨Z756,(R (R Z4767 u14 14) u78 78),Z756,Z756⟩,⟨(R u88 Z1656 88),Z6332,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u113 Z2511 113),(R Z7179 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3236 u64 64),(R (R Z7831 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1104,(R (R Z5121 u14 14) u78 78),Z1104,Z1104⟩,⟨Z1888,(R (R Z6710 u64 64) u128 128),Z1888,Z1888⟩,⟨(R Z2676 u84 84),(R Z7349 u16 16),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1138,(R (R Z5164 u14 14) u78 78),Z1138,Z1138⟩,⟨Z2006,(R Z6770 u16 16),Z2006,Z2006⟩,⟨Z2734,(R Z7384 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z225 65),Z3876,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1345,Z5505,Z1345,Z1345⟩,⟨Z2200,Z6908,Z2200,Z2200⟩,⟨(R u49 Z2902 49),Z7496,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u88 Z399 88),Z4240,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1530,Z6068,Z1530,Z1530⟩,⟨(R u109 Z2322 109),(R (R Z7036 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3098,Z7742,Z3098,Z3098⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4871,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1773,(R (R Z6448 u64 64) u128 128),Z1773,Z1773⟩,⟨(R u49 Z2531 49),Z7251,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1241 88),(R (R Z5187 u14 14) u78 78),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u38 Z2051 38),Z6793,(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨(R Z2781 u102 102),Z7405,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4124 u14 14) u78 78),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u27 (R Z1383 u11 11) 27),Z5773,(R u27 (R Z1383 u11 11) 27),(R u27 (R Z1383 u11 11) 27)⟩,⟨(R u107 Z2230 107),Z6932,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2971,Z7552,Z2971,Z2971⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4584,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1571 u78 78),Z6152,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u109 Z2361 109),Z7102,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3145 109),Z7777,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u27 (R u23 Z941 23) 27),(R (R Z5069 u14 14) u78 78),(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨Z1837,(R (R Z6566 u64 64) u128 128),Z1837,Z1837⟩,⟨(R u113 Z2602 113),(R Z7293 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3771,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1304 u91 91),Z5245,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2067,Z6843,Z2067,Z2067⟩,⟨Z2816,(R (R Z7443 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨Z335,(R (R Z4154 u14 14) u78 78),Z335,Z335⟩,⟨(R u12 Z1427 12),Z5845,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u43 Z2248 43),Z6966,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2993,Z7601,Z2993,Z2993⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4751 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1623 u87 87) u91 91),(R Z6260 u16 16),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨Z2479,(R (R Z7162 u64 64) u128 128),Z2479,Z2479⟩,⟨Z3203,(R (R Z7811 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R Z1014 u24 24),(R (R Z5092 u14 14) u78 78),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1875,Z6656,Z1875,Z1875⟩,⟨Z2648,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2648,Z2648⟩,Z3521⟩⟩,⟨⟨⟨Z160,Z3831,Z160,Z160⟩,⟨Z1322,(R Z5385 u84 84),Z1322,Z1322⟩,⟨(R Z2099 u102 102),(R (R Z6873 u64 64) u128 128),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2852,(R (R Z7467 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z380,(R (R Z4176 u14 14) u78 78),Z380,Z380⟩,⟨(R u93 Z1497 93),Z6016,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2305 45),Z7007,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u107 Z3037 107),Z7688,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z773,Z4780,Z773,Z773⟩,⟨Z1663,(R (R Z6348 u64 64) u128 128),Z1663,Z1663⟩,⟨(R u113 Z2515 113),(R Z7186 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3260 u128 128),Z7838,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1114,(R (R Z5125 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u45 (R u38 Z1898 38) 45),Z6716,(R u45 (R u38 Z1898 38) 45),(R u45 (R u38 Z1898 38) 45)⟩,⟨(R Z2680 u84 84),(R Z7355 u16 16),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1159 23),(R (R Z5175 u14 14) u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2021,(R Z6777 u16 16),Z2021,Z2021⟩,⟨(R u38 Z2748 38),(R Z7389 u16 16),(R u38 Z2748 38),(R u38 Z2748 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3882,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1350,Z5614,Z1350,Z1350⟩,⟨Z2204,(R Z6918 u16 16),Z2204,Z2204⟩,⟨Z2942,Z7523,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z437 65),(R Z4262 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1540 u14 14) u29 29),Z6088,(R (R Z1540 u14 14) u29 29),(R (R Z1540 u14 14) u29 29)⟩,⟨(R u109 Z2326 109),(R Z7064 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3102,Z7748,Z3102,Z3102⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4884,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1780 u102 102),(R (R Z6530 u64 64) u128 128),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2551 113),Z7259,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R (R Z1248 u84 84) u87 87) 88),(R (R Z5191 u14 14) u78 78),(R u88 (R (R Z1248 u84 84) u87 87) 88),(R u88 (R (R Z1248 u84 84) u87 87) 88)⟩,⟨Z2055,Z6801,Z2055,Z2055⟩,⟨(R Z2785 u102 102),(R (R Z7410 u64 64) u128 128),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R (R Z4128 u14 14) u78 78) u84 84),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u27 Z1414 27),Z5781,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u107 Z2235 107),Z6938,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2976,(R (R Z7560 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4616,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u27 Z1579 27),Z6194,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7132,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3158,Z7784,Z3158,Z3158⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R (R Z5073 u14 14) u78 78) u84 84),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1849,Z6588,Z1849,Z1849⟩,⟨(R u113 Z2612 113),(R Z7298 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1310,Z5283,Z1310,Z1310⟩,⟨Z2081,Z6850,Z2081,Z2081⟩,⟨Z2827,Z7449,Z2827,Z2827⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4164 u14 14) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u12 Z1432 12),Z5956,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6992,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z2997,Z7614,Z2997,Z2997⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4758 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1647 u24 24) u64 64),(R Z6278 u16 16),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R Z2485 u128 128),Z7168,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3207 u128 128),Z7818,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5097 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1879,(R (R Z6685 u64 64) u128 128),Z1879,Z1879⟩,⟨Z2659,(R Z7325 u16 16),Z2659,Z2659⟩,Z3559⟩⟩,⟨⟨⟨Z180,Z3854,Z180,Z180⟩,⟨Z1326,(R Z5407 u84 84),Z1326,Z1326⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6878,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7473 u64 64) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4180 u14 14) u78 78),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u93 Z1503 93),(R (R Z6028 u64 64) u128 128),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2309 45),Z7017,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3061,Z7700,Z3061,Z3061⟩⟩,⟨⟨Z811,(R Z4792 u84 84),Z811,Z811⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6368,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2519 113),Z7193,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3317,Z7844,Z3317,Z3317⟩⟩,⟨⟨(R u88 Z1124 88),(R (R Z5151 u14 14) u78 78),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u38 Z1949 38),Z6724,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u49 Z2694 49),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3686,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1163 23),(R (R Z5179 u14 14) u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2041,Z6783,Z2041,Z2041⟩,⟨Z2756,(R Z7393 u16 16),Z2756,Z2756⟩⟩,⟨⟨Z247,Z3886,Z247,Z247⟩,⟨Z1355,Z5636,Z1355,Z1355⟩,⟨(R u43 Z2213 43),(R Z6924 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2956,Z7534,Z2956,Z2956⟩⟩,⟨⟨Z459,Z4356,Z459,Z459⟩,⟨(R u93 Z1549 93),(R (R Z6100 u64 64) u128 128),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u45 Z2330 45),Z7073,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3108 45),Z7756,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z907,(R (R (R Z5057 u14 14) u78 78) u84 84),Z907,Z907⟩,⟨(R u43 Z1789 43),Z6540,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R (R Z1252 u84 84) u87 87) 88),(R Z5203 u84 84),(R u88 (R (R Z1252 u84 84) u87 87) 88),(R u88 (R (R Z1252 u84 84) u87 87) 88)⟩,⟨Z2059,Z6809,Z2059,Z2059⟩,⟨(R u23 Z2791 23),Z7417,(R u23 Z2791 23),(R u23 Z2791 23)⟩⟩,⟨⟨Z309,(R (R Z4132 u14 14) u78 78),Z309,Z309⟩,⟨(R u27 Z1418 27),Z5798,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u107 Z2240 107),(R (R Z6945 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2984,(R (R Z7566 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u12 Z579 12),Z4692,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u27 (R u23 Z1589 23) 27),(R (R Z6230 u64 64) u128 128),(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7149,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3181 u64 64),Z7792,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z993,(R (R (R Z5081 u14 14) u78 78) u84 84),Z993,Z993⟩,⟨Z1858,(R (R Z6598 u64 64) u128 128),Z1858,Z1858⟩,⟨(R u113 Z2617 113),(R Z7303 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1314,Z5301,Z1314,Z1314⟩,⟨Z2085,Z6857,Z2085,Z2085⟩,⟨(R Z2836 u87 87),Z7455,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z353,(R (R Z4168 u14 14) u78 78),Z353,Z353⟩,⟨(R (R Z1461 u84 84) u91 91),Z5972,(R (R Z1461 u84 84) u91 91),(R (R Z1461 u84 84) u91 91)⟩,⟨(R u107 Z2273 107),Z6997,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 (R u27 Z3009 27) 43),Z7620,(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨(R (R Z749 u11 11) u16 16),(R (R Z4763 u14 14) u78 78),(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z6296,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2507 113),(R Z7173 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3211,Z7823,Z3211,Z3211⟩⟩,⟨⟨Z1100,(R (R Z5101 u14 14) u78 78),Z1100,Z1100⟩,⟨Z1884,Z6694,Z1884,Z1884⟩,⟨Z2666,(R Z7330 u16 16),Z2666,Z2666⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3861,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1336,Z5441,Z1336,Z1336⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6885 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u88 Z2870 88),(R (R Z7478 u64 64) u128 128),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u88 Z389 88),(R (R Z4184 u14 14) u78 78),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u93 Z1510 93),(R Z6040 u16 16),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2313 109),Z7023,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3075 u64 64),(R (R Z7729 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R Z4798 u84 84),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6392,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z7201 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3325,Z7849,Z3325,Z3325⟩⟩,⟨⟨Z1128,(R (R Z5155 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u38 Z1962 38),Z6744,(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R u113 Z2713 113),(R Z7368 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36012 ok36012)
