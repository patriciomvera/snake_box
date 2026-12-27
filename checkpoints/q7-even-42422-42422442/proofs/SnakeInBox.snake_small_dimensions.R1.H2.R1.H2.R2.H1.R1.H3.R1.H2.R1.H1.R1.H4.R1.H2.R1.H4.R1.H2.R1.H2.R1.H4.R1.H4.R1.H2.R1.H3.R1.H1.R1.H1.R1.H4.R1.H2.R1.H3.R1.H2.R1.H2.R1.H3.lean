import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s37973 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1711436586065756268) (lf 107762877497392) (lf 57349)) (node (lf 12550627475) (lf 1008913530189774888) (lf 12550627475) (lf 12550627475)) (node (lf 11585104751532957909034) (lf 8264916051025648255006) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1728663) (lf 122607895838776) (lf 1728663) (lf 1728663))) (node (node (lf 79791760605869320014209028) (lf 3178789) (lf 9002839860469435924516) (lf 79791760605869320014209028)) (node (lf 1026915284114751620) (lf 1135014320964337722) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575585) (lf 7822257249148155150376) (lf 12953575585) (lf 12953575585)) (node (lf 16980353237) (lf 1099008065611399276) (lf 16980353237) (lf 16980353237))) (node (node (lf 113809185431691) (lf 3490135) (lf 8707746006181656166450) (lf 113809185431691)) (node (lf 59926403964965) (lf 8264852992934283558928) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262138234951729288) (lf 900825483422728244) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040927463) (lf 1062937482385784844) (lf 16040927463) (lf 16040927463))) (node (node (lf 83418980840614172431630340) (lf 878304191582781456) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987412501) (lf 774702702281457688) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750395977) (lf 9298059838636526469184) (lf 53331750395977) (lf 53331750395977)) (node (lf 909391) (lf 6272631656766815633428) (lf 909391) (lf 909391)))) (node (node (node (lf 1597579) (lf 25636487230) (lf 1098979474886524984) (lf 1597579)) (node (lf 88521357615247) (lf 105557411659811) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953542829) (lf 9297978755151535980574) (lf 12953542829) (lf 12953542829)) (node (lf 729161) (lf 1004403882979688484) (lf 729161) (lf 729161))) (node (node (lf 7379454313395251101828) (lf 3227955) (lf 936839987327270950) (lf 7379454313395251101828)) (node (lf 22542605918217) (lf 1135014321366990912) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943859833552900) (lf 864785690750517292) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876645) (lf 1071944681372106760) (lf 876645) (lf 876645))) (node (node (lf 26939175854089) (lf 3260771) (lf 9002947964452679057476) (lf 26939175854089)) (node (lf 1062944631225090188) (lf 918813493921480720) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388872717) (lf 1008919572671742004) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608430249) (lf 7010528436916257636364) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3691241495) (lf 107212584681496) (lf 3691241495) (lf 3691241495)) (node (lf 101717107957911) (lf 1008889885857579032) (lf 101717107957911) (lf 101717107957911)) (node (lf 14027448465) (lf 9298086866831360507980) (lf 14027448465) (lf 14027448465)) (node (lf 16846332147) (lf 1062930883168043028) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 8560036937906308562980) (lf 10000343173)) (node (lf 123705863954577) (lf 138549404860468) (lf 123705863954577) (lf 123705863954577)) (node (lf 4362592311) (lf 7822338308443889827870) (lf 4362592311) (lf 4362592311)) (node (lf 1007643) (lf 950360687853895722) (lf 1007643) (lf 1007643))) (node (node (lf 7453250302387237781643) (lf 3440961) (lf 6789203553321033809962) (lf 7453250302387237781643)) (node (lf 57727649128457) (lf 1135019267223158860) (lf 57727649128457) (lf 57727649128457)) (node (lf 98531217785703672605851654) (lf 7379562415175108132908) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925283) (lf 828737101985349640) (lf 1925283) (lf 1925283))) (node (node (lf 114908697059465) (lf 3252619) (lf 114908697059465) (lf 114908697059465)) (node (lf 7449600039) (lf 7600923328666862616592) (lf 7449600039) (lf 7449600039)) (node (lf 121509793800333) (lf 8265042165009354391606) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943787) (lf 8707691942095406694412) (lf 16040943787) (lf 16040943787))) (node (node (lf 10330573028832560988180) (lf 1135014318682636312) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953558581) (lf 7379562404179991855128) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728707) (lf 950340894631034892) (lf 1728707) (lf 1728707)) (node (lf 112434676543674628493180980) (lf 9003074038853966594068) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 13355786375) (lf 3424537) (lf 1062939679261065252) (lf 13355786375)) (node (lf 1400995) (lf 1008906383028650038) (lf 1400995) (lf 1400995)) (node (lf 106115691372703) (lf 8264916056523206393896) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224371956932425629850) (lf 129756532932656) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 112709673787525) (lf 3359055) (lf 1098976173398310960) (lf 112709673787525)) (node (lf 1044936279962468488) (lf 1135030264486920288) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 99135754527527676485877828) (lf 9298167914032467279916) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443580645) (lf 639588116121894924) (lf 16443580645) (lf 16443580645))) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (node (lf 92487031301390908245950482) (lf 711652307498156056) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405666967695) (lf 7822320309438543102010) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127639757) (lf 6789149494732342476814) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 119309428007049) (lf 1134996726899245086) (lf 119309428007049) (lf 119309428007049)) (node (lf 35737953443865) (lf 9298113859841822457880) (lf 35737953443865) (lf 35737953443865)) (node (lf 9003002018649834406036) (lf 1004407180038225934) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1693417238545760312) (lf 882796797167697958) (lf 1693417238545760312) (lf 1693417238545760312))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1711436585663037532) (lf 130852622024752) (lf 77978150488493595035746308)) (node (lf 1279072873453092876) (lf 878307491996762156) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 12819325099) (lf 864777994169122846) (lf 12819325099) (lf 12819325099)) (node (lf 2023623) (lf 129756533358700) (lf 2023623) (lf 2023623))) (node (node (lf 110511187370119) (lf 3309861) (lf 9002866882067200196644) (lf 110511187370119)) (node (lf 88859811120682653817520134) (lf 918841539252813888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581241) (lf 7527136365566029725736) (lf 1581241) (lf 1581241)) (node (lf 1827023) (lf 7674476113383164837896) (lf 1827023) (lf 1827023))) (node (node (lf 113810124955787) (lf 3490139) (lf 8707718987882426777656) (lf 113810124955787)) (node (lf 59926672416781) (lf 7084306408210998558736) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302231115) (lf 1008911876090232884) (lf 5302231115) (lf 5302231115)) (node (lf 16577847527) (lf 738667307924226060) (lf 16577847527) (lf 16577847527))) (node (node (lf 954846693886673028) (lf 954852740864573456) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64324987297813) (lf 7379472332187444281368) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396576851988690042896) (lf 9298077853035035983936) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1958125) (lf 7010501419716539875348) (lf 1958125) (lf 1958125)))) (node (node (node (lf 1089541) (lf 16980385985) (lf 1062957274937262148) (lf 1089541)) (node (lf 105014166282383) (lf 109962102112308) (lf 105014166282383) (lf 105014166282383)) (node (lf 12886425772) (lf 7822257243650597011486) (lf 12886425772) (lf 12886425772)) (node (lf 14564368585) (lf 1062972118612672548) (lf 14564368585) (lf 14564368585))) (node (node (lf 1138699) (lf 3391797) (lf 7010564480006927826982) (lf 1138699)) (node (lf 57727649128487) (lf 954873085252239432) (lf 57727649128487) (lf 57727649128487)) (node (lf 125908377215173) (lf 1008900880973856812) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 6567779555349635563528) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 44531361882121) (lf 3211625) (lf 44531361882121) (lf 44531361882121)) (node (lf 7449485355) (lf 1134986279256490000) (lf 7449485355) (lf 7449485355)) (node (lf 100344237589254090412032012) (lf 1135030259721961524) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638012073) (lf 828739301008605196) (lf 15638012073) (lf 15638012073))) (node (node (lf 12282175639) (lf 878304192119652376) (lf 12282175639) (lf 12282175639)) (node (lf 135802102669479) (lf 7379517368183718068248) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101206733) (lf 8265096221399022469198) (lf 15101206733) (lf 15101206733)) (node (lf 9224480056519836713138) (lf 7674647256766074994708) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 11074117765) (lf 3244301) (lf 6789167521225479897124) (lf 11074117765)) (node (lf 123708011454617) (lf 878304194132918326) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228341815) (lf 9298086841542593069086) (lf 4228341815) (lf 4228341815)) (node (lf 1810635) (lf 1044951123436044330) (lf 1810635) (lf 1810635))) (node (node (lf 1140957189) (lf 3178821) (lf 8560118005998136262698) (lf 1140957189)) (node (lf 128104447402149) (lf 1008919579315667022) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503843527) (lf 8265006130714777223212) (lf 15503843527) (lf 15503843527)) (node (lf 1876069) (lf 8707664918298619166728) (lf 1876069) (lf 1876069))) (node (node (lf 114909770817677) (lf 3449251) (lf 114909770817677) (lf 114909770817677)) (node (lf 3288702993) (lf 7527172381168909221904) (lf 3288702993) (lf 3288702993)) (node (lf 8117504253868195217548) (lf 9298077847537477845046) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 9002947933666353479692) (lf 1941613) (lf 1941613))) (node (node (lf 88520954929301) (lf 107212987334686) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737953558569) (lf 8265006119719660945432) (lf 35737953558569) (lf 35737953558569)) (node (lf 64327135043605) (lf 950352989259120652) (lf 64327135043605) (lf 64327135043605)) (node (lf 138554908754148) (lf 801730904363253796) (lf 138554908754148) (lf 138554908754148)))) (node (node (node (lf 11208417415) (lf 3375389) (lf 7231925407792333471780) (lf 11208417415)) (node (lf 88253503491431971867082756) (lf 864793393975787578) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 864796144299327646) (lf 864783491727261736) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8389402717) (lf 1004403883919212594) (lf 8389402717) (lf 8389402717))) (node (node (lf 918828891648401546) (lf 3211601) (lf 1098979471933243440) (lf 918828891648401546)) (node (lf 90068884532266470469812234) (lf 6715299469142098378768) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135754527527676485861384) (lf 918834384642424884) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676933) (lf 666609713886167052) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013756563) (lf 3441023) (lf 12013756563) (lf 12013756563)) (node (lf 133603213631667) (lf 7526983234382605828120) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092566125297862) (lf 8265060181606887161914) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906676909) (lf 9002812826777043746830) (lf 15906676909) (lf 15906676909))) (node (node (lf 7969822186296669536392) (lf 92362466721827) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288719529) (lf 6715371534432717832222) (lf 106115288719529) (lf 106115288719529)) (node (lf 729111) (lf 1004392886789505044) (lf 729111) (lf 729111)) (node (lf 8389615675) (lf 1098969579281874982) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 1335429) (lf 2072821) (lf 1062947379332612146) (lf 1335429)) (node (lf 156136825323532) (lf 1008913530458210348) (lf 156136825323532) (lf 156136825323532)) (node (lf 12550824091) (lf 954849988058710046) (lf 12550824091) (lf 12550824091)) (node (lf 1777753) (lf 1004393987374891044) (lf 1777753) (lf 1777753))) (node (node (lf 92919001325701) (lf 3162411) (lf 9003074047650059616292) (lf 92919001325701)) (node (lf 819747502366670982) (lf 954868685058244672) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 581699) (lf 9298023796645367906344) (lf 581699) (lf 581699)) (node (lf 1585320401323098192) (lf 7674512142180183867400) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 927820697673220230) (lf 3408225) (lf 9002893914660080746552) (lf 927820697673220230)) (node (lf 11611234469) (lf 7084324422609508073488) (lf 11611234469) (lf 11611234469)) (node (lf 15772278987) (lf 954873077803057204) (lf 15772278987) (lf 15772278987)) (node (lf 15503777959) (lf 8707601870102859120652) (lf 15503777959) (lf 15503777959))) (node (node (lf 116558434312324) (lf 1134996725959720976) (lf 116558434312324) (lf 116558434312324)) (node (lf 1499191) (lf 9297933715856727310360) (lf 1499191) (lf 1499191)) (node (lf 123709085573325) (lf 8265096213702441074752) (lf 123709085573325) (lf 123709085573325)) (node (lf 1958097) (lf 6789149498030877360148) (lf 1958097) (lf 1958097)))) (node (node (node (lf 4630585349) (lf 3227907) (lf 1098992669026058320) (lf 4630585349)) (node (lf 8191210140627843104918) (lf 113254932701236) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16913006764) (lf 7527136360068471586846) (lf 16913006764) (lf 16913006764)) (node (lf 14564270233) (lf 1004396186532397094) (lf 14564270233) (lf 14564270233))) (node (node (lf 10403029131) (lf 3424567) (lf 8781478932684030279718) (lf 10403029131)) (node (lf 31339370061861) (lf 1135017068199903304) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412670172896167502018) (lf 7822239236948668891180) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876163) (lf 9002749773083725561864) (lf 1876163) (lf 1876163))) (node (node (lf 10035389073414974177288) (lf 3195245) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4228259855) (lf 8264961079325340647440) (lf 4228259855) (lf 4228259855)) (node (lf 130305886871749) (lf 9297996782744185028662) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742763) (lf 1062926485121531916) (lf 7315742763) (lf 7315742763))) (node (node (lf 12282224791) (lf 918841536568459288) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322663) (lf 8264961083723387158552) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709085524113) (lf 122606285029384) (lf 123709085524113) (lf 123709085524113)) (node (lf 68727329415221) (lf 7674674278363839266836) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 13221798021) (lf 3457297) (lf 8707628904894762926116) (lf 13221798021)) (node (lf 1008911880453079184) (lf 878307492667850806) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 516155) (lf 774711498374479912) (lf 516155) (lf 516155)) (node (lf 2056415) (lf 1098994318964588586) (lf 2056415) (lf 2056415))) (node (node (lf 3020005381) (lf 3342661) (lf 9002866885365735079978) (lf 3020005381)) (node (lf 101716168319113) (lf 1008922871206674499) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 8265042159511796252716) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 7674701293364533772296) (lf 7047258149) (lf 7047258149))) (node (node (lf 936828446616682632) (lf 3187075) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 26941055115281) (lf 9298077826646756917264) (lf 26941055115281) (lf 26941055115281)) (node (lf 8707854109071898083468) (lf 9298113876334496874550) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13429788191944845590572) (lf 87970460073998) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 88520954912905) (lf 864780749256523806) (lf 88520954912905) (lf 88520954912905)) (node (lf 3825655849) (lf 9298059816646293913624) (lf 3825655849) (lf 3825655849)) (node (lf 102762974708232082422267924) (lf 1004407179904008204) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 138554908639444) (lf 1044925284241702948) (lf 138554908639444) (lf 138554908639444)))) (node (node (node (lf 13745036271621) (lf 3490077) (lf 8781451909986754379812) (lf 13745036271621)) (node (lf 88255274414894044026257412) (lf 927848738104918074) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738356228145) (lf 954855485616848936) (lf 35738356228145) (lf 35738356228145)) (node (lf 761941) (lf 1004407182856798264) (lf 761941) (lf 761941))) (node (node (lf 2080514063) (lf 3424597) (lf 1099009158747635760) (lf 2080514063)) (node (lf 1053936882281627786) (lf 7822104113566684741648) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107132035269) (lf 1135007169977434164) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 9002677717688710758412) (lf 15369543845) (lf 15369543845))) (node (node (lf 5704425491) (lf 878285499884830736) (lf 5704425491) (lf 5704425491)) (node (lf 1089971177395601554) (lf 6346436649659320827928) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8781650092016033906830) (lf 9298086856935755857978) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127590605) (lf 765699907515662356) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 253979) (lf 819747502097350696) (lf 253979) (lf 253979)) (node (lf 864792845495894168) (lf 8264898036627138740254) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1540279456575832086) (lf 116009483894820) (lf 1540279456575832086) (lf 1540279456575832086)) (node (lf 16980599027) (lf 882798996190953514) (lf 16980599027) (lf 16980599027))))) (node (node (node (node (lf 1335431) (lf 16980484317) (lf 936849888300892216) (lf 1335431)) (node (lf 1288063580369010710) (lf 1135014320024813612) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 105015911276715) (lf 7084369466302363254814) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385241) (lf 122606552743972) (lf 5973385241) (lf 5973385241))) (node (node (lf 110512261177481) (lf 3211569) (lf 8707628905994274553894) (lf 110512261177481)) (node (lf 1035927981061849222) (lf 1008911880586788928) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 8265069178910537269288) (lf 1613893) (lf 1613893)) (node (lf 15101272225) (lf 828750301493657608) (lf 15101272225) (lf 15101272225))) (node (node (lf 1187857) (lf 3514795) (lf 9003074058645175894072) (lf 1187857)) (node (lf 11611185293) (lf 819734300642934800) (lf 11611185293) (lf 11611185293)) (node (lf 59928820162635) (lf 954875276826345524) (lf 59928820162635) (lf 59928820162635)) (node (lf 7047028777) (lf 7674593209172499939340) (lf 7047028777) (lf 7047028777))) (node (node (lf 1677910023) (lf 774702701744513048) (lf 1677910023) (lf 1677910023)) (node (lf 11437260579666835947542) (lf 900803493190074392) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 14027448521) (lf 8265096218100487585864) (lf 14027448521) (lf 14027448521)) (node (lf 1908945) (lf 8707628896098669903892) (lf 1908945) (lf 1908945)))) (node (node (node (lf 2483200005) (lf 3293443) (lf 747687701318516772) (lf 2483200005)) (node (lf 88521357598865) (lf 123156241842228) (lf 88521357598865) (lf 88521357598865)) (node (lf 35738356244511) (lf 9298023791147809767454) (lf 35738356244511) (lf 35738356244511)) (node (lf 680011) (lf 1004407181648838694) (lf 680011) (lf 680011))) (node (node (lf 11476787339) (lf 3391803) (lf 828755793683021866) (lf 11476787339)) (node (lf 57728185999397) (lf 954875282128011340) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670172895966150788) (lf 7379535393577343860780) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892547) (lf 8560036922513145774088) (lf 1892547) (lf 1892547))) (node (node (lf 79724190736521) (lf 3285391) (lf 79724190736521) (lf 79724190736521)) (node (lf 2886000655) (lf 8264979093723850162192) (lf 2886000655) (lf 2886000655)) (node (lf 114912724033677) (lf 7822284278442500816950) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 8707664920497642422284) (lf 15906726091) (lf 15906726091))) (node (node (lf 31337759301641) (lf 1008895936929988632) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076626847213796245654) (lf 7600896311467144855576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728595) (lf 122604673695752) (lf 1728595) (lf 1728595)) (node (lf 7852564533) (lf 7674701299961603538964) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 2617319431) (lf 3277077) (lf 855774093315014692) (lf 2617319431)) (node (lf 352291) (lf 927848737836482614) (lf 352291) (lf 352291)) (node (lf 4228309023) (lf 7379472340983537303592) (lf 4228309023) (lf 4228309023)) (node (lf 1728667) (lf 116011227922480) (lf 1728667) (lf 1728667))) (node (node (lf 95117487743115) (lf 3375437) (lf 9003083058147849257002) (lf 95117487743115)) (node (lf 828755251310133384) (lf 1135023667417153620) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729796874309) (lf 8265069181109560524844) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 8781587002582412951560) (lf 7852564549) (lf 7852564549))) (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 9298113855443775946768) (lf 1466419) (lf 1466419)) (node (lf 12322920481182758551566) (lf 7600923351756606799930) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13429788191944442740780) (lf 1044923084010487822) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 119307280490633) (lf 927848736225869854) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362543157) (lf 7822347312344609701912) (lf 4362543157) (lf 4362543157)) (node (lf 134705007206549) (lf 950352989393338382) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852597305) (lf 91270202916902) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 79790579942186610048679940) (lf 3440927) (lf 7674674287159932289060) (lf 79790579942186610048679940)) (node (lf 774711505958748292) (lf 954870335869190202) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 175926223028272) (lf 7084369471799921393704) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305045) (lf 1098994319904112696) (lf 15101305045) (lf 15101305045))) (node (node (lf 43432789794827) (lf 3359063) (lf 8781478939281100046386) (lf 43432789794827)) (node (lf 26941055131685) (lf 6715326490739862650896) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668906121) (lf 927843783054671924) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274535) (lf 801728703997820940) (lf 7047274535) (lf 7047274535))) (node (node (lf 46732801155093) (lf 89619861766160) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638579221) (lf 7527028270378879615000) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535523155985) (lf 7527172407557188288576) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449960527) (lf 936836693356052500) (lf 7449960527) (lf 7449960527))) (node (node (lf 3959676955) (lf 918841537642201128) (lf 3959676955) (lf 3959676955)) (node (lf 105565532782744) (lf 7084324430306089467934) (lf 105565532782744) (lf 105565532782744)) (node (lf 2023641) (lf 122606956314666) (lf 2023641) (lf 2023641)) (node (lf 16846250171) (lf 1098971778305130538) (lf 16846250171) (lf 16846250171)))))) (node (node (node (node (node (lf 90117) (lf 1711436586065756252) (lf 114359947362352) (lf 90117)) (node (lf 12550627467) (lf 1134999476013858856) (lf 12550627467) (lf 12550627467)) (node (lf 11585104751532957909018) (lf 9297933719155262193694) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1827015) (lf 122608298491966) (lf 1827015) (lf 1827015))) (node (node (lf 84122371432583) (lf 3195173) (lf 7674701308757696561188) (lf 84122371432583)) (node (lf 1368103) (lf 900825489529700416) (lf 1368103) (lf 1368103)) (node (lf 1581247) (lf 8264979106917989695528) (lf 1581247) (lf 1581247)) (node (lf 16980353229) (lf 5239505895649074839560) (lf 16980353229) (lf 16980353229))) (node (node (lf 87420906365063) (lf 3539287) (lf 9002893911361545863218) (lf 87420906365063)) (node (lf 59926403964941) (lf 9297870661063897497616) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443769480) (lf 918839882200645684) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577798375) (lf 1071944681640542220) (lf 16577798375) (lf 16577798375))) (node (node (lf 117108257235091) (lf 864780748316999696) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339638464533) (lf 6715389545532692463640) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535388905489) (lf 7600977398250670227520) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040943823) (lf 738671705970737172) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 1335443) (lf 210014909087806) (lf 1062953976402378814) (lf 1335443)) (node (lf 105014166282395) (lf 105564055535668) (lf 105014166282395) (lf 105014166282395)) (node (lf 16980123835) (lf 7084387480700872769566) (lf 16980123835) (lf 16980123835)) (node (lf 5973286937) (lf 1004407181514620964) (lf 5973286937) (lf 5973286937))) (node (node (lf 7379454317793297612932) (lf 3277107) (lf 1044926379994775590) (lf 7379454317793297612932)) (node (lf 57727112241189) (lf 918844288233209928) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747322053) (lf 900814488306352172) (lf 117111747322053) (lf 117111747322053)) (node (lf 876647) (lf 1098966279136378888) (lf 876647) (lf 876647))) (node (node (lf 44531361898505) (lf 3309923) (lf 9003074065242245660740) (lf 44531361898505)) (node (lf 3288686631) (lf 927820693310439440) (lf 3288686631) (lf 3288686631)) (node (lf 59928820162573) (lf 1135020364117164084) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241481) (lf 8707628891700623392780) (lf 15638241481) (lf 15638241481))) (node (node (lf 10268893331) (lf 819744752580083736) (lf 10268893331) (lf 10268893331)) (node (lf 135802102669491) (lf 1134990677303001112) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709085556937) (lf 8265096220299510841420) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662515) (lf 1098959680723877908) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11074084997) (lf 3178761) (lf 9002758795676143108132) (lf 11074084997)) (node (lf 123708011454623) (lf 138546787147828) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592287) (lf 8265060166213724373022) (lf 4362592287) (lf 4362592287)) (node (lf 12765696388744587329562) (lf 950363986388828202) (lf 12765696388744587329562) (lf 12765696388744587329562))) (node (node (lf 1155085) (lf 3506497) (lf 7010564482205951082538) (lf 1155085)) (node (lf 57728185999369) (lf 1135019269370642508) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893181639) (lf 7527136367765052981292) (lf 13893181639) (lf 13893181639)) (node (lf 1990851) (lf 936823494652854280) (lf 1990851) (lf 1990851))) (node (node (lf 114909770817679) (lf 3375481) (lf 114909770817679) (lf 114909770817679)) (node (lf 7449403407) (lf 7822284257551779889168) (lf 7449403407) (lf 7449403407)) (node (lf 130305886822541) (lf 9298059833138968330294) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846250155) (lf 9002839847275296391180) (lf 16846250155) (lf 16846250155))) (node (node (lf 84628054252196339615170568) (lf 756694358199435294) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339772813353) (lf 7527136356769936703512) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990867) (lf 87970326142988) (lf 1990867) (lf 1990867)) (node (lf 139104664576213) (lf 747687708834709540) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 10134610055) (lf 3473689) (lf 1098968476816900132) (lf 10134610055)) (node (lf 1466531) (lf 1008913531129298998) (lf 1466531) (lf 1466531)) (node (lf 105015911309471) (lf 9297933724652820332584) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810525) (lf 130856849883184) (lf 1810525) (lf 1810525))) (node (node (lf 112711552868493) (lf 3440975) (lf 855785088431358000) (lf 112711552868493)) (node (lf 1044936279962452104) (lf 5829855753602429288464) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 99135164195684672269221896) (lf 837769590141796404) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241477) (lf 7674485122781442850828) (lf 15638241477) (lf 15638241477))) (node (node (lf 10403094675) (lf 3359103) (lf 10403094675) (lf 10403094675)) (node (lf 92487031319405306755432466) (lf 6715326495137909162008) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 113813078204559) (lf 8265042167208377647162) (lf 113813078204559) (lf 113813078204559)) (node (lf 130307900154029) (lf 6789167509130851991566) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 6789122479188201341064) (lf 1135014319085289502) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362543145) (lf 9298167903037351002136) (lf 4362543145) (lf 4362543145)) (node (lf 9002984002601856041108) (lf 1071979316391034894) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 206715166064696) (lf 936839992696242214) (lf 206715166064696) (lf 206715166064696))))) (node (node (node (node (lf 1106053) (lf 2072827) (lf 134151156957232) (lf 1106053)) (node (lf 156136825372692) (lf 900827139401121836) (lf 156136825372692) (lf 156136825372692)) (node (lf 12819325083) (lf 900806791724957726) (lf 12819325083) (lf 12819325083)) (node (lf 1630359) (lf 129757338665068) (lf 1630359) (lf 1630359))) (node (node (lf 84122371432581) (lf 3326245) (lf 8707745998485074772004) (lf 84122371432581)) (node (lf 100616656707719) (lf 927847087293972544) (lf 100616656707719) (lf 100616656707719)) (node (lf 1581217) (lf 7600923341861002149928) (lf 1581217) (lf 1581217)) (node (lf 1826975) (lf 720654014831771656) (lf 1826975) (lf 1826975))) (node (node (lf 113810124955783) (lf 3539291) (lf 8781505964177399201848) (lf 113810124955783)) (node (lf 59926403915789) (lf 7379454313390888255504) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893214411) (lf 1135012667535654964) (lf 13893214411) (lf 13893214411)) (node (lf 16040911047) (lf 6567779557548658819084) (lf 16040911047) (lf 16040911047))) (node (node (lf 116558434312338) (lf 954870333050617872) (lf 116558434312338) (lf 116558434312338)) (node (lf 11363446580124630417428) (lf 7527046284777389129752) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 12396644407632502259728) (lf 7822347334334842257472) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16040960209) (lf 7674584206371291693076) (lf 16040960209) (lf 16040960209)))) (node (node (node (lf 872488965) (lf 1843393) (lf 1071964474192019524) (lf 872488965)) (node (lf 105014032031887) (lf 112161125400628) (lf 105014032031887) (lf 105014032031887)) (node (lf 16913006778) (lf 8264979101420431556638) (lf 16913006778) (lf 16913006778)) (node (lf 14564368537) (lf 1098994318561935396) (lf 14564368537) (lf 14564368537))) (node (node (lf 1006739467) (lf 3522869) (lf 7674674288259443916838) (lf 1006739467)) (node (lf 31338833174537) (lf 1008916278633300040) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111478853765) (lf 1135001672419278892) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 6789140484234552836104) (lf 1892581) (lf 1892581))) (node (node (lf 44533509398541) (lf 3309929) (lf 44533509398541) (lf 44533509398541)) (node (lf 4228259879) (lf 6863008529720864587792) (lf 4228259879) (lf 4228259879)) (node (lf 100344827939109294114947084) (lf 7084387493895012302902) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1049465172316979368) (lf 855760899175481356) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10671546515) (lf 864780748853870616) (lf 10671546515) (lf 10671546515)) (node (lf 105015642841255) (lf 7527091320773662916632) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085556881) (lf 9298113889528636407886) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007157) (lf 8707664924895688933396) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13221601413) (lf 3293453) (lf 7010528450110397169700) (lf 13221601413)) (node (lf 864779649745617040) (lf 864791188308672547) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 34638576148511) (lf 8265096195010743402526) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056413) (lf 1062965521945559082) (lf 2056413) (lf 2056413))) (node (node (lf 3020038157) (lf 3195205) (lf 8707691958588081111082) (lf 3020038157)) (node (lf 101716168335497) (lf 1135020368882270286) (lf 101716168335497) (lf 101716168335497)) (node (lf 13893165191) (lf 9298023798844391161900) (lf 13893165191) (lf 13893165191)) (node (lf 7315726437) (lf 9002812823478508863496) (lf 7315726437) (lf 7315726437))) (node (node (lf 114909770817673) (lf 3473785) (lf 114909770817673) (lf 114909770817673)) (node (lf 4362477609) (lf 9298059812248247402512) (lf 4362477609) (lf 4362477609)) (node (lf 8707800064226900869260) (lf 8265069186607118663734) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792478797) (lf 9003074034455920082956) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 84122774184073) (lf 819744752982736926) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558553) (lf 9298023787849274884120) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762974726248130400632900) (lf 950357387305697292) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 138554908754132) (lf 828752502127525924) (lf 138554908754132) (lf 138554908754132)))) (node (node (node (lf 13356032135) (lf 3391773) (lf 7674647265562168016932) (lf 13356032135)) (node (lf 88255274414894044227608610) (lf 878307492936286266) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 105565935583390) (lf 900812289283096616) (lf 105565935583390) (lf 105565935583390)) (node (lf 794717) (lf 1062965522482430002) (lf 794717) (lf 794717))) (node (node (lf 918828891447050372) (lf 3293521) (lf 1062953972912341040) (lf 918828891447050372)) (node (lf 129204227498123) (lf 6862873421732043227152) (lf 129204227498123) (lf 129204227498123)) (node (lf 128106595147973) (lf 927841584031383604) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 6567707499954620760076) (lf 15906676901) (lf 15906676901))) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133602945163411) (lf 7822131139562495524888) (lf 133602945163411) (lf 133602945163411)) (node (lf 8191291231262545068174) (lf 9298077849736501100602) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980484301) (lf 8560117990604973473806) (lf 16980484301) (lf 16980484301))) (node (node (lf 7969822190145161576584) (lf 92369915904040) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115288719513) (lf 6862945487022662680606) (lf 106115288719513) (lf 106115288719513)) (node (lf 680007) (lf 950352989795991572) (lf 680007) (lf 680007)) (node (lf 1007731) (lf 93469226172458) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1597573) (lf 2072813) (lf 1098976176351641650) (lf 1597573)) (node (lf 1302559) (lf 1135001672419213347) (lf 1302559) (lf 1302559)) (node (lf 16845856947) (lf 1008893184392462366) (lf 16845856947) (lf 16845856947)) (node (lf 6510288981) (lf 950352990869733412) (lf 6510288981) (lf 6510288981))) (node (node (lf 110511187370117) (lf 3244331) (lf 765703199339659302) (lf 110511187370117)) (node (lf 1035927981128999074) (lf 954868679756505152) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1614019) (lf 7822338313941447966760) (lf 1614019) (lf 1614019)) (node (lf 193520556802136) (lf 8707529810309797806088) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 927828394321764490) (lf 3440993) (lf 8560226100085774745656) (lf 927828394321764490)) (node (lf 11611234445) (lf 7527046280379342618640) (lf 11611234445) (lf 11611234445)) (node (lf 13893197963) (lf 1008916274136809524) (lf 13893197963) (lf 13893197963)) (node (lf 1908841) (lf 9002749775282748817420) (lf 1908841) (lf 1908841))) (node (node (lf 1237015) (lf 1135014318145765392) (lf 1237015) (lf 1237015)) (node (lf 31339772796967) (lf 819738698689445912) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027448525) (lf 9298113881832055013440) (lf 14027448525) (lf 14027448525)) (node (lf 1941737) (lf 765693303735009300) (lf 1941737) (lf 1941737)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1062977066146562152) (lf 1409392645)) (node (lf 8191210140627843104910) (lf 113262784528436) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564735) (lf 7600923336363444011038) (lf 1564735) (lf 1564735)) (node (lf 761931) (lf 122606686961702) (lf 761931) (lf 761931))) (node (node (lf 11476770955) (lf 3506487) (lf 9002839861568947552294) (lf 11476770955)) (node (lf 26940786647049) (lf 1135017065582231619) (lf 26940786647049) (lf 26940786647049)) (node (lf 7822338331541218279556) (lf 8264961094718503436332) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876131) (lf 747672308155727880) (lf 1876131) (lf 1876131))) (node (node (lf 10035389090457605750796) (lf 3244397) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 7449600049) (lf 9297978747454954586128) (lf 7449600049) (lf 7449600049)) (node (lf 112713566560397) (lf 7379562420672666271798) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960491) (lf 1098955282677366796) (lf 7449960491) (lf 7449960491))) (node (node (lf 12282159239) (lf 927848735823216664) (lf 12282159239) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 9297978751853001097240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14027399313) (lf 1004392885984198664) (lf 14027399313) (lf 14027399313)) (node (lf 8389566549) (lf 8707691946493453205524) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 7231862348606289805445) (lf 3490065) (lf 9002776810074652622884) (lf 7231862348606289805445)) (node (lf 1008911880453030032) (lf 900819991971561526) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 4228341791) (lf 6715389554328785485864) (lf 4228341791) (lf 4228341791)) (node (lf 1826971) (lf 116010422517808) (lf 1826971) (lf 1826971))) (node (node (lf 5167489029) (lf 3293511) (lf 8707746001783609655338) (lf 5167489029)) (node (lf 128105521160357) (lf 1008922877850550356) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259987013) (lf 9298059827641410191404) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852630117) (lf 7674728314962298044424) (lf 7852630117) (lf 7852630117))) (node (node (lf 936836693155233932) (lf 3219847) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 35737416605713) (lf 8265069165716397735952) (lf 35737416605713) (lf 35737416605713)) (node (lf 1695823) (lf 9298167919530025418806) (lf 1695823) (lf 1695823)) (node (lf 13429720636300764741676) (lf 828750301896310798) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 101715631349909) (lf 878307491057238046) (lf 101715631349909) (lf 101715631349909)) (node (lf 3825655833) (lf 7822338305145354944536) (lf 3825655833) (lf 3825655833)) (node (lf 119311307415701) (lf 950373879980359692) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880247) (lf 1062939682751217700) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 22541666230281) (lf 3522845) (lf 9002812838871671652388) (lf 22541666230281)) (node (lf 95119098552453) (lf 954865381221548067) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047669808) (lf 1008898681950601256) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8389369933) (lf 1044957721445335096) (lf 8389369933) (lf 8389369933))) (node (node (lf 43432789811215) (lf 3473749) (lf 7010591508201761865778) (lf 43432789811215)) (node (lf 8633913990596238000266) (lf 8264825971336519286800) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912455598217) (lf 864793387331960884) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892455) (lf 738678309214519308) (lf 1892455) (lf 1892455))) (node (node (lf 1677893637) (lf 878288798419763216) (lf 1677893637) (lf 1677893637)) (node (lf 1089973376418857106) (lf 756688303771942936) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1712209) (lf 8265096210403906191418) (lf 1712209) (lf 1712209)) (node (lf 139104127393965) (lf 87970862727188) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 221203) (lf 837761900606865448) (lf 221203) (lf 221203)) (node (lf 105565532897448) (lf 9297915704756752678942) (lf 105565532897448) (lf 105565532897448)) (node (lf 1777875) (lf 122606553661476) (lf 1777875) (lf 1777875)) (node (lf 16980599019) (lf 1044928582776586282) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1597575) (lf 25636585582) (lf 1044936279357980728) (lf 1597575)) (node (lf 1288063580369010702) (lf 100066497314868) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 102816351084699) (lf 7527091324072197799966) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288969) (lf 950357388916310052) (lf 6510288969) (lf 6510288969))) (node (node (lf 110512261243017) (lf 3244337) (lf 801731996492890150) (lf 110512261243017)) (node (lf 1384489) (lf 1008911876090257472) (lf 1384489) (lf 1384489)) (node (lf 46734412161093) (lf 8265096200508301541416) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101206689) (lf 855771899257929736) (lf 15101206689) (lf 15101206689))) (node (node (lf 9346855575561) (lf 3539297) (lf 9003083065844430651448) (lf 9346855575561)) (node (lf 15906218149) (lf 837748699420852240) (lf 15906218149) (lf 15906218149)) (node (lf 59928551710789) (lf 1008918473160097844) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282128667113555558440) (lf 765688905688498188) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3691192343) (lf 774708756306296856) (lf 3691192343) (lf 3691192343)) (node (lf 11437260579666835849238) (lf 918817891967991832) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 114912858284177) (lf 9298113886230101524552) (lf 114912858284177) (lf 114912858284177)) (node (lf 130857723298000) (lf 9002776801278559600660) (lf 130857723298000) (lf 130857723298000)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 6567788577942053109796) (lf 4630683653)) (node (lf 106113677910169) (lf 123151745310772) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592315) (lf 7822320294045380313118) (lf 4362592315) (lf 4362592315)) (node (lf 1007699) (lf 116009885630506) (lf 1007699) (lf 1007699))) (node (node (lf 13624270987) (lf 3350935) (lf 855777391849898026) (lf 13624270987)) (node (lf 57727112224777) (lf 954875284275494988) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 7822257251347178405932) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 9002758780282980319240) (lf 1892515) (lf 1892515))) (node (node (lf 88520417992845) (lf 3482023) (lf 88520417992845) (lf 88520417992845)) (node (lf 7449436199) (lf 9297996761853464100880) (lf 7449436199) (lf 7449436199)) (node (lf 121510062301325) (lf 8265006136212335362102) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726059) (lf 9002812825677532119052) (lf 15906726059) (lf 15906726059))) (node (node (lf 31337759285257) (lf 1008889885857701912) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651826838) (lf 7822257240352062128152) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 696403) (lf 855758701561626632) (lf 696403) (lf 696403)) (node (lf 7852433461) (lf 9002866873271107174420) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 2617368583) (lf 3293461) (lf 882795691481890852) (lf 2617368583)) (node (lf 417827) (lf 954863182198259747) (lf 417827) (lf 417827)) (node (lf 516127) (lf 7527046293573482151976) (lf 516127) (lf 516127)) (node (lf 2056395) (lf 122608297689136) (lf 2056395) (lf 2056395))) (node (node (lf 112709673787531) (lf 3391821) (lf 828760191729549360) (lf 112709673787531)) (node (lf 1044936279962468516) (lf 1135030259721961507) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535120437257) (lf 9298086849239174463532) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 9002947931467330224136) (lf 7852564517) (lf 7852564517))) (node (node (lf 1543675923) (lf 3441021) (lf 1543675923) (lf 1543675923)) (node (lf 32439284441139) (lf 9298167898639304491024) (lf 32439284441139) (lf 32439284441139)) (node (lf 12322920481182758518798) (lf 7822284280641524072506) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16980484331) (lf 1071944681774759950) (lf 16980484331) (lf 16980484331))) (node (node (lf 101715631349897) (lf 954870333990141982) (lf 101715631349897) (lf 101715631349897)) (node (lf 31339638497305) (lf 8265069170114444247064) (lf 31339638497305) (lf 31339638497305)) (node (lf 134704470204565) (lf 1004396184921784334) (lf 134704470204565) (lf 134704470204565)) (node (lf 206715971502168) (lf 801732003874881574) (lf 206715971502168) (lf 206715971502168)))) (node (node (node (lf 79791760605864921497911300) (lf 3473695) (lf 8560118002699601379364) (lf 79791760605864921497911300)) (node (lf 1026915284316102818) (lf 1008908582051905594) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1441187619047669808) (lf 8264961092519480180776) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101305037) (lf 1099000916973879352) (lf 15101305037) (lf 15101305037))) (node (node (lf 2080497671) (lf 3408215) (lf 9002839868166017318962) (lf 2080497671)) (node (lf 26941055131661) (lf 6862900443329807499280) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262142083443769540) (lf 954865381221548084) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927751) (lf 828750301762093068) (lf 7449927751) (lf 7449927751))) (node (node (lf 3556941829) (lf 79169333919760) (lf 3556941829) (lf 3556941829)) (node (lf 64325255864371) (lf 7600815246673852039192) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750412361) (lf 7600959383852160712768) (lf 53331750412361) (lf 53331750412361)) (node (lf 909419) (lf 1062937482922655764) (lf 909419) (lf 909419))) (node (node (lf 10671579283) (lf 1008898681950502947) (lf 10671579283) (lf 10671579283)) (node (lf 1531963) (lf 7379472335485979164702) (lf 1531963) (lf 1531963)) (node (lf 1777815) (lf 14161281072) (lf 1777815) (lf 1777815)) (node (lf 1135045111048913082) (lf 97867272699952) (lf 1135045111048913082) (lf 1135045111048913082)))))) (node (node (node (node (node (lf 90119) (lf 1711436586065690716) (lf 127554087092272) (lf 90119)) (node (lf 837756402512576650) (lf 819749701120606252) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11585104751532957843482) (lf 819741997224329246) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2023647) (lf 107762877620292) (lf 2023647) (lf 2023647))) (node (node (lf 92918464454791) (lf 3227941) (lf 8707718976887310499876) (lf 92918464454791)) (node (lf 3691323431) (lf 900827140743299136) (lf 3691323431) (lf 3691323431)) (node (lf 12953575585) (lf 9297996775047603634216) (lf 12953575585) (lf 12953575585)) (node (lf 1135030266232471756) (lf 720652915320127496) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 113809185431687) (lf 3359067) (lf 9002947954557074407474) (lf 113809185431687)) (node (lf 26941055082509) (lf 6346436645261274316816) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443753096) (lf 927847081589604404) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257863) (lf 1098966279404814348) (lf 15638257863) (lf 15638257863))) (node (node (lf 117108257235077) (lf 878307490117713936) (lf 117108257235077) (lf 117108257235077)) (node (lf 64325255864357) (lf 6862963498122637312024) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395921) (lf 7822338327135587500096) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040911055) (lf 6567779561946705330196) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 1597587) (lf 2072801) (lf 1098982773421408318) (lf 1597587)) (node (lf 88521357582479) (lf 105557613084724) (lf 88521357582479) (lf 88521357582479)) (node (lf 16980074669) (lf 7527109338470707314718) (lf 16980074669) (lf 16980074669)) (node (lf 729113) (lf 1044957720103157796) (lf 729113) (lf 729113))) (node (node (lf 7379454317793767399558) (lf 3309875) (lf 1098969576328527910) (lf 7379454317793767399558)) (node (lf 31339370061863) (lf 927851487487967304) (lf 31339370061863) (lf 31339370061863)) (node (lf 125907840344261) (lf 918828887084269612) (lf 125907840344261) (lf 125907840344261)) (node (lf 942183) (lf 6125057697579801018376) (lf 942183) (lf 942183))) (node (node (lf 44533509398543) (lf 3342691) (lf 44533509398543) (lf 44533509398543)) (node (lf 4228259883) (lf 954842291477315600) (lf 4228259883) (lf 4228259883)) (node (lf 59928551661581) (lf 1008922871206674484) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241449) (lf 9002776796880513089548) (lf 15638241449) (lf 15638241449))) (node (node (lf 10671562903) (lf 878301993096364056) (lf 10671562903) (lf 10671562903)) (node (lf 105015777091751) (lf 6863008534118911098904) (lf 105015777091751) (lf 105015777091751)) (node (lf 14027432137) (lf 9298113888429124780108) (lf 14027432137) (lf 14027432137)) (node (lf 16577880243) (lf 6789203541226405904404) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13221568645) (lf 3293449) (lf 765702099828031524) (lf 13221568645)) (node (lf 106113677861009) (lf 138551552344116) (lf 106113677861009) (lf 106113677861009)) (node (lf 532543) (lf 9298077834343338311710) (lf 532543) (lf 532543)) (node (lf 1827037) (lf 950367284923760682) (lf 1827037) (lf 1827037))) (node (node (lf 3020005387) (lf 3522881) (lf 8707664936990316838954) (lf 3020005387)) (node (lf 101716168335525) (lf 954876383787122766) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503794375) (lf 7600923344060025405484) (lf 15503794375) (lf 15503794375)) (node (lf 1990819) (lf 1044909887320358920) (lf 1990819) (lf 1990819))) (node (node (lf 88520417976457) (lf 3408249) (lf 88520417976457) (lf 88520417976457)) (node (lf 7449600015) (lf 8265006115321614434320) (lf 7449600015) (lf 7449600015)) (node (lf 130306960629901) (lf 7822338321638029361206) (lf 130306960629901) (lf 130306960629901)) (node (lf 15772246187) (lf 7674701295563557027852) (lf 15772246187) (lf 15772246187))) (node (node (lf 10330573028832560988168) (lf 878294296917508126) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339772813337) (lf 7600923333064909127704) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728659) (lf 950349690724188172) (lf 1728659) (lf 1728659)) (node (lf 139104664461525) (lf 765702107344224292) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 11208351879) (lf 3490073) (lf 6789203550022498926628) (lf 11208351879)) (node (lf 1351717) (lf 1135007172595253302) (lf 1351717) (lf 1351717)) (node (lf 864796144299327646) (lf 819747494782468136) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510321749) (lf 134154579509296) (lf 6510321749) (lf 6510321749))) (node (node (lf 774698310208405636) (lf 3457359) (lf 1044936275599491120) (lf 774698310208405636)) (node (lf 1400875) (lf 6346364587667236257808) (lf 1400875) (lf 1400875)) (node (lf 99135754527523827993837576) (lf 864791188308672564) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638241445) (lf 6051198665889813790732) (lf 15638241445) (lf 15638241445))) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (node (lf 92487031319406406267060242) (lf 6862900447727854010392) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 131405532717199) (lf 9298059835337991585850) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980484325) (lf 828740400520232974) (lf 16980484325) (lf 16980484325))) (node (node (lf 7969714099905612644488) (lf 774711505823563816) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362543129) (lf 6346436652957855711262) (lf 4362543129) (lf 4362543129)) (node (lf 9003002017000365523092) (lf 122606285127700) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056315) (lf 1062940782262845478) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1138821) (lf 16980599021) (lf 828760198708920370) (lf 1138821)) (node (lf 156136825372684) (lf 918828892922937388) (lf 156136825372684) (lf 156136825372684)) (node (lf 16845889723) (lf 918821190502875166) (lf 16845889723) (lf 16845889723)) (node (lf 2023575) (lf 134151156957267) (lf 2023575) (lf 2023575))) (node (node (lf 92918464454789) (lf 3162407) (lf 8707800041680603316260) (lf 92918464454789)) (node (lf 127005875314855) (lf 927848738507571264) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953526433) (lf 7822284270745919422504) (lf 12953526433) (lf 12953526433)) (node (lf 1843297) (lf 639585917098639368) (lf 1843297) (lf 1843297))) (node (node (lf 711647915559436422) (lf 3318163) (lf 9002866893062316474424) (lf 711647915559436422)) (node (lf 11068532859376786292748) (lf 7527028265980833103888) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 15772262603) (lf 918844280247222324) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 6789140486433576091660) (lf 16040911015) (lf 16040911015))) (node (node (lf 954846693886673028) (lf 1008895936393117712) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11363716797751741530132) (lf 7822194189957278826520) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12396644407632368042000) (lf 8265069192104676802624) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1958121) (lf 8707601874500905631764) (lf 1958121) (lf 1958121)))) (node (node (node (lf 1409359877) (lf 16913268928) (lf 1098986071956291652) (lf 1409359877)) (node (lf 105014031999119) (lf 112163272884276) (lf 105014031999119) (lf 105014031999119)) (node (lf 138551351525548) (lf 9297996769550045495326) (lf 138551351525548) (lf 138551351525548)) (node (lf 15101272265) (lf 1099000915631702052) (lf 15101272265) (lf 15101272265))) (node (node (lf 2885787659) (lf 3359031) (lf 8560118003799113007142) (lf 2885787659)) (node (lf 57728185999399) (lf 1008916280780783688) (lf 57728185999399) (lf 57728185999399)) (node (lf 125908377247941) (lf 7084369473998944649260) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 7674584199774221926408) (lf 1925349) (lf 1925349))) (node (node (lf 44533509398537) (lf 3342697) (lf 44533509398537) (lf 44533509398537)) (node (lf 3288653839) (lf 7084369458605781860368) (lf 3288653839) (lf 3288653839)) (node (lf 100344827939107644646129676) (lf 7822257256844736544822) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1925227) (lf 882782497342357516) (lf 1925227) (lf 1925227))) (node (node (lf 12282159251) (lf 878307490654584856) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322675) (lf 7600878297068635340824) (lf 135802505322675) (lf 135802505322675)) (node (lf 14027432081) (lf 9298167932724164952142) (lf 14027432081) (lf 14027432081)) (node (lf 7852679253) (lf 9002812830075578630164) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 11074183301) (lf 3375377) (lf 7231889378995314442276) (lf 11074183301)) (node (lf 1008894837821472912) (lf 864791194952532022) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4228341815) (lf 9298113863140357341214) (lf 4228341815) (lf 4228341815)) (node (lf 1810587) (lf 1071972721200316458) (lf 1810587) (lf 1810587))) (node (node (lf 5167521805) (lf 3227973) (lf 9002839863767970807850) (lf 5167521805)) (node (lf 128105521160359) (lf 1008922871206674467) (lf 128105521160359) (lf 128105521160359)) (node (lf 15503777927) (lf 7527172396562072010796) (lf 15503777927) (lf 15503777927)) (node (lf 7852597349) (lf 7674674271766769500168) (lf 7852597349) (lf 7852597349))) (node (node (lf 720655664502898824) (lf 3506553) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3288670225) (lf 7822338300747308433424) (lf 3288670225) (lf 3288670225)) (node (lf 8707854109071898132620) (lf 9298086854736732602422) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 59930162339885) (lf 747685508603494414) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 101715094462613) (lf 878301993499017246) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543159) (lf 7822320290746845429784) (lf 4362543159) (lf 4362543159)) (node (lf 102762089264516544363790356) (lf 950360685840629772) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134706416615636) (lf 855774099891798052) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 7305658333200028598407) (lf 3440925) (lf 8560090981101837107236) (lf 7305658333200028598407)) (node (lf 88255274378863047984037892) (lf 900827140340645946) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105565935550622) (lf 918826688061014056) (lf 105565935550622) (lf 105565935550622)) (node (lf 6241820749) (lf 1098994319501459506) (lf 6241820749) (lf 6241820749))) (node (node (lf 918828891648401540) (lf 3375445) (lf 1098982770468175920) (lf 918828891648401540)) (node (lf 837764100167843978) (lf 7084234350616960499728) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912455614601) (lf 954863182198259764) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547845) (lf 6789068428839538032652) (lf 16443547845) (lf 16443547845))) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (node (lf 837769598262853778) (lf 8264852997332330070040) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8781650092566125297806) (lf 7822347331036307374138) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980484269) (lf 9002947934765865107470) (lf 16980484269) (lf 16980484269))) (node (node (lf 7969822190145161560200) (lf 92363473453096) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101717107875993) (lf 7084306415907579953182) (lf 101717107875993) (lf 101717107875993)) (node (lf 679959) (lf 116008409235476) (lf 679959) (lf 679959)) (node (lf 1007723) (lf 801734202898137130) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 1138823) (lf 2072797) (lf 855785095008075832) (lf 1138823)) (node (lf 34636696838159) (lf 1135001675037114412) (lf 34636696838159) (lf 34636696838159)) (node (lf 12550758555) (lf 1134993975837884446) (lf 12550758555) (lf 12550758555)) (node (lf 5973385289) (lf 1004396186398179364) (lf 5973385289) (lf 5973385289))) (node (node (lf 92919001391241) (lf 3457325) (lf 6567806593440074252326) (lf 92919001391241)) (node (lf 1035920284480454790) (lf 954870336271843392) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630403) (lf 8265060171711282511912) (lf 1630403) (lf 1630403)) (node (lf 193520556802128) (lf 765699906710355976) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 927828394321764486) (lf 3473761) (lf 9002947957855609290808) (lf 927828394321764486)) (node (lf 15906218155) (lf 8264916043329066860560) (lf 15906218155) (lf 15906218155)) (node (lf 8634004080183119200394) (lf 1135017065582231604) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7047274569) (lf 6272640659568023879692) (lf 7047274569) (lf 7047274569))) (node (node (lf 1677910035) (lf 878288798956634136) (lf 1677910035) (lf 1677910035)) (node (lf 34638307680295) (lf 837753097467363352) (lf 34638307680295) (lf 34638307680295)) (node (lf 114912858316945) (lf 9298167925027583557696) (lf 114912858316945) (lf 114912858316945)) (node (lf 15906709713) (lf 6567806583544469602324) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 2483134469) (lf 3260675) (lf 1099008062188847212) (lf 2483134469)) (node (lf 8191210140627843072142) (lf 116561319460916) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738356244535) (lf 7822284265248361283614) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007709) (lf 950360687585460262) (lf 1007709) (lf 1007709))) (node (node (lf 13624254603) (lf 3522871) (lf 9002947947960004640806) (lf 13624254603)) (node (lf 57727649128485) (lf 1135017070347386952) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412634141899923931268) (lf 9297978762848117375020) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 6789149491433807593480) (lf 1925351) (lf 1925351))) (node (node (lf 10035389090457605750792) (lf 3309933) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 7449485327) (lf 7084387473004291375120) (lf 7449485327) (lf 7449485327)) (node (lf 130305886871693) (lf 7527136373262611120182) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960235) (lf 6789203536828359393292) (lf 16040960235) (lf 16040960235))) (node (node (lf 1253401) (lf 954870333587488792) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 7084387477402337886232) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101206673) (lf 1004393985495842824) (lf 15101206673) (lf 15101206673)) (node (lf 8389566517) (lf 8781478922788425629716) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1105927) (lf 3522833) (lf 801730896981262372) (lf 1105927)) (node (lf 303139) (lf 900827140072210486) (lf 303139) (lf 303139)) (node (lf 4228309023) (lf 6862963506918730334248) (lf 4228309023) (lf 4228309023)) (node (lf 1728715) (lf 116010825220144) (lf 1728715) (lf 1728715))) (node (node (lf 5167751181) (lf 3424585) (lf 8707908131370195288106) (lf 5167751181)) (node (lf 128104447385737) (lf 1135023662652096547) (lf 128104447385737) (lf 128104447385737)) (node (lf 40136939708425) (lf 8265060173910305767468) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 8560226073697495678984) (lf 7315693637) (lf 7315693637))) (node (node (lf 936836693155233928) (lf 3375485) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35737416572945) (lf 9298086833846011674640) (lf 35737416572945) (lf 35737416572945)) (node (lf 12322920481182758551622) (lf 7379562422871689527354) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 13429788191944845393964) (lf 882793497424855054) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 119307817394325) (lf 900827138461597726) (lf 119307817394325) (lf 119307817394325)) (node (lf 35737953542185) (lf 8265060162915189489688) (lf 35737953542185) (lf 35737953542185)) (node (lf 134704738771093) (lf 1098994316951322636) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577781943) (lf 1098968479770247204) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 40133852274697) (lf 3359007) (lf 7010591500505180471332) (lf 40133852274697)) (node (lf 125905692598437) (lf 954865386523361338) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441187619047669808) (lf 1134999473396023336) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 761933) (lf 1062965522885083192) (lf 761933) (lf 761933))) (node (node (lf 5301739535) (lf 3490133) (lf 7674674294856513683506) (lf 5301739535)) (node (lf 1053944578863022218) (lf 9297843639466133225488) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128107668906181) (lf 900822184887795764) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449944167) (lf 765699906978791436) (lf 7449944167) (lf 7449944167))) (node (node (lf 3556974613) (lf 878294295977984016) (lf 3556974613) (lf 3556974613)) (node (lf 8929061901273685835922) (lf 6715371531134182948888) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535523156041) (lf 9298113878533520130106) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298226494919463764140) (lf 801728704534691860) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 221195) (lf 864783498371137576) (lf 221195) (lf 221195)) (node (lf 105565532897432) (lf 774706000816341022) (lf 105565532897432) (lf 105565532897432)) (node (lf 1827033) (lf 122606687879206) (lf 1827033) (lf 1827033)) (node (lf 16980598971) (lf 1062942981286101034) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 1204363) (lf 25636585534) (lf 1062950677867495480) (lf 1204363)) (node (lf 1288063580368977934) (lf 102265520603188) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 138001260109995) (lf 7822239229252087496734) (lf 138001260109995) (lf 138001260109995)) (node (lf 794713) (lf 1004400584444756004) (lf 794713) (lf 794713))) (node (node (lf 6198790635083801870468) (lf 3326257) (lf 828753594659766310) (lf 6198790635083801870468)) (node (lf 26940786663461) (lf 1008913531800387648) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681079912863791333380) (lf 9298167911833444024360) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8302034753247350751392) (lf 936836692550746120) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 26939175854093) (lf 3162467) (lf 9002947961154144174142) (lf 26939175854093)) (node (lf 130303739076749) (lf 864770297587728400) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710733) (lf 1135019264605519924) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638257865) (lf 6567806579146423091212) (lf 15638257865) (lf 15638257865))) (node (node (lf 2080563219) (lf 774702703288090648) (lf 2080563219) (lf 2080563219)) (node (lf 105015777091763) (lf 927825091356950552) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101206735) (lf 9298167929425630068808) (lf 15101206735) (lf 15101206735)) (node (lf 7852679219) (lf 801722100888240148) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 4630814725) (lf 3326211) (lf 6789149506826970382372) (lf 4630814725)) (node (lf 123705863954585) (lf 123158389325876) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362592311) (lf 8265042151815214858270) (lf 4362592311) (lf 4362592311)) (node (lf 1007691) (lf 122606955397162) (lf 1007691) (lf 1007691))) (node (node (lf 11476885643) (lf 3375425) (lf 1062942977795948586) (lf 11476885643)) (node (lf 31339370061833) (lf 1008918477656555596) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302198343) (lf 8264979109117012951084) (lf 5302198343) (lf 5302198343)) (node (lf 1990891) (lf 7674611221371986198536) (lf 1990891) (lf 1990891))) (node (node (lf 114908697059469) (lf 3178869) (lf 114908697059469) (lf 114908697059469)) (node (lf 7449600043) (lf 7379562399781945344016) (lf 7449600043) (lf 7449600043)) (node (lf 130306155323533) (lf 9298023804341949300790) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846282987) (lf 7010591487311040937996) (lf 16846282987) (lf 16846282987))) (node (node (lf 10330428896601853558792) (lf 1008913529116033048) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076653868811560468630) (lf 8264979098121896673304) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942163) (lf 950373879711924232) (lf 942163) (lf 942163)) (node (lf 68727329300533) (lf 8707745989688981749780) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 9597689991) (lf 3375385) (lf 936838887815643172) (lf 9597689991)) (node (lf 1351843) (lf 954863182198366262) (lf 1351843) (lf 1351843)) (node (lf 106115691405495) (lf 7600833269868454576168) (lf 106115691405495) (lf 106115691405495)) (node (lf 1663131) (lf 116011630624816) (lf 1663131) (lf 1663131))) (node (node (lf 112711552835723) (lf 3457357) (lf 855781789896425520) (lf 112711552835723)) (node (lf 1044928033423917192) (lf 1135030262339436640) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259970569) (lf 8265096202707324796972) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 9003074032256896827400) (lf 6778560549) (lf 6778560549))) (node (node (lf 3422724115) (lf 3473789) (lf 3422724115) (lf 3422724115)) (node (lf 92484965266054652776169490) (lf 6198817661073102192664) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12322920480632667160590) (lf 8265006138411358617658) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 15906726093) (lf 1098966279539032078) (lf 15906726093) (lf 15906726093))) (node (node (lf 119307817394313) (lf 1008895937332641822) (lf 119307817394313) (lf 119307817394313)) (node (lf 3825639465) (lf 9298086838244058185752) (lf 3825639465) (lf 3825639465)) (node (lf 9003002018649834406084) (lf 78070896001038) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 206715971502136) (lf 828753601639153702) (lf 206715971502136) (lf 206715971502136)))) (node (node (node (lf 79791760605869319544422404) (lf 3490079) (lf 8707691955289546227748) (lf 79791760605869319544422404)) (node (lf 8412490009117514285188) (lf 1008913531397734458) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 175926222979120) (lf 9297978760649094119464) (lf 175926222979120) (lf 175926222979120)) (node (lf 16980386013) (lf 1071979319612260414) (lf 16980386013) (lf 16980386013))) (node (node (lf 5301854223) (lf 3424599) (lf 8781505960878864318514) (lf 5301854223)) (node (lf 59926672416811) (lf 7084261372214724771856) (lf 59926672416811) (lf 59926672416811)) (node (lf 7969930299079227113608) (lf 1008908577555300404) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449927719) (lf 936836692819181580) (lf 7449927719) (lf 7449927719))) (node (node (lf 5704425477) (lf 107212047810576) (lf 5704425477) (lf 5704425477)) (node (lf 29140480991253) (lf 8264898033328603856920) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523123217) (lf 7822320312737077985344) (lf 44535523123217) (lf 44535523123217)) (node (lf 7449927759) (lf 1071944682177413140) (lf 7449927759) (lf 7449927759))) (node (node (lf 10671579275) (lf 1008898686447255592) (lf 10671579275) (lf 10671579275)) (node (lf 34638576115755) (lf 7527046288075924013086) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728711) (lf 14966587440) (lf 1728711) (lf 1728711)) (node (lf 2072701) (lf 101165807632432) (lf 2072701) (lf 2072701)))))) (node (node (node (node (node (lf 155659) (lf 14020088513050675347548) (lf 129753110380592) (lf 155659)) (node (lf 156132396138508) (lf 864785697394393132) (lf 156132396138508) (lf 156132396138508)) (node (lf 12819325107) (lf 837756396002246686) (lf 12819325107) (lf 12819325107)) (node (lf 1826967) (lf 114359947386960) (lf 1826967) (lf 1826967))) (node (node (lf 92919001325703) (lf 3260709) (lf 8781505953182282924068) (lf 92919001325703)) (node (lf 6912663591) (lf 918839888039215168) (lf 6912663591) (lf 6912663591)) (node (lf 12953526433) (lf 7379562412976084877352) (lf 12953526433) (lf 12953526433)) (node (lf 1843423) (lf 630578717843881992) (lf 1843423) (lf 1843423))) (node (node (lf 113810124972175) (lf 3391835) (lf 9003074055346641010738) (lf 113810124972175)) (node (lf 59926672416805) (lf 756683905725431824) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663051) (lf 954868679756480564) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 6272631652368769122316) (lf 15638257831) (lf 15638257831))) (node (node (lf 83572884127876) (lf 900827137522073616) (lf 83572884127876) (lf 83572884127876)) (node (lf 64325255864341) (lf 7084324427007554584600) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750363153) (lf 8265060184905422045248) (lf 53331750363153) (lf 53331750363153)) (node (lf 131407344877774) (lf 6789140490831622602772) (lf 131407344877774) (lf 131407344877774)))) (node (node (node (lf 7158066364012550996100) (lf 2072769) (lf 936856485370658884) (lf 7158066364012550996100)) (node (lf 105014166282391) (lf 107215269134388) (lf 105014166282391) (lf 105014166282391)) (node (lf 16980123821) (lf 7600896314765679738910) (lf 16980123821) (lf 16980123821)) (node (lf 15101272277) (lf 1062965521542905892) (lf 15101272277) (lf 15101272277))) (node (node (lf 7379454317793767399556) (lf 3326259) (lf 6789203551122010554406) (lf 7379454317793767399556)) (node (lf 26940786663433) (lf 954873083104755784) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713432342661) (lf 954857684640104492) (lf 112713432342661) (lf 112713432342661)) (node (lf 942187) (lf 738665108900970504) (lf 942187) (lf 942187))) (node (node (lf 26939175837705) (lf 3178857) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288686607) (lf 1008885487811067920) (lf 3288686607) (lf 3288686607)) (node (lf 100344827939109294114947140) (lf 1135023662652096564) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108474212521) (lf 801717702841729036) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10268893319) (lf 837759151089598488) (lf 10268893319) (lf 10268893319)) (node (lf 135802505339063) (lf 7084369463003828371480) (lf 135802505339063) (lf 135802505339063)) (node (lf 114912724066449) (lf 9298167931624653324364) (lf 114912724066449) (lf 114912724066449)) (node (lf 16846315699) (lf 7010564470111323176980) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 10000375941) (lf 3326217) (lf 6567806592340562624548) (lf 10000375941)) (node (lf 123705863905425) (lf 837769597188259894) (lf 123705863905425) (lf 123705863905425)) (node (lf 4362592287) (lf 8265069173412979130398) (lf 4362592287) (lf 4362592287)) (node (lf 1810643) (lf 950373881993625642) (lf 1810643) (lf 1810643))) (node (node (lf 5167489035) (lf 3547567) (lf 9002812842170206535722) (lf 5167489035)) (node (lf 92919941079177) (lf 1008919577168183374) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512007) (lf 7822284272944942678060) (lf 13490512007) (lf 13490512007)) (node (lf 8929278100447367282850) (lf 7674647250169005228040) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114908697043081) (lf 3424633) (lf 114908697043081) (lf 114908697043081)) (node (lf 4362477613) (lf 9298023783451228373008) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898132676) (lf 8265060179407863906358) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 8707718963693170966540) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10330573028832560971784) (lf 89620801290270) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 3825655861) (lf 7822284261949826400280) (lf 3825655861) (lf 3825655861)) (node (lf 1744981) (lf 950350790235832332) (lf 1744981) (lf 1744981)) (node (lf 1135041812513980628) (lf 90170691289124) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 13355835527) (lf 3522841) (lf 7010564478907416199204) (lf 13355835527)) (node (lf 29140078370853) (lf 1135014320695902262) (lf 29140078370853) (lf 29140078370853)) (node (lf 105565935583414) (lf 837761893560385576) (lf 105565935583414) (lf 105565935583414)) (node (lf 6510321741) (lf 950360688390766642) (lf 6510321741) (lf 6510321741))) (node (node (lf 918813498284261508) (lf 3539279) (lf 1062950674377408560) (lf 918813498284261508)) (node (lf 3959791659) (lf 684626311687372816) (lf 3959791659) (lf 3959791659)) (node (lf 99135754527527676485877768) (lf 900819985864507444) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443613413) (lf 6272559594774731063308) (lf 16443613413) (lf 16443613413))) (node (node (lf 12013723795) (lf 3408255) (lf 12013723795) (lf 12013723795)) (node (lf 102816619585683) (lf 7084261376612771282968) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405532684431) (lf 7822338323837052616762) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906676941) (lf 936826793187737614) (lf 15906676941) (lf 15906676941))) (node (node (lf 7969822190145161576596) (lf 878296496611885096) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3825541145) (lf 756691602306826270) (lf 3825541145) (lf 3825541145)) (node (lf 729159) (lf 950349691261059092) (lf 729159) (lf 729159)) (node (lf 1024123) (lf 1071947981517602854) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1204357) (lf 16980549853) (lf 855781796473192498) (lf 1204357)) (node (lf 1279072873453092876) (lf 1008900885470511148) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 12550824107) (lf 927828389891833886) (lf 12550824107) (lf 12550824107)) (node (lf 9076798002143725928598) (lf 134155385176180) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 110510650499205) (lf 3227943) (lf 9002947946860493013028) (lf 110510650499205)) (node (lf 127005875298439) (lf 954868679756480547) (lf 127005875298439) (lf 127005875298439)) (node (lf 565315) (lf 8265006128515753967656) (lf 565315) (lf 565315)) (node (lf 1585320401323098192) (lf 7674485120582419595272) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 7600770206283894702214) (lf 3375457) (lf 8560172056890246201400) (lf 7600770206283894702214)) (node (lf 11068532859376786243596) (lf 774698304234946576) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 13758980235) (lf 927851479636181044) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 7010501415318493364236) (lf 16577781927) (lf 16577781927))) (node (node (lf 116558232961156) (lf 1008913528579162128) (lf 116558232961156) (lf 116558232961156)) (node (lf 11363716797751741415444) (lf 8264916047727113371672) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 114912858317001) (lf 9298086860234290741312) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040927441) (lf 9002749779680795328532) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 1044949473497514064) (lf 2483101701)) (node (lf 8191075032088930599054) (lf 113254932578339) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16912957612) (lf 7379562407478526738462) (lf 16912957612) (lf 16912957612)) (node (lf 15101272217) (lf 950352991003951142) (lf 15101272217) (lf 15101272217))) (node (node (lf 9597722763) (lf 3408183) (lf 8707691956389057855526) (lf 9597722763)) (node (lf 57727112241161) (lf 1135017065582231587) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747289221) (lf 7379517379178834346028) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 8560027915313891016712) (lf 1990885) (lf 1990885))) (node (node (lf 10035244958226898321416) (lf 3178861) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 7449485351) (lf 7822239221555506102288) (lf 7449485351) (lf 7449485351)) (node (lf 114912724082829) (lf 8264979114614571089974) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976939) (lf 936825693676109836) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671546503) (lf 900827138058944536) (lf 10671546503) (lf 10671546503)) (node (lf 105015642742935) (lf 7822239225953552613400) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101206729) (lf 9298167936022699835476) (lf 15101206729) (lf 15101206729)) (node (lf 7852679221) (lf 7010591491709087449108) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 13221666949) (lf 3408145) (lf 7674611236765148987428) (lf 13221666949)) (node (lf 1008911880453079192) (lf 864791188510081078) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4228341791) (lf 9298167906335885885470) (lf 4228341791) (lf 4228341791)) (node (lf 1827019) (lf 1071979318270083114) (lf 1827019) (lf 1827019))) (node (node (lf 42334217707533) (lf 3293509) (lf 8707718980185845383210) (lf 42334217707533)) (node (lf 128104447402121) (lf 1008922875703066708) (lf 128104447402121) (lf 128104447402121)) (node (lf 8486430125394151096454) (lf 7822320301741961707564) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258181) (lf 8560117987306438590472) (lf 7047258181) (lf 7047258181))) (node (node (lf 7674566190327676371080) (lf 3539321) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4362477585) (lf 8265060158517142978576) (lf 4362477585) (lf 4362477585)) (node (lf 8707854107422429315212) (lf 8265096208204882935862) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 765699907113009166) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 88520954929289) (lf 837759151492251678) (lf 88520954929289) (lf 88520954929289)) (node (lf 31339772715033) (lf 8265042148516679974936) (lf 31339772715033) (lf 31339772715033)) (node (lf 102762974726248130400632852) (lf 950363984375562252) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041812513980628) (lf 936838893184614436) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1122313) (lf 3473693) (lf 8707664933691781955620) (lf 1122313)) (node (lf 88255274414891845003001860) (lf 918841538850160698) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1581121) (lf 927833887449972776) (lf 1581121) (lf 1581121)) (node (lf 8389369941) (lf 1099000916571226162) (lf 8389369941) (lf 8389369941))) (node (node (lf 1171471) (lf 3391829) (lf 1099008059235991600) (lf 1171471)) (node (lf 1053944578930204834) (lf 7379382255796850196496) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128106595147913) (lf 1008906378532012084) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547813) (lf 8707529812508821061644) (lf 16443547813) (lf 16443547813))) (node (node (lf 1677893651) (lf 3539327) (lf 1677893651) (lf 1677893651)) (node (lf 1089973376620322978) (lf 9297870665461944008728) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8781650092566125265038) (lf 8265069188806141919290) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906480301) (lf 738678309751390228) (lf 15906480301) (lf 15906480301))) (node (node (lf 1269787) (lf 107213658423336) (lf 1269787) (lf 1269787)) (node (lf 106115288604825) (lf 7822176178857304195102) (lf 106115288604825) (lf 106115288604825)) (node (lf 581655) (lf 1062965520469164052) (lf 581655) (lf 581655)) (node (lf 1007675) (lf 828755800662409258) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 1204359) (lf 16980549869) (lf 882806692772347960) (lf 1204359)) (node (lf 1288046537603203086) (lf 1135001672419401772) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 16845856939) (lf 6863008537417445982238) (lf 16845856939) (lf 16845856939)) (node (lf 729173) (lf 116009482977316) (lf 729173) (lf 729173))) (node (node (lf 110511187435657) (lf 3178801) (lf 6789167522324991524902) (lf 110511187435657)) (node (lf 8486322021408760414342) (lf 1008911876090232867) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663171) (lf 9298077839840896450600) (lf 1663171) (lf 1663171)) (node (lf 193520556769360) (lf 87970057420808) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 927828394254614662) (lf 3490145) (lf 8707908139066776682552) (lf 927828394254614662)) (node (lf 130303739125901) (lf 9297933711458680799248) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 927853678659469364) (lf 1679437) (lf 1679437)) (node (lf 7047258185) (lf 6789149493632830849036) (lf 7047258185) (lf 7047258185))) (node (node (lf 2080579607) (lf 756694357796782104) (lf 2080579607) (lf 2080579607)) (node (lf 11437260579666835947558) (lf 864774695634239512) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 123709085573321) (lf 8265060189303468556360) (lf 123709085573321) (lf 123709085573321)) (node (lf 1941713) (lf 6789167512429386874900) (lf 1941713) (lf 1941713)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 1099009161700474990) (lf 4630618117)) (node (lf 8191210140077751713934) (lf 123151745187875) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592315) (lf 8265006123018195828766) (lf 4362592315) (lf 4362592315)) (node (lf 761883) (lf 1004403883113906214) (lf 761883) (lf 761883))) (node (node (lf 10403045515) (lf 3359035) (lf 801734195516145706) (lf 10403045515)) (node (lf 31338833158153) (lf 927853686511222860) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670170696942895236) (lf 7084387488397454164012) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990887) (lf 7674593206973476683784) (lf 1990887) (lf 1990887))) (node (node (lf 10035389090457605734408) (lf 3342701) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4228210727) (lf 7822257235954015617040) (lf 4228210727) (lf 4228210727)) (node (lf 130306155323589) (lf 7600923349557583544374) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846266603) (lf 7010564465713276665868) (lf 16846266603) (lf 16846266603))) (node (node (lf 31337759301653) (lf 1008889885857439768) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651925142) (lf 7379535382582227583000) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8265082710607389065360) (lf 950352988990685192) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7852564565) (lf 9002839851673342902292) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1006706695) (lf 3227925) (lf 828752495148138532) (lf 1006706695)) (node (lf 319523) (lf 918834390481076278) (lf 319523) (lf 319523)) (node (lf 516151) (lf 7084324435803647606824) (lf 516151) (lf 516151)) (node (lf 2056403) (lf 122607894986800) (lf 2056403) (lf 2056403))) (node (node (lf 81000834017446539126980612) (lf 3457353) (lf 9003074050948594499626) (lf 81000834017446539126980612)) (node (lf 128105521160329) (lf 1135023662652096579) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259986953) (lf 9298077842039919706156) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693605) (lf 8707800026287440527368) (lf 7315693605) (lf 7315693605))) (node (node (lf 936836693155217544) (lf 3391869) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 11215908654132547092496) (lf 8265096187314162008080) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 12322785372643846045710) (lf 7527136375461634375738) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 110016824868412175078228012) (lf 936836692953399310) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 101715094446217) (lf 918841536971112478) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953542169) (lf 9298077831044803428376) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510330671253) (lf 765690007548936206) (lf 121510330671253) (lf 121510330671253)) (node (lf 135805928259766) (lf 765703206855852070) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 40134926082057) (lf 3408159) (lf 7231952429390097743908) (lf 40134926082057)) (node (lf 125905692565637) (lf 954865381221621818) (lf 125905692565637) (lf 125905692565637)) (node (lf 175926223028280) (lf 6863008542915004121128) (lf 175926223028280) (lf 175926223028280)) (node (lf 1024093) (lf 1062972119954849848) (lf 1024093) (lf 1024093))) (node (node (lf 2080497675) (lf 3539285) (lf 8707691962986127622194) (lf 2080497675)) (node (lf 1417261) (lf 711647909451644944) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 918836583665713204) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274567) (lf 87970325856268) (lf 7047274567) (lf 7047274567))) (node (node (lf 5704458261) (lf 79168327147536) (lf 5704458261) (lf 5704458261)) (node (lf 31339638579237) (lf 7084306412609045069848) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750412365) (lf 9298167921729048674362) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 828750302298963988) (lf 1957999) (lf 1957999))) (node (node (lf 483355) (lf 878307491728326696) (lf 483355) (lf 483355)) (node (lf 864792845495894168) (lf 6715389548831227346974) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1777863) (lf 116009886548010) (lf 1777863) (lf 1777863)) (node (lf 16846315707) (lf 1071950180540858410) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1335435) (lf 210014909087806) (lf 1071957877122252856) (lf 1335435)) (node (lf 10551816850382935736334) (lf 107214866432052) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 9224227823600260169882) (lf 8264961087021922041886) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288921) (lf 950360687451242532) (lf 6510288921) (lf 6510288921))) (node (node (lf 7379382255801213173892) (lf 3162419) (lf 855775192826642470) (lf 7379382255801213173892)) (node (lf 31338833174565) (lf 1135012670153392192) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115941660810297348) (lf 819749693805723692) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 1062937482117349384) (lf 843877) (lf 843877))) (node (node (lf 44531361898509) (lf 3195235) (lf 9003083069142965534782) (lf 44531361898509)) (node (lf 15906218125) (lf 900799095143563280) (lf 15906218125) (lf 15906218125)) (node (lf 59928820162629) (lf 954876376337989684) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257833) (lf 6789167508031340363788) (lf 15638257833) (lf 15638257833))) (node (node (lf 2080563207) (lf 89620398637080) (lf 2080563207) (lf 2080563207)) (node (lf 101717107957927) (lf 954846689523826712) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085573265) (lf 7822347340931912024140) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577896691) (lf 828743699055116308) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 7674593222366639472676) (lf 9463472261)) (node (lf 106113677910161) (lf 138546787024931) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738356211743) (lf 9298059819944828796958) (lf 35738356211743) (lf 35738356211743)) (node (lf 614427) (lf 950357389318963242) (lf 614427) (lf 614427))) (node (node (lf 13624500363) (lf 3408193) (lf 1098971775351783466) (lf 13624500363)) (node (lf 57728186064937) (lf 1008918479804039244) (lf 57728186064937) (lf 57728186064937)) (node (lf 4899528711) (lf 9297996777246626889772) (lf 4899528711) (lf 4899528711)) (node (lf 1925315) (lf 8707628889501600137224) (lf 1925315) (lf 1925315))) (node (node (lf 88520417992841) (lf 3277173) (lf 88520417992841) (lf 88520417992841)) (node (lf 7449436175) (lf 7527136352371890192400) (lf 7449436175) (lf 7449436175)) (node (lf 130306960629957) (lf 7822320307239519846454) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943819) (lf 8560117989505461846028) (lf 16040943819) (lf 16040943819))) (node (node (lf 10330573011789929414664) (lf 1134996726496591896) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1515577) (lf 9297996766251510611992) (lf 1515577) (lf 1515577)) (node (lf 1745107) (lf 1004417075240370184) (lf 1745107) (lf 1745107)) (node (lf 68727329169461) (lf 9002947938064399990804) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 11208302727) (lf 3408153) (lf 1044925280483147812) (lf 11208302727)) (node (lf 1368227) (lf 954870335600754742) (lf 1368227) (lf 1368227)) (node (lf 106115691405471) (lf 7822194198753371848744) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056347) (lf 127558314950704) (lf 2056347) (lf 2056347))) (node (node (lf 95117487743109) (lf 3490125) (lf 1062947375842476080) (lf 95117487743109)) (node (lf 8560118005452542083208) (lf 1135030259721961539) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874249) (lf 9298113870836938735660) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 720654015100207116) (lf 15906709733) (lf 15906709733))) (node (node (lf 3422740499) (lf 3506557) (lf 3422740499) (lf 3422740499)) (node (lf 92487031319406406334308386) (lf 6346391613663047041048) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912858300559) (lf 9298023806540972556346) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906726061) (lf 6567779558648170446862) (lf 15906726061) (lf 15906726061))) (node (node (lf 119309428072601) (lf 1008913529518686238) (lf 119309428072601) (lf 119309428072601)) (node (lf 3825639449) (lf 8265096191712208519192) (lf 3825639449) (lf 3825639449)) (node (lf 8117540287063797563540) (lf 122605076348942) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 206715971371064) (lf 855775199403425830) (lf 206715971371064) (lf 206715971371064)))) (node (node (node (lf 79791760605869320014209030) (lf 3522847) (lf 8781478931584518651940) (lf 79791760605869320014209030)) (node (lf 1026913085091496068) (lf 1135009371618508858) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12953575609) (lf 7084387486198430908456) (lf 12953575609) (lf 12953575609)) (node (lf 14832804045) (lf 1099000917376532542) (lf 14832804045) (lf 14832804045))) (node (node (lf 87420906365067) (lf 3473751) (lf 9002866889763781591090) (lf 87420906365067)) (node (lf 24741897609229) (lf 7822131135164449013776) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560226109437932765320) (lf 1135009369000722484) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 6912794663) (lf 1044923083876270092) (lf 6912794663) (lf 6912794663))) (node (node (lf 5704687637) (lf 878301992559493136) (lf 5704687637) (lf 5704687637)) (node (lf 64324987412517) (lf 9297915701458217795608) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750412305) (lf 8265042170506912530496) (lf 53331750412305) (lf 53331750412305)) (node (lf 909415) (lf 1098966279941685268) (lf 909415) (lf 909415))) (node (node (lf 12550660251) (lf 1008898681950724136) (lf 12550660251) (lf 12550660251)) (node (lf 11584834533905444192282) (lf 7822194193255813709854) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 2023635) (lf 122607493185586) (lf 2023635) (lf 2023635)) (node (lf 14020088513050675347548) (lf 104464342564912) (lf 14020088513050675347548) (lf 14020088513050675347548)))))))
set_option maxRecDepth 524288 in
private def p37973 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9d412e827704fe0134748800f07fa473c20c83fb07023b1c1b6831123ad09de1fe91df07fa0bdc13a86eb23c23b5c3778edb0e5a09dc36486ab23563b4c247825d006e14943a989331066233425091910b8e172414a8e91002e063a1fec2751d86097413d82790dd6012476b91e3229509d68e7841907f6097413a83fd1d9a4714763870b1db60e1c49b470b84ba46ba1fec275058a0ff48c8825d239e10641fd86ef0502003c7568ec7009a3a440248e8900a2003476182f30e763b5c1848a0c87fb3b6c38583fd1d8d1c2e162827507023a448c8912d009a473c20c83fb04ba0bcc05991a916250ff613a91cf08320fec38583fc926f3a44026816505021abc1b9470b84ea473c20c83fb07d210a21fec25d234509d618891cd04ea3b1c18891cf08320fec12e83fd1db60e1c748816523ae0db21fec31104ea3b1c8e7841907f609743d191d706dd09d618891c71d9a0dec76d83791d22473c18884191d7a0ff476882751d8609746de8dbf23220b2419383291d1e3b64032870d05320ebc1d8870b126d479640887ce926f20443e8483f907e24da446c9511119473e12c8ebd0622096c7638259239e3af28f0c31122951066761825d0832478417b827b04f21bac0248ed723c70c2474451e1883209748f086eb063609ea8f0c419235a3b6c8a583111d7a1cb476b86d323563b4c8ee91df86323a228eec0ad0a4a469417451ab84ba0144378827ea29746b476d8ed71d86097413e827b04f23b4c355800b00920134744854b1d2214941c0838723563b1c766839f05311cb676b825d0e5a1cc475e8311229609e28d6ced704ba1bbc13d827f00520124028804d1d123b4c74891dd0e6246b28eeced70daa14942478753126620cc466817f094146b61888ebc941b3b4c7448ed70a961494506488f9066223a589c25d05021bc476986eb1dae3b0c744854b0a4a46b458951d98d5220fc49251a985ee3b0c12e800d01660a0474486eb06123b5a20cc4191d8e3b0c12e91d905ee471476682c523523ada8e2c25d06f20dec74891c51db5476620c8ec704ba476475e9191058a0b247668ed506f20dec7488edb009a1bbc140831906363a2476b80ad0d961cc41748891105e24bc3a991db8a2e149439f8ed2a3b33b0c12e91c31da2476476682c51d6e0cbc1968ed91d1e1d0405c840905e9476612e837906f63a4476d8311238b013437782808e1717542ed860f09fe159e24a80670ace1c2c26751c39d86097419983311db23a3c3a080b906220bc220ccec304ba4714748804d02ca470c89682810d5e44a48eb82f1083202e476883311d1d470e8ec83111d7a470c76147398e6e1ce433051d79d7a475c76151d986223af48e28e9102ca3b0c12e836d23af464419283ab1da147563638027051e1b1c01387d503660eea8e2d1c51d7a474e18891cea3a30cac76851cf84ba473c35686af081e0dcc00e82f2a39f0974140800d001e103c1b986bd05e5472e4098774a38b0b948e291cb239b471c76651cb84ea0e1c76d87a3239320443e451c5a3923b341c391c51db5472617291c7858a46428e2cec304ba1bbc140800f1d5a470e20391c1864a3b428dfc00b001a0a5435a82f091471cec178435d82ba0d7241bc837114546f624980510de212d242dc49300a21bc425b483b830220ec42d51bb8cfe151a8dcc0b305e115462fd83ba8a971544324854aa36f143c2a651b5802e131c0c686310a05212e486884aa36721244a088cc9d5b1e8c1b9427d84ba0144378827c910b25044424a0d994a28341bc837d1d9a3ab413d8ec3058a46aa8d8c745017e0bca8d7c6ef0f460dcc0078280a35b02e450682810d5a0bc28d5ceb7141a46a68c8832d065e3a3c76c80b9234f1d0417851a58ea622444a8892ea3470db41b7800f0d5e0a02589ce891d1e054408e8b12a34319e4313869ca33f259443a41158cba1522089c113002a04528cec0bf0cc1466e3f1919988f6465e4a38949118146564a591939276235a8c8ceb71d860c8c75e518f8d0e18b42d8869ca0bb1a1c2df86270c1d3abe154829d1d5d3746344916489eb418428f905c89d713d4275860e9b9f373c6e8860e8833098c20c83730d7a0bba3a1c74305e146363fc87f70d8d462e8a48237231307f40134505898a131c14c44ff8a0a17dc27f473f8926176c37684b88e7b1cfc39e8660a30f1e7c41387c8a30b18c40f451838c6207aa8c0c91122ff2564477517d83fa03028bdc6710b9a45e6104917791e2252443651758cd608248b9c69122e321ac8b7c959122145b62848528a2d71ca428151698d12130c285858f0ad5459e343859722cb130c2b7516389861a1c2cb856aa2c3142c2a3515f9d663b041568ec4a2bb1d0417a515b90ea259442e515983f21fbc10d9157903a455643e891912d9454e3ea86c6a2a307dc201514f8e8a19820f6c1ed0bf6078a8a6c415017a0bca474c8cb12a623a28a5c00d05e145260d581fb046d451e21e834f21c545161ec84768ec31d843b886c6a27707c489d514383fe08c28a0c35b073144fe04d8500a27b18941e987dea27710fc898513983ca079c89bc09507e544d630986650d2544ce11881fb030d44c60d08218a25f199c2c285288d1f199c2c280b58c3e1a3a058c0b1016a1982896c6c10d5a44ae0268280a25305941b8512784aa09b2892c04701cd) (ReplayFast.packedGroup 6 0x4a5e3458461252a017411a52958d16118491c8ed903f6009a949c7e724eb49d489852918c36161c348528f88be450a946c96512c6486a945c66b24154a263f79282a48322f44618965123221d448b924104314a1e2df8e90a50710ec9415285a416065c48d821910ff231c43f5283921e245c4b28919116e258c4618405103e0ca423c52818cf616ac34e527f88c6450a93ec457103922c64a488b0a4f719ac30f920b038249e648992779292218293ad155242d47168e28218a4e71f9c90352718fde481a937c5f110ba259447c526d888a4932932d26518b549ae31b8692a40f1104903921aa38347044b1524d8cd6493291dd23b10e949a69228218a4cf011c0c3801d01d549969308c5ea4c7041c2b552618b7e19fc2f0525f8b7e178292ec4a30bb9496e461887d04354966061820ca4af03bc106925581860532929c5bf0bb9494648c8916a49f05941b6524d8c3e48969128692a49707dc10552498416491e8e8885ea35b07c40cb91ad043149168ad81c0814f12f42ad40a5814a002c0535243869e11e2920c5e90d2548fe0bb91e18b76478291ec7e9100548ee4b2890ea4731a2c2309237836208c291ac6932467243c918c965245f258c40e522d8cee4842915c91910e2082a914c1fd01fe08ba8f5c6190b7647aa45ac8c71169489e89a922588ee488e48b8919118548868f688eea43f243c90ec96512c5486e220881ca43305fc8f8521788b2207290ac45b0431484e23181b12285484622391e6a41f0f5c906c44508ed47d68fa8870a417187c3495209903a481e4b18965240b22f423b52038882479a900c3bf08ed47fe2618502a3fb25644ab51fb887207e410c51f992b623c42e751f791ea47d648c895f100547ce06680751d0923c64a488f0a3e319c42dd86130b9e460489a51ef92ae47b64ac8966a3d7173c0e091e991de256442f51e78fce46e48f1c95712b2259c40e51e18b9e23c44a4886d0415477e401869322df45bc4ab51dd8c82200a8edc7ab100521f648c887ca3af45c410551d192b221aa8e7c7df239b245c48c894ca38f10fc89d91c588ee470e43a91c192ca22f28dcc7e7100546b610591a190ea46464b28868a25706948a14edb8d0e468276cc1fd046109b601e826c9d1f19fc25185de8e230f9431281c48e1f1c44387860e8753097c1f983a90c1e1c447474ed78d7a1b040b483729dab011c0754ed1929a246443248cf8dc613ac395431f863e233a766c73b01660c5c17944198832220a763c707232103b640b86e70ee903a6074800d01d93b0e6508c9f079231421d6c7030f4a0eb43eb4ebd8dda1f22232c22908c93a4633c85e09d1f01ac14a4dbd81720bc2497c6a30ea5233e02380eb225610c2450c661016214cc075489f902610c244bc90d119d224e44688808a6b14d42a286609123074c1fc483382ca20be02381868ebf14cc33047418e621d5a39fc7030d8d1cce2638026890b123c2e4849e87fb1cbc3a8435f8c52183a140c04f0bb6063a13bc75f0d8d09d6027873e815b0ff475e80ad07f63b0c1928ed104ee36f41648ed5058a3b343ec8edb1022120c21540ad87fa3af414080ad0e620c6c76b40ad85020c6c140831907fa3af476182771b7a0b2476a8ed70d9609d412c889f05363a2405682e9112220bc44b892f06ae03343a9427587fa46b48eb8ec71d7a3b0c1928ed107220c9c7478277050209cc6de82c91daa096444f82750e820fec18d83191dae3a2439886cb015a0ba44488893105e20cc49788a10ea60d7c1ae879d1d22476c76d428187fa3af414087310e663b5c3c48ed885030ff475e8ec3238209dc6de82c91daa0ff475e8259113e09d4761825d06520c9c76c8e8f090a1d041a78e9d07f62c3c3c4813b1dae3a2436591dd1da601443788280890b227c13a8485194146b66de83fd1d7a3b0c12e91aca35f080c1008026a35b0ca41938ed91d1e1c348c8c065053136f61fe91908e8311bc74e8471845211aa1fecec307fa3b343a084711da210246de83fd1d9a3b0c3a084711da21024188827704ba0b248d782ee8e830c4444f8ec304ba470c76891ad1d6e46e400a80b301723a240a88e8f023a2c4419a8ed90e821c34177845d053146e68d68eb704ee0b24188825d05e246be39d87410f3512162428e9ca35b0ff413b828305c21e34761832f1db10ff613b82c51d6e3b0c8e88277058a3adc20483fc913f3b0c12e82f7113e1ab43758ed706120bf474491b91d79227e17b8ec304ba227c76b83091d12012414051a9928224ca44fc2f7113e3a248d1c04922970974140512b9032203405844b98926150c25c4ead891e1b642e484a0913f0bdc761825d05f63af439d91a905e1215e12e912a8a7f215c4a088488a6314fc298866084ef097413b82f704f609dc76186eb1dae0c2449b8e8890cf254444f48419082219a6dfc72f0dea1d44354892f12a224726dec3fd1d6d2c4e033860e941b124c25c493f80d6183a498c939127d1cb620c893084ef09d48d58ed30e5a1bac76b89371d12152c2928277194924de12e8049063209e2396c25d0e5909de18882768e5b09dc188827a8e17019414a441992a622621fecec304ba0cbc1968ed91d1e02e48ae42779d7a3b0c8c8832704ee019474742779d7a3b0c12e919106520a543868ed884eb09d41fe82f704ee3b6c18d91ac84ef)) (q (ReplayFast.packedGroup 6 0x24644af529f8fd2455e3da880298bf455c10c40a798c2029c62f8c549d2306a431581e698bf18743358693122225644ab8e9118c61fa440187b518a1029e630861d0cd61a4c488895911de21ac0538b0517ca3a446318c5f253e2dc262fc0a7160a2f940f881e303520fac4f281e70c56317c2dd87b318a205fc2e7527f8b76484e3d985ce9d23209c0f14b058d16484a0f1cc5703c62c145b892ef18c649fc5f281f125f2317c313819707ca111c3f3881d1d2225244b452f98cee18943d9923ea4ff315c9778c63160a2dc41f281e30d0e029c0d8927f18aa1fa497bc43b24114bd610c91c3a38611ea582d2ef18ae318c33b8b0517ca31443da9210a5df20940f152578ac2044a582c1e30d0e029c0d48c5724fe31544128c6318a219dc1ec87b5247a255c4ac88bf160948068e0847883c7315c63092bb121e245c4b2891910ea230c0f18b7107ca2c145f28c5b83e2065c2218218960b029c34581b124fe480462a41e398c2078c5f281f1014e06a462b92bb12222564435866b160a082c62d81e70c564bd462f4c5ba5f24aea582d2bb12222564435866b13cb05b410541e3814e06a462b92bb122e2464461891112b2255c435890f12ca258c335868b24fe31540fb924b041a05b49778231046a3b640fd89e5160a033462d81e318c648f43d587b318be18ac93041e398ae1a2c05381a924fe315495d891112b221ac33581f7041a245c48c88c3249605b4487896512c64bbc11a8ed9046207ec4f28b05019a316c32e80c303c60efc900c43b08ed078e05381a924ae078c0f3805d0c62028402289e78ed6153a4f2c68b014e06a493f8c5513ca279c0818027011610dc90081eca5df10cc972c7ef1039495e331925725ca19e433e8be518be318c0f886170f664bd48f0525798ae198c0538c612576244448b891312b224644a4886b1186218492b8b0525ee2dc41f292ef0e2211f423b81270866083491b81f117c94bee066820ca4af318462b92bb1226252443089171232230c488895910d6243c4b288750cc6029c97b8b7107ca4bbc388806f08ee10cc91b8be503e2495c10b52378c9a191491b52ef8326065c9778be4a5ef318462b92bb122225644358663014e06a49778be503e24bdc631820b02da4bec0f3862b18be1ecc90852fb98ae318495d80a703524bbc5f292f9922e246446183bf088611da97bd2bb014e06a49778be503e2198c3408c5f25e64bd60bf8c50a5e7475c95d52f1812e460a977c645014e49fc62a928983ee4a22976d17f12894bae0458083004d4ba63dd87dea5cf0fac0f581e700824a5a972c0a703621a2c32686630cf219f41188c5f18c610cc971c7b323cd4b8630e91df8cd2477a457c8af25bf256445c52dd92ca22b296dd21d128523e64b288f90be14b66911847aa42f190490b52d78c56178296ac7ab0fbd4b4e4a38667259b25244898692918b231c4624c5992d6239649d88e498a71dac2d6854c87ef01d474c40a798a6029c1fb8c5917ca07c496651c782ee1ecc8f54c59847e090c11d8b0518c22dc430e866b0d26066c1e98911122e244c93d8959123225240b6817710d6236c4a6886118be1f7c0e285bf0f5601d462c86291d1e178c62d8499019a44bc21ac63f04190fde0538c53086a0fdc34c8c60886b314c62b83cd086a471c5f2443598a6315c1e680a7086a318411e8b71033620946318e91129223049674e918c4a251c43087df03821eac3d98e910b7e317a967c43d08ed029e62980a7259e2f92964c1f125914b460bb81c0a59f07c495e8c57259b4b2c630882918c64a4e22c9292a59707c430e92c98cd64b1e34992c5921e4b0e4b288752583115489852bf8f6a1f7a8a0c3c722814af61e691c6a5771874958c66b0d25029e62980a70c224ac4630862d0c5e189c62c8b7118be066c1e985bb0ce205dc0e0885f12b223bc2e68c5316e2066c1e981c110ca24644a6885d12ca23e42f884d30fc54ac662986110bf619ac21a928f18aa49c63f7844d2469499690f8692886b314c1fbd2b918ad08b621a8476814f314c11683f718c220a40538c63160a1f9c932896512c649f2932c82918c619dc434895524e231540fb820d0416200c066816d0f561ecc932527190ba250c345928f08be44ac0c9860116e218941e9913d03821eac74843f78c3a19ac349890f12ca258c22b881d0fce1fbc631842318a908b66298c57079a11049388c552572318411692b1160a0d3c23d88bd12ca258c90d87e7104a318a116cc5318ae0f344f281a5035e0fdc80a822d05223d4c7ee832d1ff94ae61e684410c3a48963359224a56f1aa449288bb114e0cbc95ac3970736057c1b140a79052318c33b87e7014e3154226881d12c625944aa88030f66317c62ec5b51db5029e345882918c61f9c0ff928f08be06941198b7101de041c62e84570f0220744b1896b12ca24ec4a188e5227a029c3d9867918bd4ace1ad9150a5631a2c0ff822f01de041c62e87811042258c4b589651276255447280a70cc619e433e8c5f18c64abe3d991b8814f1a748c78573014e3162956c387037d4aae2e18660a55302c401352a78b4215ba952c7e7242d3a460b681771d22317a951c17504154a862f781bea53f07c4105817518a14a7624d9026a5371b9413d522f83e21f9c2299191841646449175299a322258a947c68b251d) (q (ReplayFast.packedGroup 6 0x47343f1536d8fde113440e51eda5664c4445cd1ed11714dae3359366a46b48d42f48c5ea5671fbc22692b2a6af4d5c5885369819a3bf2987c7ef0fc64c3c4a153678c3a1fbc2299234a4c71a2c261859b24c54d961e887e2a6c70d341428fd8a6c3077c65b8825263233229afc5730d16281c50485810af6330c662876b020e142c117856b0a9a07ec0fe84cb26bb038401345cd8b761732966d2cd128d4d6e0668cc2a6331fbc98c534f8696029a8f5c1750ce21eec8f5534d918225244a387e2a60f474445f4dd18eee3742980c8e11099478631785bf0bc205b492e896319862c445f2c675260d077e41281de92c7091c8c748ef82fe478243ac17f04150b0e1c0820a83bf029c0ef82c311de111c1f181f117ca4c6c4b288c110ea258c9808949043620842f4894701de03f407887770fc6336458a87190b42374466848398012243441c53498cd607c494251a784c2469a9a0c19703814b5e2df868125ad318e04b85b302a923be0ef82c3014e17761f1844318c50b0e0ef821319921774127825103be18743358693122e24644a6891112b223bc4358a0703e2029c40a934d0e261c6466080970b6618c428184ff0bfa131c262827d26820ae416182ad052a3a929a0c61d0fbe32843d586310c3a19ac9a08cc713ca17828b2d16519891776664934f014e077c30e866b0d26244c4a4886126922e1c2ee8b10a6b32c443cb876b26af330c07480cd0b0a3bf22eec5dd19414d56488935392b221ac106534f9992187433581df014e1a4c48889171226256448c894910d625344309349170e4d3c04b863103be07c49a685b30e26140c305935193ca07929a7c0a7199218743358693122e24644a68cc10e324d3605387e326970f746505349832e0f9c99b5347835232b29a2c1ed03ca06a41f95343818608229a0c5bb02fe1eec2e7533f8c3a1a4a99ec631012e055c0aa80af01d6012c02384fd2677182c0f241df904a077a47ac91911e92156463885491c3259447048a3807e03920e3c261114506f60e385e9037938d622b8c5483bf077c6008bf5014e38d45fc5333a5ba22f2997c6410c6a082a1edc5a50a950f0e2f4839a83bf0f0c05383db03be4cc465441df88c60f0c05383d503be0fe41a5844521c5077e1e18463014e38d4582823903bd4ad62dd861702fe1eec33885cea4bb16fc92e5223819a15e409951478b7e3a3a0efc0a7162a0d540ef4e59809603920efc0a707aa11f445f895910d622f44b28963088a20748718e590c8218d444881df1022205410585e102fe3372761c91b118a11f21edc3c3014e0f6c8a38ec3193e32a45c0861d0cd6066c9058917122624644a488c3129a218495a847ca28f0f5471a8cb3171e18940ba819b038221844a488c10696427e21e84729c6b0f5499748ada576488c8a243db8786029c1ed8ec3265e32a21edc3f307861a2c05383d507b632cc456912b0472451c58a48ad83fe22b21edd32f014d0f0e6648ca103fe1a2c3fa80a70786118c98a8b0501de38d45c3825307b6041c662878102ea19ac8e7920b24f6331c48785ef0b7e1a044b2866111c2141c2ae4e35960a3284053823916221776335861d07ba473c3498cc71222245c2df86810c56256448c886b129a1f8c3ef87190f5633042ee85e1094605b466180cd04210f0e6648ca1014e32b41e18e35267607fc34581a5225608dc11c8cad140e4ccc84f4e359942029c65683c303fe101c71a933b970e42c60ba8f91833649ea71ac1a5014e32b41428ca10786281c34583f31c6a2c441a68e55213a473c1498cc70c561c3a71ac1a5014e32b414283c3140e1a2c11c822f020e040c66282910f0238d485390b110222054859873d07020dfc3c38f91207a1aac42b53398952177299bc1c1266b05d465052d18c324b428afd0a30586457a84fc4571622029c142834d213d4cce0328290a6630f8c997d2bb122e2464461931b869611f296cc3e316e14ad63f182c10389318e95d834b25b1249635492b5124a22ec4534c55850a0e6a456c433014e2f944b2896310421ddc45683e318aa08a41a5878108f6230c48c8917257632cc66c8285073617a48cd871919a2315e2cc8dd098ab06940538be512ca258c410868b07c608bc1a5878108f6230c48c89172576283c6598cd9050a042c1488fd898a34b6495d4be587c622f45b8c34b08f5029e0538c57263609241218b7117ca065c0f88c5518ae029c98d824317ca07c41248b71032e18942118c6318a20f7c992532d832e471298dd31b08614cae1f293298fce111490443b38fbe0ecc4ab5327869e03c492dd25b08f14c9633b81752546491c0e04c5598aa1fbc991c45318bd4c861ef81750f6a4bf631292fca63f189433b85bb02ee1ecc2e7931da5da1f7a98dc82518af029c2458c56a63318743358693121e4c3e4b28963261d4c5e3f39312a42716ec0bb9212a62b1a2c0d881ff046d4c4e3da92e0a6231fbc987c45110394c360fb92a2a617182c30483b6a60f03341044c618a16198262bcc6118ae4aec48b89191186111498353098306009a983d14518a14c163f7843b2609473e30e91350f76473a982c81d12c6259448792baa60719a43f39234a60321d44b1821925ff190440e52fd83823b443ef43b582fe19c43dd91e0876725644a241e3876618341da40a783c620ac05352ef90e2) (ReplayFast.packedGroup 6 0x12d29e2cb87199202d49e1c91122fe4ad465053c199821ca427f53bf921618943f15397970e332c9cb882ca77b19dc91e51e98c4a05dc90991e9037d4eee05980eaa77307c433b91d6a76f07c49cfc1971da31f9c76852cf8f6644f2953c0510de2452a94bcb87252b189493b89130d2d49c62848554816b19ac05a523fa4a648be02784b4906320c406b51bf8a1615aa8dad1e90b9921262858cc4906320c4424518b898613ea8bdc16d24c1456602080450bbd44ce0d980610c1d3abe3d5816d0bc525960d6802692b318ac9cf48ef8ce223ba4a9c1b1252925460d89296929719dc91749498ce248fa4a3c00b23692506345918a927716ec8bd49398d1644ca496c6311295248e1e692ce92431874938491f8cee4a8a48ec45322b1246634492a684db1b74136490d8cee46e21fec6cb07f92246243889086bb0a9c757425b84b60d72463c261237d0d9612d836486c3096c1b0436384b60d8a174c25905d11276247849c893f123c24f44a1891e12822e8c5bb0ba109ae12a826a84e3095413845cf8b76173a2e5c5bb0b9509be12a826e84d3095413448ab918e22aa481c9191205234e48c88d290a724644294871923221c2418c941106124164a989049197254c465488392a6220a46ec93b11b9225649d889490a324ec42848fb929223ea485c949128d23fe4ac88fe91b7256446d48a992b222a2480c965120122de4b288b6917722ec49648d191762342260c90d098123ae48688ea908b2434422485992722162484c95112111aa649086a892132474354490792461aa2482c91f0d51190e4858642920724243214901920a190a47fc9070c8517c647f85f091fb240c2f848fb91fa17c2469c9010be120f647d85f08983234c2604009907a002241ac835001120c64188008a6471fbc0fc9322a76b1be4144c2570511472637091c8a4bb18a433f925ca76706941184e8f8d023a3a940c68725014dde31893769db31a2c76c524f84c6493a895c68b22553ab601d8eac9d8f097c7634dbd84c236f2385c25f0e15141612f85048e8709843a1515d84c2457213fc25d04fd12c624984b0896f124c25b47a98b861ea28a6c261229905ae2e2816a84f7097413d427984ba09e214bc25f052d0a6612f829885db0984176469d8d0e1a7214ac25f05290a4e12f82928523097c14845e58b7e17922efc5bf0bbd178e2df85e28a2b125c28a44b3892612ca25ac493096915ae344856a899f125426742f584c20bd2177c26105dd0bce13082f285e30984178456d8d1215b22b4c6890ad115be344856e8ae31a242b8437384c60dca1bac26306e90dc6131837086db098c1b6436f84c60dba894c263225108d63458234845f1a2c11751438d16450a118c68b046108ce34582328b4718b42d1531588c64c52766c2611d9946c613091b0a2931a2c8a453b18346079211bc68b046d4ebe3a48499018614941ed8cc2a75b131430753ab8c7e155a9d4c4c30b36140a99cc50b0a994b4e96d87de92af15cc2d2859912ae330a46bc6690fce235a747c5bf0f8a4ce22f0c5bf1d1e17843d58cc325a61f7a9d3c7030e554e9634484c30c1d4e8e22b9302a74348a45fc539f83ce07ac0c192eaa4531a2c914539d893213f29cdc46303620eda8fcc5c91cc946a63df91f88b471a1c33d85a30d3923368d488cca73319dc925539183e24a4a9b8c95f11bf246446f51f98b7619dc8fc520b91ea257a8fcc80302fe47e248bd20b122e24644a69370a71f18943d9921325da1f829c4c0ff0206009a909c6250cee484a9b8c62507ce4dea9a5cbf912c707c49604957a2da33124a5c5b3012e0794305850291af18749c7486b87a21f7a432c7e925c101de0ef8ccb014e258c5c383e70c4a4c7c66380770c4e18a46648cc126e24a2a03bc9632712077c6658b87014e0f9c98f8cc70cf216fc312867727222c440398077198221943ef87ab0bc249740b68cc3037a033442f895910d60842432c5bf0fce19dc4a2894d12b224644ab8865037a05b49a540778b7e18941f3871900ee1f8c2f7894b129a24ec48c88d710ca13940de849902da177a9c8c0a703be332c1f3931f198e4e449cbc7e704822fe40f881971da3116c62f40778c4a0f9c03b8719038a3b443f153919db616d42d485af0f322c4466180e91982033438c8efea713077c416496383be332c33b80a712c61844317862b0c6233246638cc10f661c6496687da92c74e244b18cc8a697476c2f051e18cf616442a34963814e4d2c4b15165847a2c124b1c1df19961a1c3f386772722331c33c93970bd2188466085af12c61a74588823d17f207c48b2895910d6255c8ed91e0a2cb21dc4b38217103603bc079877722c94e5e0ef8ccb272632829cac687047a44aa9c9c7e70cee1ed49c753918fce19dc30b87b3271f1f7c4a2938d92b2255c401538b928a1f6a9c4c1df270f1a344165385832e08629c1c67102ee492a94dc25d25354e0621b8478a6ff05b492f537da38211d29bdc7190fc51fce45e84788fe31fcc3f886c6a6f316542a348d5929223529bad27903791d6e3b2875a90c321844a488c108ed4d86983847290e7231c43952838c3e4a0a0efd36103be4dd23adc75b0d8d4dde0d28239012e07929bac0a707c620949988cbd25ef1fbc97b53738fc648c44a153718e324dba941c1f70cd61fbc9418692a6df)))) (q (q (ReplayFast.packedGroup 6 0x65c0f8942ca88b066c1e992d0a88702d4487919f0c3e065c0f88217023645d29eacb8702ee332430f8ccb276a4f52a20c1b7162201dc2b985870b0a15fc6608cc3198a1ca4251918aa5431f64950543f81e62472a1ec04b096950ee266905ca76b15cc0db8b110cd2161c2c2857f1982330c66284c30a164ed42b454398aaa316440d5437832e32dca1acb0517f150ce2198230a863235427152a189d2139c2e492a0a7e3188c3d585e5093213a49f884e2a85f01bc28054218932494c3d59420a85b03c410b48dd91ba21baa15c7f5196d50a602e809ea84f027ca12c017030d508e3f88660a8435074650541f8c3e05e494b541d87be1f7a9f9d3f328072094a01541b8a8e39660578e58a83319d48e888db0412505e31f8528a82b151c2a5850f2827011c07254118a1a1b1aa06c8e1243a5032a07d2b50f764c723b0c7610a1a151aa06c555281718f440d5409a33e487490bd2172581500ea018ccaa80f1b1c28887830ad150164b391fd277950063129400a8072e1c3128ca128030f7c9c953ff8e261e6a9fec7e7103520f62dd850309fe12ec24c883d22fe172a9fdc1ff046d4fe6020809ea7ef00740c353f58172469a9ced39d0b954fce0db8252a7e317bc3ec81c4a7df06c411b931508664b9465b53ed8f02208239ec7ab26fd159639e85650a294fae1e987e2a7d3130c2b553e78a1e15229d4c19b07a607129d0c4bd0aad24164828928a6bf0114259515b8a1a19820dbd15b104a4ea466181b700ee15cc9af8b8722b63b6c6638ccb27ca33042ba8cc5242623b48cf93e902aa054c037808d23d203ac0c9819727414f9604c872902ae055427f804b277302bc0754965836625929d4d15b036e15cc5c3935f1db64a046638611104a332c33787b324261f9c476917f11e248744a2895b10361f6c3ff87770e261d243cd539f90fa08729afd15b04822fe49af882519954d7e0f8939f170d456e0db857300ee33248ad8cc30b0215dc6608cc501321ca49d484ff0c52331c9af81570096283437882e3077e473c650535f836e33248ad8cc30b0233042b9807701321ca427f8577198a093c93181070a26054402580eaa2b733240db8573170e4f94660857b198a142c9f393b900de456c665876b0d06153409c856b0c164d7c5fc933588b64d228adc50b266a456a9f4c0ef020e2fe40cb81f1042d4ee6335861f02aa03bc0838bf9032e4ee29f3c1b719924f94660857b198a142c5c3861f0ae6093c33581070ad615b430587770d26243c90e88210866114411b81ff196d4f9603b8cc9036e15cc5c380990e5213fc24c84a3198e199430f9135122245fc9f1c1770b994f7e8c085caa7bb203433053d38cd64ee634981f1121e467c10b515b8cd2187c9dc80ef020e2fe40cb81f1037e456c10b53c1a342085a9dcc56d276b1ddc3f38693121e487440d5397a2fe2444349533798b21552479c8dd11e54a5e33287bb27a5463e2e6917f097f244434841b7836e16d499b8b871992187c05a890f1226487493b93d7097e06fc037918e897f066c0cb8cad097e2fe28c7d3d7170e332405a891324ee24448e8890f233e187c99b81c107a632b4335918f17f22c149cb518f83e245d410b80c3204f03bc0a64fe3970e187c489927703820f4c656891123a24e6465b8b0527722fe27bcc1ab004d23f63f3881c913708bc0ff84668fa34cbc40140c18182009a20cc95b100506de99b81b71db6331c94b87d1077e046403b8b871ef20f4c1ef8cad11363a740468099031233040d6816508320ee42fc928127b9106614d82cf058e400c8178fcf0e2e1064135489b80ee4cdc0db8edb198e4a5c7bc806f113619f433d8ccb19861ecc8188275204e126c9e0489b970e1f440dc9337036e3b6c663929707a632b433886190b76463c66088fd17f22c1465b931112ce25a48bf888f91f613542e641b7836e2e1c664861f0fa24cdc1e98cad016a243c489919f243a49dc25f8bf9032e4f7c03781be897f2c149888cb6836f2e1c664861f0fa24cdc03b81bb036e3a7404c8cc107a60f7c05a8173121e12fc44d811905360d5c80144bf9c0e0a6c442888f04d23f3c16a82c7205e3f8c9da84bf11f14f8637684b4a7bf07c48ba8217018603bc0a752958a1615a23e8d337252a3b6c4128cc719961ecc81887cb8fa21abc3e553dd998612cc94e53db8f6619bc9ecd31d0b9d4a5e0bb8b86a52b33249ec9297170e4a540de53d9a52e4cdc03b81190536406474e82d705a202648178fcf2006330438b80392757449c20cc41906ad4a5e99b8cc927ae4a5c5fc806f170e187c05a890f1226238493b81c102ae05542f780c301de041c8ba93ab19894a5e5c3861f032e4a5c0e053d7a66a2e1a9eac6650f664f4e34891810b9d4f460d5816aa79f1c3414c53cda3a2492a9e5c433046d46d633a817725a2126c8da53c99072241a9cbd24b196d4cde9cb8825266d23f65c3819703e201bc31285bb0ce205dc9e48cc108b64e1443b887f22fe173426a88fca79316ec5c381970c4a18b422d938510ee21e48bf88fb0b9a12ec9ce5337970e4cdc9e2c3df19414cde9cb93c5198e1a042df8b87199202d448891d1121e2384335824f266e17bc0cd8cad279232dc9868ca0a7931a2c0ff87f5262a198407781070a0e155c6625337970e332405a891324ee189499b53c78dc6) (q (ReplayFast.packedGroup 6 0x3324335861d2599255e6648cc700ee18740e4866b12ae1a4c489890b26ae1eac2ed8b86a6af33243358071198e10c403b861d0392255c349891102da1a04315925d24a6330c9ab84990ae616cc9ac8b1092af3324335807700e2026c3948cc70862187434081c90c56177c92f9147125a07b424c87ab19864d5c58893c3019a251446d8956998b514c3d0d1710d251d9692886928bc31e843e4443581e63d5a0e4ccc7199201c45038a09086a1a040ef85e1030a07440e993b5198207243e187c50bb6452c66285870b022c44661876b0ec933162f08cc90cd64ed4660861b0d2624448e8816d198a51746614cc580e2331c21a85e1030a07243e2914b0bb61f0c664866b276a330430d8693121e23840e981d102da077c34085bf140e28243b59161198a12f43b28b1104a250d4345854f018603948ba80b103ee50aa3b2c5ad05c6151c38f94108393332433593b51982186c349891123a201c466385e1030a05b421a86810c56494c3b281c90ae6161c2bd85811622331466182390a162fe42a681f1268507260388cc70c5610d43409253276a17840e981d1030a077c0e484b5237a212637182e2839310d40388cc70bc206149da862b0d02494c24c81df199219ac660861b0d26244c46a890f243a467c0e981c903a2060c256914b284209449f788490e26138425e8cc50f1a1e6494a48498d1601c466384350bc20614315868124a612b48a593b5199219ac660861b0d2624448e8890f243a074c0e481d102da077c2df8a0714120b7c38787f108524cbc0ff881b0cc21e0442453ef8d163324660861b00e2331c31585bf140e282425d84e10e260b7c387806b099e009c14c81fd02124fbaa10c071047216b41718bf90e2607c427084bb28411d963b5876509694ed603885e103a607446638185086a077c3158e8f0e52452c17145e1999219ac21a8071198e3284340862b0bbe497c37687ab0c3a1a4c489890b11aa4f0c2f0945f276a07a2a2fccc10932077c6638681199201c4037809501222c4425a85870ed6138c25d84bd198a164c285854d0ad64f5e05780e48bc310d40ef85e100e14ed60d49347995a4a861e387de8bc3328404d9347199210d4663861d0d0201c431585e09997242c3ef44359992332c33493b51982186c349890f1222467c8e892a1086a05b4650932f26254a869508070886b332c03b93b51982332430d86690d26244c485945f1236215446a891123fa236c8e8890f243a01c4663862b03d201bc04a8091010e2c4412885870d1610d49de8cb703fe4f5c0778131019a330c33f9461095a177a9ebca0714124f5aa30ccc90c3601c4663862b0b7e281c504867f0bbe126427184bb097a183c66285930a1615a43308709231910d6038862b0f5649842f18cc30932033421a8528a8bf4f0c3da8ca0a76b01dc664866900e2331c31587290136187434989111226474448593b519421ed498993c3265e05b40f4545d80e2514c1088bf9019a08e4588545b80de07aa5c3d3c300e218ac04d8b87230551660d481eaa8af130c2b45455810e069c0f2534780e20efc1e3934723091f4648891d123fa1f42a29c1f1041551462848900a89f012c259544d8c1a079aa25c65d0a99512637684b6a4e312f4938518f8cca184c2c0849b231d4e5e9cb85cea88f12dc374854ca887019414c54418fb24072a1bc71926c9331e6638cc8a86b141ca16c0f50aad45862c99160a7af4f5c4a053c3877e1f7a663ccc7278644d2a10c5ef097a085c66280ef237d48ee91d8690a82b02540f65403812a07aa9f9c3690f514f962fb860b03d14f5e21988fca6af4f949ab53d58e5216cc27f82e3009e4f163788a0ca76b18c430581a50a0616cc128491591ca24529d7c1a503d54d6e2f78556a69715dc93852a1835206949a58cac970f182c5c3502f889607e48984fe3845e2fe25c3c5010e261f6a038d40300e106de8e8820880e306dc5888cc9205e331c0388587288218a4660407199922e1c0db8b11016a244c93b93d700e2330403a93c5037901c69eb8b87036e2c4466480b51226242c488902f198e01c4340861f0c523bfc661942126b13bfe31486810ed616948a384a3282901c65c38cc90c3e06dc58893f319964ed405a89111226474493b8071198201d49d48cad1dfe4e64a1b8fe29dff2e1c6658cc90c3e06dc58893b5016a244c93b8071198201d49d48cad11aa24448e8890f233e40bc663866b02da3bfc65b886503ee4fc4106867f26b53bfe5c381b716224fcc582942c80e333246658b87036e2c4430f93b5016a246c42a891111b640bc33593f300ee0a6c26887292542330c9ab80e9019a16644ab8eff198a1b3c3c88f030dea1c6c49488cb093e03d40388130a6b30334a0c52a1970e332405a8913121624448fe902f198e4fcc314925d0f56451c9de816d196e3f8c89e8197286a32b2817ccc927e606dc58893d5205e15cc2c3857f26ae3304662876b0d0645a4285854d0a8e02bc25380e4a05f2e1c0bb85bb0cd6187c0db8b11016a2444489917f11aa49dc2e785cd288a32b48178cc100ea4a840de502f970e12640db80b5122649dc9f980770e52510c0de87d9205e4d642d2903301d24ebc77f544380ee1ca45c381b7162202d4488866b27e601bca2184ff17f216642d28b05198a330c65b850903ee1fbc47f542d97f2) (ReplayFast.packedGroup 6 0x4dbc3495465a8ca4c32aa4c2851fb94b0e33581f128a64b0c43450a9a152552486f82f920dd552617e830120a9437600e818ea153431485b8307208d426e8548325066e426a854d0dd064642a2aa3c0b1271203927c2d5472a9241cc1c38f84aa930e141c18facaa8f43ec7d2838920c95516aa28f0b05f23c9a1dac6170769551617f82fb20a9550e78e90b7060a411aaa0c6eb04f554fe023818eaa7b19d406a820ea8871c34a214211997a032c59c4207840e18dc10847038e061f5aa9dc7b5177d54e63949492aa6f199c34846398c7223eaa9ac10b0212009aa99c04b2a6302bc073552f8f56497293cc61f0b0e01d434b9279275154b6495871a920b241438d552b84be097416e5529809a1792a93c04d00a2177aa92d36f0d21548e35980110d8a061c3e4925eaa4322ec38d54a18946527239ec90b24ee1cf28a3c62924ba451c3d5816d2941547e22d9302aa3b18a4a4941b7836e21daa8dc62503811cf6312913d0e7a0702a8cc6270cf254443d191292a25545e3d195158dce1f22a87d2532a1e497aa89c7c90dda177aa88d25f24a60594a87c04f030d4fbe22c93ef12c545ae2d9916aa5b71f9c3ef92db1035533e3f885e0a4df1c3c14c4dbb8336189425e8075299e36ec937550da29206bc11b89410cba132c2b541af8c1606bc2b5950b8a26009aa84c56f0ada182c32e8236aa0f18a48a35505865a3f9a9c4c0470096177a99bc781097a142499b8822a31353b49c494ed046a08cc0d79188aa0702340428026863b012418e5501a93a3452a7fd2a705b953f630f93a2a9f71abc1b740c7818e241aa7cc09902a953de38d88bb11154b160f892c5226912fe24d866522da236c25f54f583fe08caa79c5a709fd53c689e91cda39a4a2aa3fc19728fd53be26581050ad55316183904a981f30342bb8c0ea93b0264a6248b5a6da22d4a4e54ed83f606ac11851f18f7e47c2a75c665272d4d1e9a3849ca7a316cc0ab514183f64f42225c44b034245040fc94e9916621f410f54e788be08caa72c1ab251d538e0cb927aa9c31c6c03d88451255537e01f80e6a9bb15dca6dc5090ab14bf63d592fca81f185ca0754cb999621e2817d141299640ba7bcc1af1ef144c60f89130979b185c3108bcca9b31e047ad4a07940e1f8a1c6d49f0719535e31685b10a0553563d9931ca9a707c49c254d18fd22012a67c62500ea4ea298ed31d0b9545060d09140a99b145433054cb90fa22caa4bc7b510c945062259140a48b19a4a4b51318342491489854c98cde1ecc8fbd1f70b9d531e3a78804a98b1ca42d984fea92f1ed4a4b48d78f6a235aa61c7b50f663492a60c04d296f1bbc8a547e18c3a52da269c5bb09a623b447b917f11f221044a281c309ae1f82934c19724d152fe0278a0c8ba3208496d87e289a716ec2e894bf0386217442088f9129e134aa5fc4d509ba23e44a187e0a97b18d434954bb904252e690f8690a96f185c3128bdea96b1c14381860ea9671eeca595233a4661a4218ec6eb063a452aa59c66527b152c60cd81c0a95f1eec33693d8a95b126c2e654aba41646e2a54c7bb16514b4e3f392d31039529e3ef91cd0d21529600682f091e7126c47954a3862e071a45ac8b512dd4f6e30b93daa943066c97e549f9156253aa4ec44d2281526e3dd87b517c152663d98cf0a92f0ecc94f48af86b6113495988af0731031e0638838a92b07dc33b820ca927130c2cc8502a92318748ba548f8cd618743d0548d8cd64aec8b89452a917026c1f681a9230552262458070a86b50d427d527b82ea49eaa43c459269151860ba9460a90b1dac8b051e38fce114c8f193bca303460495a548387ce01cc0de41918d061dac2a3418b8322003c0c554818b0a03348ba547f82ee49eaa3ec7b30fbd51ee3838298a8f31ecc40154778b5a0542a3ac00d013d51ce078891ca8e32404434546f82ea0f7c93d546d80920392a35c0b9004d51a689a891122fe484aa33d39928cb45c4945546387be473aa30c3c50381517e05982f0a8bb5024487545b8b2615b2a1ac045141950ae24b8660a84303f410b44d389a61f82967d2cf239a44d29f7d155104149f63f3927c817f1d1405f82f0a787113c10d53b5916622c443e921792d2485a393c7210e4e1b1a9acc7350d8d4d5e0798216a68f234444544b58dd212d2963c1fd021208ba7f1c5a91db53326267860e80e301c44128430998f185c661c7e72351330607993a091e719b48b688f30b9532de2e58cada5da1f6a5fcc67b170f16a434e4b119216235447d87e309ce064c1df945a9413239c43f821a940f234c4a6495790d2467c47081cda6b6085a0e4c0f1043501de35b87c880e301c4663862b1992281c50481c908621a0403b861d12ae33043358b8702da060c0c281cd17f207ac0378095010e2c4401385870d26246c42a8cad196e45d409881ef03e203bc7f14cb781860334661876b0a1e153a656ccc90cd601c4663843100ee18740e4862b039a2fe40f5809516221a4c48988d51222255c6608587170e05b424c9359198612b4a2f4bf9999219ac038861d035206946568bf9194307c496341cd80e201dc1f68cad170e07340b68cc90c3a07243358693121e244490e91d126da32dc9979453103a2fe42199142970f33240388cc7086218746508681039218ac92f87ab170e4f0c7489346970f))) (q (ReplayFast.packedGroup 6 0x5846310866d09361eec65b560fac1e1ed43d98d06ac1f342c3dd8d92ac1b432c3ec90d6ac170bcc356914aac1312542e0860eac0f036406f8026a76318ac0c193b0aaa7554cb03830705f2435ab03d0ef060242fab02cf330b923ba2b01c6ad0d6a1caab00c1a302d551362fc944cabff069c03655fd8f260c7417155fb84c6097c1dc55d38bfe170c1b983b8aba306a4ae981eaa67717dc99d55bf812e5744adf4a0d8a0613f43718a0cabf318c40f281e701360fca974c61725d157deaf187ef06b64e764b392df080520de2d7869c8d5316ec33688fe810320dc354407f8c2e1eeca5787df02da25140f2917f0c164e72000c07f00020202afac6732be71ed48f355f1a43a578aa6dc82118b2536a4e6c1a9012a0fb40f549cb9396273401355ef834e02240f2531d8c4219b424d87bb263957b621d95eca7d3166c9f455ed8cda4b8aa6ac67309365352af5c62502f252baa7cc5b329f157a690e88f92bcf18ec40e55e58b3e1a742fb85fb0ad652b632e822ea8c319b4a564e7d84be39f297dc67525f5514e0cd9460a52f187494b532788864c9a15dc2b905754fae31293eaa75318949d444c18cd6514a248c491098110063768400979b18945e6426d84aa09b2aeec1a52bb956ae31395aa9d1f18a474755e38fde10ec40e51c78cee471a124c3eb03520922af0c17f2ba9577e3f38447246956f620192df12ce56f2a85c56f0ada132ca8555dd84764a3a1afc5bf06bd15562bd84bd0aa9159633080bb0ac9576e0ff868b0fea1a0c33055d983fe08baaebc239034a07ac91492eaabab19943098cc4aba717e41dc55cfab9e28d43d98a44aba31ae435895af0e55573e3dd87b515b157362d68548a3ef1efc8fb54c98c265322ae5c96723fa46e28f0c493092e4782ae4c6270cf2494aae3c493092e19ec2d58546ab8b124c36186b10c561f2492947fb8ff61982ae1c1cb0c1d57067c28fb706ee3e3aad7c5b32b650d7675295af06ba41041598eb8ab7f124c24a86310a0156f6229881cab7716b40c855b9ab6e432c18390b8ab6f0be418090e6a27f18c424984950e5244faadac7f50cc12ade2c98190954b2adc2bb858115492ade55b857b154506462498497032156ce2498495012e18c427e49e78926125c34189e6ab633ca47a082fd1e3d56be7528ec520be0a84851510b816a45c498650fd9eea0dfc7b75087a216421c1bb90fcab5b2a2424d8a948a270f94a8d41018202144c2b54807a3a247f49978806a31716648c555ab8cf2177a200c5db096d0ffe200864107fd25260058186901318644a44801900218d440455a9a5164a1690f936c9cc707c491a4e3d90fe25bc9f64ddf8c6a19049424ddb9bb638f4731833f1bbd12e602586e90971569e005800d022d56963c08cdaa94702cca5155a38e8e1b1aad0c05f0139567e35a82f0ab3b11ec8e08820ab3700440754df99bf237ca6fec0b305d937e66fe82f91bf156666f98e0b060e37f2acbc707052556563ce8362ab271c1c1d28292ab2307e49c244bf8c4212faac7c889108a01e272bc525199938de38382969c67114c6954e119c22395c70c829f1c653846ac78e11056238daac7c2a5053a3882ac6c79d02ba0d826dcc70d052536d603282909b6736cc7198db9054238626d9cdb5053a0a9c6d94db59b6a0acc70855858082028273ec7072b09396e02f82949c9f017c1484ddb9bb6393a6f1c7070529378607e8c988683046c02b807886630cc46f08333068137866f08e5a8663378c73e83311cc5562e30d8d7cab13111c220843b182d561e343868b04a1561614a801b0d8d38e623583b69bc30cd41978de121a238e2ac1c0590511560626f871a9c9f393c1938de29c631bd438d4ddb8d121a2c194832f066a38c46ed8065015e045a1a0c3411c6643441a28ddeaaff02e48ae557d83e219ac104557b8c3a1a5a88fd21d103d43c66478c8b0aee3222876c05d021d4366386870a84d300d413450d18d121a2c739c0b900ca045a72fce251ce6395c15a8e209c4b389472f82b91c31389615882bf1c490cf686890ed217e0cf487850d1a1b2447c19490d0a1b30c9419990d8aaf30afc15c906285770ad415d8ec0a9ef00bc893406b80d601942b5492f8dea1b44a7b8035224d1a7e34f892eaaef234442355758c5e091c94055738f02207aab8c4bd0af6155a55ccabb1572009a124c62f0492079aab6c7a306e143d6ab68fb120f20df487a5531807e04e4a98556f87060de482a556daada3ea41c1906aaadb0ddc1bc8f8aaad71e142648568aad319fc28585930ece12b42a354238d06508aab3c4f70dc6011425b55658c3615ec34840b782c602dc013554b8c361a5a6dfc6cb1b7d50362d0879aa187186c25e857b0f021a5ca06890ea1372f0492e8bc2a12b06c4230823f0469179e4b5896d11ca49442aa85e70d213ace315808b030a07925bac3dd078e0f7c5ba4ea784c2097c131909b2186425419590b6897f160425f4ea59d4e0ad415482c11d493a9e75382bb05463aca753d54b1d4d028e02080a2aac7008400980eaaac3215448d555f819a04daaaec6ef04f5556e13388ab8f7622aaaacc04904f148ee91d8216aaaf02c4a095555a3a2081a455d2b502fe23dc455838eaaa7414c84882fd20c5554678990910612418aaa7d38902ad55360488087004d552e1579038a6df) (q (ReplayFast.packedGroup 6 0x349c31080c78cea07c41ec84472dae588c8a292090f5e1ee40ce819f117a22fc46087ed243a47444858821041608343f186f502f6031a0b8c0f902e2532c30b843f1a2a2e8c1f28197236905c6a6580f9087e34a421f8d15093628fc52181f10cda185c2dd83fb0b961eb43db844702fa52641e681a1242e4ed462f88f111f61fb42e68171010105f621f8d15093618bc0f88617035205f41df83e303d6079c63a809502da2ca4066893a82fb10fc0f885cb088e1edc3d68a3f148619b430b9623241211dc0ce819f0fda22f445f88c1243a47444858821041608343f186f502fa031a816c34b2c4d172e68a849b0c5e1f2c28b902d0b9612cc4768045009e467c477c44703ca064c10c40f981f223bc9249205173d492607c88ef0efa2f846938cc1832e05d40f886752492144a477c0f90316532c336846f087e34a45d1817703e20f940cb85131eee217442f83f9233e474410b8be5041203bc59480c30b6202640a7443f8c2e1eec47740f981f210fc66092bd19da522cb7996ff888e586e3f39208998303e43bec3d90f6a5b5a07cc43f1b5e349c33a81f107b22b5456b84472dae588c23b92090f5e1ee40ce819f117a22fc3f6921d19824bfc8e888211b56082c3be80f902f64f2221fc43f29971ecc916516388de20b221fc6170b7618c428b94cb2dc61eec0f8916329320f3421f81a122764bd443c890b116223ec3f1839b09761c4c14182a918ea026c16e93c50a01458ea458c7507c6111c8b192ff117a4c6a8b1c6310b5e1a7432480ef22c603f469154cb8c2e586cb7f8cf122760f34a6556ff8c2e23bab0dd48b2dfe31d41f184470696586ab7fc3d92dad23be0f888eeadfb0f341ec8cecadf70f341ec83e517255be61f992f0adef0f8c1ec8c74adeb11bc9c356f387c60f6463856f188b238cab77cd0107ba321ab76c49b0b955bae58e83c716595b0e28496c28b97185c33685caadd3253c4628476adcf069cb3a56e5813654e2b0dd61b0bd24662b71d6cd298634a29d6c7d527595b86078845b25fd5b7e37484b0adbb06a41f681e8adb703f42ab56d9835233bab6bc4472c465b5623b8ccb8bd2332ab69c1a901360fb48c256d187da5052b67c1a91a75531e33994c6ad9b530c3dd8dae89c31884336849b0b961f642704ccb9996230265bc617196d5b2e0fc84530fde5a2c40e896712d24b7c48587db06f6100a8b3c3d925ed330690e92ff22ce2082504c0f314123302b64c447069e03c423d92ff117946668cc87dead8f463433056c5888e23f2b14c34f2c5114b69b8852cad8715e42ab4cc18b06142466052878c4e4a1a10ec19704391cce24a8732ad83110c1a3847aad7f135c47d56bd87be0f4c67254358a12362a8e1c16d2b55165e2cb84c30c5a50d48e156bb8dd21b7c27d56b9918211eab43c3e50c4a111cb4356b784e60c828b3c0ef0eee459ab5ac59f29dd5ace0b687ab250d5ac624c96af8f565722b56c59f1db505e60bc91f6ad570f343ef56a98a121aa2042c085004d5a9e22d88fcad4b1f1492f56a3888e1f9c40e896d10fa534a10ec34f04395a863399156ad3f23842ae569d8c4a22f446092dd121649dc1cc913d07020702042c9650516021408284cb00d95a6e221844f1ab95a66356876905ea0c8203bc6ab00ed5a5e1ec83df17915a56190879702ad445e35886c30f91443e35c86c30fae58223fdc6c30d7e125c3fd4ec79d8e0b8a79fd1171e7e149488753d98c2e4f622b8c5710f2215aab49c0af00ba0432b48c3bb03c61f4c1b953d1812e4f42b47d21d10414f1602893c4909312cc25891bd008a2122b46c3df07a633c2b45c7ef08a64dcab44c04d04fd5a1e3ef89432c2b467c90e9614ad0b0134b2a5683815e0432b40c16506e559fe8de95c8acfb1e7c3e486ab0fad01a6148829300d21c3ab3dc627250e4f84ad55679852a01a41db567792ca183ab3ac4c706bd59ce042828b05b159c622984591a5d4f1e2fc85fb077113c627893c6acdf1bc442b527f8c2e49fab36c3e7170159ae375827eacd317e42fd83b6accf1ab435e87c8accb1af417a566383c60eec0d68372acc31e8cb1e565f8c2e18846cc436386c64a92b2ec5090aee1e042f38820acb718a4a9c56598c92515ab2bc5772a6d4f5604c93d4acab1bac8a5513188b244c2b29c10502a958c622d9630aca31bbc13f43638ffe259a040c39907360d8c37f8080a42f21e490b564f8d12130c1af4491892254b2577c5810b0a2bba9efc61d0cce1eec9ef564da2de48f2b25c96711f9592622892328aa317e42a8564788a64b92b22c6ab0531590e3a780cf0a55590630e86931226242ca0e54bf8dd252fab1fc05f01411ffe8fe917f0ce6185c3d985cb0ffe1aa29efc58109364f7c348563d8dde1f22b1dd21d11f957ae1ef95ea8fff146c3ff5639a43a4c42b1bc3c7239d58d63dd85ceac670b9c20256319bbe2072b17d15903c958b61ec83e5173158ae0cb9322a2af11dc8e288bf0c8247f48ab5629888a4df69be88fca38718b42cb91fe843b03c422191c30439589e223961b0bd2466a999c47b26660e62902c447240a585e8cf921d2c2d58961a9847cac47111cb10d1c52c3f1904904520587ca4812b0ec7d509924172b0dc44708f64bd4b0cc8bd0c8248c2b0bc4472c2b20743209384a5ff467c90e92ff0435584e31283e50fc5) (ReplayFast.packedGroup 6 0x52f2648c63510392dee5c3861d06c64aec48789131236487448588c508864bfc64883e301de16cca7c8b7b1ba22082648c0ef00fe16cca7c844308f632443b68cb790421f8c3bb93fe99235b049a74b7b81fa2dea447c5a72c4d20f697f8821066a11e21b1c363170e20dc5cc4363a40a2f3a03fc0f906c601fc69e81a126f6364c4478bcb196e36542da845903e220f46c087ff192202540aa80ef043e57f443b483d81f20d8c03f8d3d111e2f2c65b8d9526f6364caba8d890cda583c41e47ff8ffe50da65bc0f906c601fc69e937b258a364a03fc36301f24dec4478bcb2c2a18bc4e68c911b2655d46c4866d0b6a01fc6c0849b0e32583c65b407f8cda06a404b92f1077e01fc685561581f20d8c9bd8d931b2a44d448895fda2fe4ad4685537b98ba4deaa6ac16d018655f29bdc0f906c63654335861d0d26243c8cf81f12e660d8c07c888f179619ac30e86931226242c48891d10c5606a44e68d0b19220f749a8937b1b014d4633581f1012e4d429a1c16d03d90d8e1b193432e89510e0b69398a7d30efc3f15343aaea20b23ffc94307a21ffa952d4ef235d200622d821a86c703e440083631b0a185c3f391a91a0520f604b85b10c2e16ec31781a1107a585438997408fff4b7462a4363905a5d143178673100203e42da869d0c924d0c95287b30c2e1ffc9f4849b29aa32dc1df87130e3207c41b1809505c205540ab94432bfa1e6a1b1c36318f11ffe30b87b303e258544a287e70ffd585604b87df0fb60efc38992f10c16535a9f4cd3303e20d8a952cd3903e24a9422c81a112d225b4485887d043e03bc9f48d7d286e323404a8154a7d303bc9f49736a68720b4ba2862f0ce6200407c81a9139a5d249a196150c425d3424d87e7235232dc38c8c68ae9b3234683974b87ba4e4a9a1c09703ca05b433981f12372257c9e8887126855856b778d7d0c2e5852ba4c80101f2583aba2c801111e03e4ba28bc686c71f9c1b1574581f2223cba29747a56a2e5aba2c8ed2e874874b535741996e250c24c88f9097613f2b9fd3b1004d31560d0845518a95cf60b684c0ae733404634943719c958569c98d00a5034b245d3488fa76e03e49c38d952e724a043138d930b76168c6c08625032e07c4338817708b658549c2885d11da21e444781beae77011c0c45739a76e03e49c38d951b1216d476d8d932bd6342a923d24726815cde07e8d8aae6b19dc3a7970d25de2012b99d2c11a7946fe2ca91beae631eac2f15729ae522532b97c09502ad5b561ee96d4a29b1cec8a6572d8b0235f2b95c8fd244249fab94d2512d455c9eb39828b22965c9639282e0ae471d24ad88303061242e2b90c4af0a915c7e3d9886482f319bc0bc538da54a4e344b3571d80ba009aa3ec61728f95c6e2d984fca86f1884a1b57198b5a055ab8bc479260f4c1c1065715819a3beab89c67513c94a6659d8b592bc619c494c924a9fc73f8c1065711a402578aa5ed4bd1039511ea238548ae1f14e4a27493d921224f2b86c67501aa0832b85c439244914fe0c0853f01ad5c260fc95bcae0f16b42a545cb8b9611da41dc15d10755c161a78134826f161c09b5703895a1792452c50b0b2a153241dc83b11495c061a98478adeb257c4389494ad67032c106527180ca0432935d38901cd014e25591592712549c0294fe38186054a75ec2f1083d377e2ba927081f311bc07c882c970f187422381972c2e377c487926b18bd03e607c96b31d7a347433d8fe3170e2e8a7f1d6b31d7a03e468e8fe31a4e0f94968c1972c2e21749684ebd88de3af441656a38c3a332a75ed6b301f25a8c3178bf90c5e5b144b391d12dfe0efc1e68ce90352079c0b681f11d7949fe337927ead475acc07c96f51fc6532cb518b9eadeb5a8c5cd56b388de5acc41656d58e321f72a79c4a3012e53cab59d6b30cf62e1cb598fe30efa5b52b59c77d2d660f6407c96c916a12e1e3178b86ad6731743be96b32aea5b56902843f17c15ace3be8c5d07b203e4a078da4ad6325148bf92b4ad4305b403781e4ad3f17f4330562d87ca49a2b13c0e302ad577e0b6948c963f31ac58f962d0c562732a53c5b11db552668d58320a86346bc3305249895a572290bd4311225085610a855aa42302bc0ab51578f96196c32585e1095a1b9c2a34ebd8cee082a665c6690d252ace30e94a6955f242c3ee46378f6a0f6423b88c1121624ec8ab8637238924ee2f487de8b97332c8e245278bbe3af492f40f99276172c55780f90ce607c4aef9327164d03e62e580f91db615cc33981f1088e1f9cb628c5f12ce17b48e8852711fe14741064aaf88de03e4400cc5d1059149e46d91fd0a4e5ac44004a098886086a293c673100a18f4293495781e614244ab820c9277172c22187b507b25b54b504837888622b22e5d6f501f2172c6948edb0c4e19e40f88c5d106e167459484471a2a282469145cb81f224ec33a86790c4e20dc2e58621088e07c431383d9228a22fc46091d112161f7cb59820a8b970f645598aaf0b9546d60f8932692770f6456d8adf0b97031c2f496228a3317bcb4f417d88f20c9c202417b82da079207cc0f902e311bc21540f9adea05c407c817b03e205f46928d110c4219ccb5184470fce5b1490896ff173e317c4b389690fb218bc2f685ef23fa23fc5888519100905f63be817b82e203e46cd8ad715aa))))) (q (q (q (ReplayFast.packedGroup 6 0x12f407787771232363262ad2c91a692dde3bf93c88ec301bc9f481ec8e431874964936b1a55085e1e88c54842b01fc41280a9042e2e5c5e4861d0cd61a4c488917f256a2f1c489890b23a2243c90e88e100fe44ec5da87f5135626b43b0868303e216b43b592810e4245d4389871916ee37445e2879b0af612f43bb8e0711f2085441051758fc61f6c1c3820a8e4326ac4d685171782426c39087ab136e1f7a89dc07f104a085c054936b1791085e03f8825042d40b60bb85ce842f18940cb876103e202a499a8d0907be05d49a0885d10be467c8e885ad042e03bc0a980c3040d3f7e0cb8fde9fc703f46c64fdf87be47aa701c0110046061a3b0c07f104a02a43b08bc3179219d430e8693121e380c22d92ff01de53e45e085810152187433a8693121e4874861845b178a4bfc41085a1066a400a701c0a91792187433a8693122245fc03f8e032e8e2f1a701cb771792187433a86931226242c7018bc10e3226dc3f14e038d022f2430e86750d26244c485891123a207c431483f9136e2e5c3ef87ab0586544480647618c4a07c405493351a120f7c0ba845b24d11c9e04c888e8e431a0c2d3809924ba128c3e184ff0e421d843934dd18b7e16b4344850b22c2153433084af01b608040424b11a77e244a4ddd2df080926de4db8b7707ba2e5a4dbc3df07ce31a21afd21d2c6105ee31594550bbe12bc01340a986be02a403f89b7104a4af404a81f11376111c8e284770326230c92892bb1fbe18ac0bd8cb6936f02a41af809503e201fc0d489cd07da5b442fc862f02da523422389b7068e2c4465b83d9084a32a265bd2092c4e11da588c447042611ac1db901506b20f6467e87ef2b7927fe1f695d105b227ee0b289ef809a063a4ddc3bf07b25054aef8cee936f07c423c925b117e03bc8e89255040d0d7e03f882506be0f641f2883d174105f60f895e30fde24744b3896f25be23140be483d88864aec487891b243a231441e435f86be188403f95fd088627b44db89bb1742451406388bd11822f5490e890b0b5a1dac65b49ed83e24cb24f4c3cd07ca2ec2200c04f0801234e185900691670b8416c8725229521e604a972f029a15cc077954b25fe243a38bc6812bd2250c3f187df0e261eac929925f084a1c5c1cd82832cde0b7238bc8b31162234c4b495e68e23250c6e8894c8c771bc425b4365a3b2229c1b244e1835211a21d4c16d249502a643c807f104a02a481680a900fe209443c8711088e13841d48e0302da18ac93087ab2dad138643c80a900fe20944fd89ff06be188464a80c718e502a643c92bb121e467c89d95fd07b231940f892bb121e24448e8866b015216b422392ff01de3f8a054c71103520d7c43c81f12576243c8cf891122fe244c46a95fd07b20efc3358621088e48d410c863b0fda1fac2f7819f033a27ac4f489ed13de31b42c084e12de618ac748895903d62c440b680a900de1c5c38a9175279200dc27152cd8bbe4f8492f502d87b231ca5bec58109c12c7e9a684768ecb1d9446149e5a6e61f8c31a92cc920f1a0c0718773114923be02682788943241c44b84a08e2301fc412871110f22df422388ad16e521e61af871907c640b2388c35f03e20f940cb86212c2e111c62f894310ba4e1431d87e30e225afc43c436387b20f8c1f28b7286bf01fc4128363163e2794477835f29164bd495e8fdea5eb522ca6c809725ea01faa6cd2bd14c14c6e04b87292a56339a97ac681276231ac673c631012e53e49e8916b015e1cca1afc631012e339c9a2816d06be380c223931b117a22fc90e91d11b674cbc40e435f83e2025c318934502da339c03f8e8f0d0231ac13f835f088e0fcc1d492f11d323f2c0c982b325e90d7e03f8e8f0d0231ac13f8097276218c49a2816d19ce56fc3fa81a925e2110c1af83a9ad2e31ca1afc5b3088616fc10983a9074a0e9c6d993a506be59d42629343003e1b0456381170f0e03f4a6c5343804e46bc05886610176053a813c5b30c62025c3408c6b27624f4463180af0e6613f4251842526793f7e6a7843f19dd380e639843f193523be4f288ef06c50ea670183a91d3523be95d890f233e24448e881f1012e23bc0b6957d0186110c813821a91df07c431888ee98d718c40c2805287533f341d482a11fbd279603f836318d627946cc843f1a25279622381f10d0218ac68983d9228a5b5c90488bf0f5618d48e889e524bd31ae1b19343012a20dcb608443115a31441a58c6aad830f8c635534386c64d0cafed2bb121e111c97f921d10420cd462854bd86ce063a3afc6810b7e1fd440884110ebe494a58fc363163e52f4afe8ce725ed57f631880972bfa06a40f28ce719fa5a6c0b69697a28a4824b13c8bf2c2b474499755fda57a34baa5ec363163e025c30e94bd2e164d0e1df9343291952f69bd92bb03e2243c48d919f118a44ec22392ff043203bc0c994f925e231dc1df931aa6f7025c31881a92bbe0792673c3bf079a0f64b6c92f0963f0d8c08c937b079a0f641f18d1319ea31ac67396d1163e05b468893cd8cca44d49e68910a6f74bdc2238d63115a33d21b1c07f104a0d8a5bdc7ab250d0d8e03f836316f6481422181f117425a5c8a2843f117e23045ef91c523a2242c340862912761eac9bd925f2e262f529ffc7c327e54dee3d587bb24ba2f7a9a7c61d117a230c6e8d21d24a2) (ReplayFast.packedGroup 6 0x53e286850b0c9e124c2df84bb097a2a2c4dd4105815208542749575116a3424252862100fe084c0828d910f76053c95096d51a763744647414f842a13a4aba80a91b225ac4684410589d216b405482152aea22d46848a99153a1294310807f0d0618ac9d8814f1a7606841e3817b030a1ffcb97815501b6009c22c88af020a357438b8d8c8fff02a410a84e92aea22d469d84a50ffe323a0bdd3b10c5616b49a2972f01b605ea0a7c4e9042a55d405488b515322a74315807f0ed616b42528683035227340f28c8f02da3b4c0d48eb3276216fc0a7854d0a96193c287850d004e019c4dd4ed39a1218840618761195b55544a248b5894a188427482150b5a32b445a972e9d4b07c433593550d251c5e25e87169ba316b4b9780e101b6038c0aa81910d0606a44e683ed2da217cc2fa85f90c565c9cafd818f016e059408b83b70a1656d42354ce78186131a656c07f09d21dac2d684a50c421a0c054866b0d26243c48988e112161e840a7854d01de141c28595711a0a1d8464547a18cd6129431087a0937706a431584ad0c1e1f4c8a9492d8ad6363245ac66b0f431a4c48891d103e24962390c9bb12cd131e33587a12af9131665685ce894b1c84274821500fe16b40c88ce7116a025c3188dd1293a53e4394916b2e5e54ac25384a50a6624b42fe8603098a131c05b94229ba318c404b83f3268a4bc430581a309fa129c0c74ce78e4208542749575015206a445a948b25e20efc6738dd100e23a94647955b1b213a9610a86310c3a49526e8c0e327a1339e10a86310352025c0f2816d09d255d40548d092baa341a45ac0a9042a13a4aba8d7f0e4235f462a8d008e43085431584e90b5a1c8445a8097094613f430594a12df122d6054821509d21c84aba8d7f259634ca390c2150c5602a40d489cd0e420efc97896ee8e4302a410a84e900fe18acaba87210e2653cc6bf861d0cd61a4c488891323a2242c96a8ea48e4302a410a84e900fe1a0c2d6876b03523acc31595750e42025c92e84a327621eac27e85470fba143c4a2873323a24d4454c47218152085427495751afe187467344e9815201fc274913b09d21c8445a80a900fe20946848d9102fe4ad40f888ed11ee4874439953d00e21db422d961110421c4c3bb8781281a36324a3c601034e4aa245ac4e9015201fc89d84e90e421884769807f0152085443c862b0d02209469d81f10342116445a8d5d1ba2250c43492a10f56497c0b689469ba318846e84ed380fe02a42748ed3227720946c350278992183a769c21500fe1a0431581a91d661c8426892cd02da18844e680a909d221e44128c8f07ba1c640f8968b0ec235744a291d1128f1094a9e80708e4301fc412872090f3209468444e98152251c27488791da634d4b1b8d849da721e427489470d1a1c8405485810cce4f7c69c861d1c0f5174348487989d2251c346872109a2187410a80a91a06341c67285810cce16ec8c7849b03421a440b6890f122623e448584bd2e72341404a9415077e1f8c26b85a11da6513c0ab44e9928e1a343908215015213a443c8d8518ab460489a4879815208543468721128e13a430e85810cce4f7c3488911122647444858761191a5b440b6957d08b6030c43c47618e320f743f144e98c3a340c68385810cce463c24d869102da244cb68890b11aa31a438c876109d1251e30e80a9128e31544a3821500fe1a0434687210c3a02a42c086670d22243c4888913233e47444858e0700fe07c410a80950c56187475287ab0fbe0efc0f5819324293a9634091ce9c0f244c485891123a218ac268861d2e7247acb6a92a118f1251e10a862b0d1a1c8430e80a9139a251c6818c890e320f74673c66b26dd251e333861d042a1a34390807f035218ac2c08691122247444a383bf2e7a079a4a3c61d0d2224448e8868123d62aca390c21501521c846c38d7f1a12025c31889471b22185c0bf94af077e0f1cb6781ea928f02a439082151afe025c6848a99153a01fc2df8681276231ac4a38d3b034222d46ae87f50c62025c2d98ce707e607ac3039174928f02a43908d7f128e17a410a80a903e22a6403f8c63204e03bcb4d8e0722aa087a4a3c21501521c846bf809700fe3a3c3408c6b291609fc64793b11a122a6454e85b327a2318c99e90272c0e35740328ea52d951c8689d8213042a1c8491a8631012e16cc97a94f90e5254e4b9780af125a251c08b52f58c620fcc9a281eb0c164a06506804f09f948d639082150c62025c30e80a903524bc40f283bf02da48d468194b31b091c8630e80a9250231549408720a5cb4b246724721842a01fc3408c6b012e4ec498d82152b5e16cc333807f0d0231ac04b93b10b7e18c430e80a907e607ac303860b034e140c38987210d261fd44899343121627d49b28a4ca5034dec10a52558cd61a4c48891d126a148d63338215012e18c40d481e502da1874349891123a255f406193d0a38b199cb2e513b8c3a02a489d91c5259234ca89dc0a91af2340430e821500fe0254b77913b1af2199c30e86810c561a4c488891323a2242c3ef91eb8f56473eb9e925ea38b02a46bc91c51afa02a468087bb0cce187410a91cf077e07b40b69396a38b08540d480a91af2199c30e862b03ca05b46625175834e4d0a89dcd7d02fe52ba703d69b25ca35726e8d19f243a57a410f88210976)) (q (ReplayFast.packedGroup 6 0x13f4032871304ea42d4a928c2117e60a1475b55258c3a19a4a9250b5983e304c6278bf10f6a0a1485a459b8b36594a46ec8dd041d57fe335957d214347444888694a07f1a2c08180692bfd3ade75b903f05664282ba2c24527a15d068d5827f0dca140291dc1f10c3a19ac91d5739acde59e6ab08132a3b7476c9434fd1acf23f42b9bc88d10ce560c3528360aaef1b3c26e80012aee1272b7ccc7318ca19acb7c5733a2e24e62b93c1eb03ce017402080b6ae27010cb81c6e504fd5be64908c66ade7505404a885705b15bbe2e285bf031d4f7640c93dcadb31b0c0098373031e51341db562f8c560614b1756d7834a48a4117815503f64baa8b9c673019a45cca4a56cf80ae00ac08d807aad9702e417a56c7a56a05fc47b8873040d139e00681108373188c2f781b909cd014e3148052a5134a24abd56c18fce111cb5fd23108f15af6470921d2c695ac631283e50fbd2dee33b91d123fa4e645bd923cad3f21a44aa9399277a2dee0b68b7aaa2718ac33f951324c15a5e90e878110355a2e2b4856d099604328d3d1a7002a0a5283dd05720f60aa481e4fd19f8e3f2c15f8fd09f0f3e1c1c09080acf359e415a82b1203559e680282b91ff933263878cc8a35b05d48d65675834a08ec8c1566f8cce161434a54518cce5142980c5090af203d42ac9223a602488ab2fc163030d1f3e2df87ceacbb4e94b2787cf8b861f3a44dc23d034a226cafe41358b0e04d2b26c46f00fd58de21b9224ac6b502c2ac5523820e548c12086490c9a15acb18c60b045d589e36f872aac2f0fac9784c59904231642ae559d8f0211141a7959cac23243c90e891b118a4b741f2819b08820e6c410832f08f557f60d2823d04690bce007800d081e0c4417986bd06e557be01586cb0a4a579e26e849cabcb1cec6de52458c3a4912aefc17724d1575612289ccab7b065ca37556d847606a41f5918301262542aadc7b325c155560f186b70fa659e2aa3c1f90872086aa95c6690d29548e12095e4a31f08048c753f38fa64fcaa30c61d2cbd185630a9460a9b318c4af7473d87a61cf2269c62309a552ce2df9546a95f008ca91541d8c4a5072403c677100d451e1e99146a66f15d499b41af835606baa2ec50d0e8d516e334964d19955156b70890ea8574874b235271817249c2a06c5872a9533163bb8cc4a7d31e643c9854aa7c316942a65231a46222f29e1c7e7273f0f049035397921e1a529c2c6e510ad4dee20383baa6df52dcb81914aa6ab125c249854ea6a31f9c40252ada55a07127b3cee3024e3d9a9a2c45b26894d362e285c306e14d163f39573268a25b42f4925119954d16ab9896d01fa4e7a1e7c073079e07129a1c6890a16164cb4f9294a2c318748b05341ad7a2e5c1e38ba6a65b467c05447118c3a1c42976c3d907ca2e6a391c72325d94c6e2fd83bca5eb19a494f52ed8e3a1b1a972c5c128554afe1a38478a5571dbc2a652a9967a49562bf8d7aa46b161c2bd8b40a42f11ac1dd521589ba04c28f5c6b10d861f328e7c66923710f6e3b583daa32b1dac2d28546a31f0d9cb0051818b2a45d6285856ca2c31994b1a513b832e144a889d16f100943d623d834f16513b4e1ec92be9d4b142c2c9854c9ba30d4c1aa80a691af0f7c46b4ce78b2605ec24a929489f71ca427d4cc581de322e285945a82f716fc344850b0b2655ac0bd4c618d123182629c4af0bbd26ee344850b0b2655ac8b087670eba05aa496c0fd16a922bea83925d0f4305b497e44e98e3612744658928815307e405444a58a16163ca2b413580ea04d20e6c06f2db9072e2bf86670d22243c8cf88e1029d05eeab496c682d71b1c8c692aa829f142407981cc820b2d442bf8da0815303c49e1407f80fe02a410a84e92aea1a0c252810500de02540a78a9d15323424647871907ba05ac0bd81cb03ae1e844ac850f09c905eeaba8c8f07ba1c640bd87a19b221c5e3dd92b525da1f720bdd575191e1c64341862b24c2177c3d5849902f612f46c6850b09c905ae04a9575191e0f7438c8a99153a01bc07180db028e04e403892eb04ce22ac6c8862b030649842ef87ab093214cc0bd84bb097a24b20a7c4a5115e085408280950e2e1e840a7808b094a134403f84e9015216b43b584e50322152c32e850f1376559c8d584b70d5e1acc97581a302d60dbc212807118a61c6462a8c8c98a718847528fd1061640ca4ddc62125c91c5e2528717115f05b431087ff8cd6331238bc7a1029e085408284a509a201fc27481a9012a022c2d6876b09ca06442a5865d0a1e46ac25b86b325d605ac1b396990851053e10a8105012a1294310807f09d21a0c054814f07e622bc3ff81cb0e2d1ffe054821509d201fc34184a50c4204140a7809507e622bc315808b03ce49842ef81a32ca255b424985ad09ca142c28787fe915f22bc45ac16d19cd22be045809501c609e409c814701b618ac0f392610bbe182c0d1956d092614cc2b587ffa5d6288c545857b21e9053e10a8105012a1294310807f09d202a40d4814f02da075c673871789a216b43b584e50322152c285850f12b212b435d8a2313ea2a2c395871907ba15ec889414f80fe02a410a84e9094a041404a862b00de1a0c74892610bbe0efc3d5814f0f4213963418c52829f1264310850b029e05ec38c8c8b0cd615ec90b956482f718843ee919509c9) (q (ReplayFast.packedGroup 6 0x15ec319957111c22394487896b19221a42319c61d0c7a18cc919540b8f0212f42848c58a5a71ecc9694555aaca1e0448788e1243a502c2aa5775879a10f4bb9c34f18a10856127821496af2d5c99f565388a2594a476c8ed11c2377abb8c19703e2111c62f5371a6e22012bb7d70d0c82531a816c6712059144e1f2893b0a251066478864108315db6320820caed7005407342098ce205dc10457698666206abb3c57d27414fc632f822e83734fc40b681bd037e1f640dc57658fce5a5abb1c6810cc15d86977890caebf07fc0d2823904615d760d282392bb158ee0f88447041a58ec434575ba5de083a479c6210f6623cabacc0f110015d5e3f7931108a2259c96f96529d874aec1f18ec2acf359e434a495783e203342bc895690630d1c41841c988860722baac445238904de03a8136ad7349dcb5c55e788a21e043f788228d4b098c12f81e286c31b3caf34007800e00141c983610d4a0a22911c5092446155a2e8c4450f021742ba9c67f0946151a971c66f25c55afe3f396bea6eb4dd434957518f760f7c9ec574f8f6a5072ba6c16d250d5d261e69206ae8f0ddc88357458032007c08854a9a9ce52a2ba1c26304c2107aba0c3d9079a33c2b8dc5c306e55b5e33693d8a3ef05b48fb567583520eec0f581e72b0b017cac255cb81f22be2a54d4a91829568e3e5900aaa6702ec08854e78f6a1eec62654a98f6630425f2cbe51f8d4116181904497cb3fac17f8ef689db2f944c4406189da018426749478346251a5f2c7b3295107360668be5025e05b40e6534f8c5e091c4e6527fa69e11e293ec1072129482e3d993bd241649fa71bc78328ad21d6338887496b30b3471b4893805e560c44991269687103c1b94b258486539a57fc1a5047a5762578c90f243a49f24c4d53316861224592898915e20f7c0c581751eee54cc2458b4293132c94ad18b590f6a54cc5a189892bba2bfc33b94d9ab965a9aa33d6a32e86243a97ad28b16af58e44874b3782ea519a4c4c98915fe2c9459b8b572c8e259c8fe92f52ce92d5e5928b572a662d0c4148b5913171ed48f14989adae54cc5a1898b131206c4230971b16ae5d041f594d8ae832c94a998b4315e250044148b58ae3759d459b949716495b5e5928b3723da2cba9cec7ef089a4e72b3ad5a316b14e761ad939d26d9594e0fb9632aba31fa48a855a3aa66209c5a1557d8912120c8715537878211daa99cb25169a2d5ca92c44511594c0e30e93028ecb1d9423c54a78fce529aa91c8ff11ca17ac2ae4b4d904a2d645a68aff088e18dc5924b4daa4a548c597953315e218bc11e8bf9169a1104afa8b24aa67548c59795318fce52c28add15b0d8d548ea919525904a2d62a91c6772a46459459b843723ce1ed459254d9847a18bca6c95fcaa472bc41f2882526522d62a82c441196d53a61e692f6a9b35c9c11852658c3a4994af141c183360f4c0e054b18796481aa53c3e5241151461f292f6a7a31fbc99b53c18f0250e23f9c4472d1e1fca922c7670d8d45668ac92cca1b315dca9b9451121d3d4e1918329064e3f7480f90d91ea545b6383870a8caf17042e186550cae568a85ac6e3096d429628f84db0939410e1be83811fa9273e3b7854a89ef13dc4e7503fa07e4024a828f5aa07f40fc19a83431fb140fe7a8832f1e993aee6bf857d1b193ade00a800d014113e608f8ef683c3078427c80a49d4f1e741b04de18db60e2401c826e9a970e4cb9b4c27853e09ba612d5332a6213f2607c3cb29612abe12281b72679273e371872a811318c43998027011213f24e5c1070b425b5a4e3c1fb045d270e7bb924f2019053e470919f03e2053a2cfc59f2a4523760d38239020608ba447c0970c6219fc25195070b4e31ac27e81830e66036c9f3474188fe0fd22cdc3010e81112e00b801d02210f464138d2884eb058c10241b7836e091404b8489230607b40d1974501be063a0dbc245012e4ec40db826304be085c9e88c63018603bc13a8489230607b4b3a95d1032605b42258421084e2abc008801f0032272c4e189e1139e0f44922444b955e271a13ac24518c603bc04b81b7294e112c1f58a3914c209d44ee95dd14f60d6c23f8ea68897097c13196752ba227745308a3904eb112c2108a7a842f097412f83ef05b106dead78427048a025c44793b12e8a030cb0394d902da09d40db95ff294e085c263c6750cee369a10bc245012e223ca53974501864ec406f80d90e66581ca6c816d034e4bc41f5859b036e0fbc13a95ff03e2131c1078869233e4b7410b44c79aa6351c33b88dd098d085e0d08455043e085c6f044c7812e18c46a5916d09325c6a0dbc275012e09149d897452c0e18c4a6c80df01b21ccc0d392f107de0fac1df816d0186529c2b981550a0603bc0db861d098d2abe0f893c12af906de0db8d53193a115410b81a103e253a20dbcaaf18f6068422a81f10cee06dc10f4aaf8e26303c67781f10cee1ed41078aaf10d9303e10b88b112d25a9a13ac097048a4ec4ba296070b3618c4a6c80df01b21ccc0d392f107de5d041f583bf294e16fc447903f1d6e15cc0aa850309fa01943898275181e307c6098c4f17e20a143da90a520860acc75d4c0f981e42d433487b50fba25148fe929f184e15dc2108c24984f108461350b5989215dc6224eb7812e069c97883bf29b218c42d98c630a06) (ReplayFast.packedGroup 6 0x1a74326844500e2285c5c4892308f23744a45809b142632d25c4c8bf23a222f490e88fd103a335c32092fa942f26249718b1694271f9cba48a1309fa283402781e5035206945fb4a138c164cec0f5816d077e4f6c65b943317fd16c62d185b12679236646c852a920b069423382308f6f10ecb8847ad905601c4331862f104a334c07c8bfb17f233343d68433087644ac65c47adabea328a331c663171220ac03883e525ee32e44128cd301f254c45fd8b05195d1bee1f2931e8cc720ac2d1862d00e220942d78edb0d3a198c37d87ad07ca1edc60192d119bd1ede1f280f9263e2ffa3d6c0f916bd1bee37d8b9117162e34af687b324062e145828b828df718941f292f71976284c50b8cdf197e05dc5828cb50882066ca22885d24ee210496e921d2bd223044a7839b103a208437d847b2c260aa43f687ad2dae335a3d6c7b70f5a241265dc3e525ee4c7ca988cbb160a32c2b3dc0cd11e5577e0668ede9fdb549ca5b4cc987ca3fb249fc93f199156360128013030e59eaa96c1f10982468410c48b9a2e24bea411c7ef256622e4411514fa29e107aa42c0af2d15509e3419484a14f42cc81e837f214d500e7608eb5053a3aaa992c6b70faa0dcc1db53018082509a911c0af2249381e3358e0686c300c41b05009848a500a802c09504a1400685682b521393fce8e892fa831b01040c64fed83e21864aef4fd98c3e514a1e7c19b079d05ee33f817a955f16cc5574fc58042009410292e49deb1664a2b49398d6e1caa255c62924a6497c25589389143116c4504e9584862c12742d55d2a5209e2493c67512ad24260f88197264922860f8926890330d3c07a84bd244518ee1a785f18f024c022dec40706dd156629c84f08a83012c45042598dc650f2016c259005a0c0c17e979b05ee3f1c77b91a30de24002144c04b01d210a421880e50a821fd40584259805a0bf4bcd8fc704b200b417e82892009146e242818e851300b418187492f0a0bdcbd44259805a0c0c17e979b05ee096426e82891f8e146c49b827900863a1228dc2d11d2d12460c78187090b18ac9294289af3600b414482fd1f8d0a2601682fd0e925e5c2424259805a0c0c17e979b04b23f1c49b8ef684b300b4bcd825900620c0c17e8fc71d2e0b1c14483391fb10966016830305fa5e6c17b82590df2124212cc02d06060bf4bcd82f704b2124224fc8972a5912467e38ef71fb2012416294b7090b3ff43ec900a85130bdc7e38ef71ea2010cbd0425985361b5401683030e620bf412c833906760a2474b871b1252232c24e85170a3e402477b814720050a2636a848f00b20a2449389291256223448488cb108a560c2de90a506c2127c03e807b0336146c30c8133109a21444708559092217c2144c6d50e3500b62428fef2f323fc436a863b2f363f143a482f72f2e0a2416882d31d2a5e1c7f9802d2f0a2064bd342899ff21b542688279126e09ec005800f009a010c77a86ab0d5e1b947b88e950a4a3fcc2e4803b1192223443382891ff25e341578fd7052e0e441cf958d1fd95e36636925d18e120664948f7100922062242d79b1f8a1d2417b97872f0a0124a5b8ff923461b94bc6403b80761212bccd79b1f8a46f617b92a69a9705746a54819919646f2144c3811fda0dc41c8839f1fae016437c82af051118eebcd8fc50e920bdcbc39785009209e417b979b1f8a1d24bc39785009252dc7fc86d32f463a5431d88570dca1bc47f98ff1237a225c49597a7103146f601884dd093e0d842e38517031e007476a463b85ee5e6c7e287492f0e5e1402497a31d2a3dc40168ff1237a18ec2a0936e805b00b414d82f72f363f143a497872f0a0124a5b8ff90da65e9444b88d11256211cbd38fef03765e6426e8ff32f531b948d157a785360b141698fd71fe61be426e871aaf4b00b417b979b1f8a1d24bc39785009252dc7fc86d3090a13747f986e522955e8ebcd8fc50e920bdc02197871fd65e14bcf82c71fae0cb47a797a182724f5abcfc2f72f3b010c13c579b860e0c047f5559582ba5652bccc07d0002015c08c93d71e9d5e5e17b86ef23465e46bc39784af1314942e48bd2a88320443e548198fb23fba39ad035288240ca028c2f72f125e2c80491cb0dd65e4442b805100861cd417d8f711fe23a5409397971ff217244c495291032035459087b516a15e5e37597948e6b5e2c80491cb0e6a5e228e5d1cb1dea0be477951cb860a0bec7e247359dea1bac17b91cb0e6a0ca47815791af125e3e17b9654af1b1f647f95009af165e2417b8feb1dee0bfc7e3979120120144b2a500985ee0bfc7e386eb10ae3dcc40c87752cce402c39a900920021724bc782ff1f8e0bdc37588571032178c2fd9655086210bc947800d00160cfcbc657919dee0bfc7e386eb05ee5e44bcac8170f925e4e35e8774af230bdc37588571ee65954805952900a240042e4978f81962622bc6c10d1ea15e2e17b80e8af130bdcbc380e92f091e9e20987a706e55e1ebc3830906063faabc3cff505f6401abc2cef71e020bf477a5783848e01fab16c4432c595e061f2924cad3b066cb4e577f9182248abbec1f1039109f613e85e2aef709045825779a5de4e6239ec19b0e795dde223968eac87019408848ed91da1852a94c0512a5115f603a857d026155c604a814c8ab712f42be855a99231424b2146338c3a)))) (q (q (ReplayFast.packedGroup 6 0x9244d98179151a2b24945891b118a483c51951c3849e03e287dd383158929662d4867b0ede151a124ca3302f22a3452c89d9088e09245648493087e2e248e18ac494b3092456490fb14b205e4546823d160a29c4af1896f118a10ec8a28a32a1f7092456486870c5e06941c8910e849305e454692bb121e48741248ed3abc629c2124d2bb1226242c30e8249159628cc0bc8ed3151909263fa82491f1e27645198493087e5234562816d0c56177a7c7c68b03fe4b92124d2bb122245fc3408ac5256a28ca0bcc179104e2b2a0bcc249122247f40bc8ac90cd228cc455c7b5237109260bc92bb159105e612489b302f222ac52c8e95276e2762455c24913664ed424983d3033622ac97e95c8915709244d9819b07a6471c56242498ffa05e4aee89d903e220a4124929314b109260098025031e0922414c6792b8905e60bc8a328f9358e44aa417994e21b0c3588179158a22ac3e48f8f10522b227c7c6c30d6222ac3e486810f56124c7c789b30c56177c0b681f70cd64bca7c7c61d07be47343ef48ab8926004c01288ab0d02494c2f2862b030d22ae24995c91592525c5654179804a1b0c1b98a710b8e1eec8f5817914b20f1c1ad848921f505e630b80250d860dcc5388f8f159619bc3f4817923ee171c8f587bb1f5a09940bf88ab29920f7c564824913653eb67c295c106f20df4840417994e2009436183731f1e2b2c3f4861707d605e44d94f8f8912171c8f587bb00260094358818f02fe3eb47db8377084e452c7c751ad88b646b216ac2d52e252a962b995b315494ed6249816d02ee56ac562538181c2023c0ab4f2b9e560c1417f90ba9e573cac17c8f209e3f3c3478f83011e814ceeab08134921318941ef8908a48f491c10347698d02494a13bc76904ed4cb636684dd00751f4694581750fa14c26188840f2c15139e0c7800b09cd3ca67948f0d05f23c7a962c3d325a54ace928952aa52323f43d99404a50b1fbc40e921f267d4586a7d827ea13f4b7cae84dd18c3a4c3a670c2d928f60b8a66fc4411159336e3159229160a07fc89c88dd2611335e413807099a71af43c34cbf88ae4712311c96b11ca377a0e2c19b00ea188c1e596b9038932ee0ba86712ea132d60ba8b8899570a7c8724b918fde5c225c4c3d9196d2c5e1a79710943320940d0ca1900e2068458b4a1988de10c20d0c1a114321a345c44a1983422e4450c807117f70f949364a19943232d45fd8cbf160a11bca444c03801a452a5fdc1a125ea2e4250cc43114322c5e4158ce0943306845c88cab13770f14858493dac224a2a1d4d3c505b908b649e87c0834308b460181a100e2577465f89bb196a32bc67083a9250a44d20d0c1a1162e0d3c50c83a9195e338489a891b118a26ec84f8cb4943326ec1e68cb4937732bc4dd882c942b0d3c9c049bb845a300c6578ce1075219940d08b1714322854ab68cd3252224448bf92b5195522d63e98369076d0ea66578ce103422c5c1d48cd72cde24448e892fb116a07c460143a9916a300c66f83a919a6541c0b689bb197632fa4ddc8b51806337c1d48cd3195e3384a838183030a05b433f84a3143228544dd8bfb2bfd26ee0d08b17195e338450c8a150ae615fc0448cdb040626ea65dccaf19c2068458b84c1265a21a245ac8b51973577421748b9917259ba5fdc0c30b4a4f9c0444951819a59bc8b88206916b32bc41643a983422c5c6578ce1281a24448e88caf19c2068458b822d180622d40538951196a0ea4bba8070875306946578ce10cd618acaee823b07de32fc1d481e692a322d405383ed045a300c0d28caf19c2068458b891b10aa161c3158bfb00de02444a881e7047601c49448cbf262a03bcb824951980632bc6708a19142a07445828951197e4a240384bfb87da0694657862b03d608ec41648b5995e3384489890b0c361d84655422d995e06845fd8b16834332bc67088b519be44d445a8cdf045a01c40d08cb5197232ac1f58dd119a62444489917f121632ec0b69415014e1eecb6a4cbb916a337c6558caf22c2338245ac22d00e2068465a8cb907d632bc6708dd119a6186c65d8c031d2205b43ff41a19976300c0d08caf19c23744669861b045a01c465c92b127a6244c077890b286e029c1f79415116a55c26e8ccb9045a01c43188097199a32d450a8dd119be223c5574dd19976300c65792c519c133361f59458997708b403895dd197e32ec93e8cb526da259c96f92b3195532ee6578ce10cd608b403895dd197e11443f78a19142a336cad2957312da4944ab28cd32ada32d44118caa997309141168070995f20ac2184ca38c5e08f45fc44f1809e13c25fdcce1171b1874a2a92b09713300c6709335172116c64158070845b2e24237822d19c2091caba85b12f06335c601859f2eba4e5466d80ef086612f428495a518b12e2665f87ef045a4bdcba48ce107c632d49a780a68f5b0cd4b47422d845a08e46018443115a32aa116d2bb121e4874237807f18060694116912b2bb210cc08395a5104108b695d891b118a19ac65f9331014e1eb465a97410459285e96c80a68f5b285c66f862b0f5a273443491d10472467c4888c030d2617a48fd4a17a26a246c4628437228a32aa3d6c09507525b72331c1a1276a0e6a2d8c82b0f5a198c2d88071104a03e2509c4412bed16c62d185b100e218bc41285af1db6) (q (ReplayFast.packedGroup 6 0x10d60d2868b221e18ac0bc80a92b5e0924335843514aa2aa42248dc3252215cc5528191156910d62bd8dc2849321ec0bc80b5015209244ef882715c2478c3da8a3c849309141248461246e209c57095c508a24a44569424994c611243c08823147902a643d80a9131e008400d8249022202d411d81a507f605e435f80210d72006c11a82f50f0e118407a82990bd5092643d80a9131e05e4a1f89de8153092405a8179086a12fc2bf861d0cd61a44487919f0152209c4eb89e31e925c7c4ed44bf886a12fc05a823b07f605e435f80210d72006c23080f505320bd408887870bd73d347a7833b1eb512fe51980b4886b02d49b589730cd62484564897e849321ec0bc8249086a199c9b34435924e263a124c2490c6210d458b8972886b0924318887b086a2c5c4ef443582f21874b2b891123a22b2a124c51710f602d40bc8021003616dc124823b021e10d44b989d513be03342bc862122e612fc4f189f913b510d600980210a2e039c6ee857901e6033477142498a2e21ec2db81790926008400d82490bd6084c0878435131e261c2bb929c8bd705e405a887b0492185c2dd88270fde17ac4c781f721b117ae3f785c70a2e1a1433686170b7614241fd85c10af217ac34587fb03de190c86c887315c20334a4a42498a2e21ec2db80b502f2004c0108dd70c563eb441395c50fde1914326866503ee09244b94fad82f2008400d8213021e10d46eed36b131d10d62bc84349baf004c010851701ce2b4c4c4857726d127e643d8179092618ac34085df02da2c5c4b9857913f12c5e05a868b034a443c564c461146527e60fb89df019a524243dc82b0169199691c86648bd725cc4ea967b13c5087e10981790d7e008400d82f5022e03f410f887710f623fc47285eb1bae3774194855c93ef26d43d989c092eb0b4cb4448b78c622734adf40b5916e02d44ba930513f113ee2498013092a006c31684fb0b5e27da4fccfad104a514458b4975a27e56bc98295e312ce47440fb92f707c628044ba92fb141627e2551c509157d285611c81a525e1239ebbc93bc916f02d40bc88b711ce004c012802100362b244128aa3142a2c5caba882915862ae421d92e2962f270433b8b16942b0fec4128493036a28547f5842c962f124c4e0843b2522479cb5789b49593282c551916714592a8e3f7843b266d296621d8b16942b51444d84a0b8926004c24b80211591239e45b80b50926125c0fb88e7130e10ecaf1971112ce0d4c8e88a0b25f6296455148e78876239c1239451135d239e2da88251db62ad49488aa8916f02d445b9305155922de0bc80b5116e15ec94448b7816a124c4738abf142a56ec2d68ae10fd207dc7f58a112216255445b84372c65442e33b87e90926125c9de88050f661d248dd8ad29fd716b407189ce942b02d450a95f11179285650a898e9e9319fcae248e782f202d44738179131e3d242ba8509097a50b2565c1f725f5239e2ba8509097a2b2c4ef96db11ce21fc07e954695972b2c11c8fada8a226f2565cacb1e9323944b595e2959715d428484bd07f6377c2ab86bf00420bd419f83351fd527de04e84fc816b02d40bc89f715962a72795c5a50ede5d4a565c9850afe3e3cabd49f793ee26b47958825154127de05a898513ee05e400986c300421ac411e862f17f2209454480e7154220a42bc80cd152a1f1c56587b30b5e3d224fbc0b5130a05e4a1f89d2816b05e47d68a9d0fde02d44fb95bf2aea2a1454484bd0aea14249e049f79f5a2a7488580b513ee26b41f39121848216d44128edb15424c7c54a510b93a65e0cb1589ac9f5b05e47d6866b1b853eb62bd8577150a2a24add8aa110ca5c7c3d5925d1529370e3f7861d2c9102d60bc8dc3130a02d44d6910b153a124ca4e8fad1509442e343862f269e5e0c4e98665834a443a05acdc3130a05e42498497293a2a1405a8a9d0b6a199454495bb0cf6571c55085490e9219dc3f480c32dea201287dc177241519962da84930d861ac428b85752c56274c412824115423b6c54a95ad0f8e1ecc89040b589265274542857b016a2a243338493293a2a142bd910b144d02d624984972b7616b455080b50cca244433f91d10a92030ca4a504b8b6a090476d4fad8af6552c7c7c90f243a579a7c3d5ab298257227c2c68d049d3cae3f4849303ee19dc97c8a952b5657240b687ab23ea4e62769c80323fa4e2a6e1c1790fde370c54e857f0c3a19acb244dc38232124c0098497004213ec4128acb159319ec2d485471592152227dc493092a18b42d784fa95972a24066857915422a144798a9510525632564c76f01c92b162bd8986951b3eb47c2837b06fe3e1a332ca950cca07dc0bb91d7016929c6795905920960bec7874a338042006c11d81a5022208d24ecc383201926ce07995de8f7f1efc90142498232145c284867525f6033407388691b8624020bcca33049226cc0bc8a8d1592217453889d9276a44ea538cac5159628cc33e8c5b14e22b244348943049226cc0bc8a8d09260f9431287df0f56572487d4ac994662b14565867d02f22a3490e8ac913b23b4c62dc7f51f1d2b268cf8249136605e462d8a8c958b09244d98179151a473456291eb12b6242c56451eba39a2b1433792aea39b124c51995c90f56473412489b3121a18941d951cd849226cc0bc83e515192b261f2947c9467) (ReplayFast.packedGroup 6 0x8400d809f160a18ec98a409f867a0644104809f105626b452883d32241027e0bc8191041207fc31685fb0cca0cf45fc8021003613ec04f81111649027e009801b013e008407389ad151226148f98a84867b05e40c882090c5a17ec33281ff10a205e424980130d7e1b0c01286b90d621e1c19e85b51db61f1c0c48781205640dc7be85c9136a2b64a988a5e867b1ae435f878717f205e40098021003613ec073811113621a1421980130036027c5e68781067a3c0c7ad8ea10d2e046c4b84665832607fc4288241044e1994342c6851382269434cc3cd24e51a16342869787ca189424995310df60eccb578a5e8d0b004c00d899314ce110427d809f1b762ad2332c24303fe214424989ad154229441e991c7152a56ac3d095c88c770904088462d832207fc42882090d16443c308862d0c4e18ec332928f228626b45508a51152a10cc96246658482090c4c289ad1542294454a8a8500ea066c8f4463b83221a2c887869903221a2c88786270c5a18440ff8851041205e48a18433067a18ec52f89a507ca4b4a31dc433079a4b4ca9889b4867b270456c8a67156a16ec0cd8781097a23ec4b488208413064434581a5067a08243179165221d08260c8833d2bba0694124868b02f2125c2e08a9d04122c148958a63221e10cc1e686110c5618c44b9878115a62ab44b592d311ca2b846ef8684841309240c8833d2bba2a740bc84970b8208e44c7863b0492064411c833d2bba2a74010801b0fce5d241048a62867b064412480a914fa02a40d2868b0c5e582411e81790d861ae43eb882517f22a044148a6f14f20cf434e85730b6a16bc4c08a6d0d5223ca19ed23708664b8a124c1910d1602a40bc8493092e1b0c35c861d124e0924aee81a504760cf453686312c12199432681ef0fae0fac45b81e7130205b42bf9481292229bc06185a50a910cf68618178849302a419e81790492430c536433d849218740bc802100360cf411f887b13aa1a5c489927702224c54861880693ab15fc562487b932a0cf411f845f0042006c08893fb0bf626c2407c1870bc90cf622f86bf00421ae443d880f104e573c3c3842105e20cf24e2c7812d79203e36186b10f8e203c62d487ba51e17ec4ca89b0849321ec12489c50846573a4e4c16d12a121ee124887b138b265431489b18926004c0128187222e178a43dc24910f6271411f89af043e26c24e2c61d160a25fc4d8d4f114bd21ee12484970b8221ecaed89c1136a187466189a090f726d430e81791362595c488917f256a2682124c0a902f226a443d8249150216de2db928a849326a44d7824914f126be30e897f82ee53aa43dc0a910f602a453c87b3104e2a0243dc7ab13521874249862924ba178c9298a6f02da19349458913121649dc43d8a49247208fc4a88980924f0644054892714d625fc0bc49278d1a249c41689958d02316a4c3c4452605249e3468927105925fe95d890f243a25ce3c084451041249e30e8179092e1704aed892715122a54b2b891122fe4ad45134927892e1704aed892715764aec488917f256a28b2493d75502f121ee89e8eaf0381201e5548a55288a26ba0c8c19110f6277c0bc880713c61f9c98989c8900f201c24992bb122227248bf8927256a12144ed49278d02276c95a89c88bcf15dc2f34807900e249c41389d2924f1eac30e92bb1226242c3ef83e3138a44fc86189d4900f1eac4f187e725c1064643d89df0c3a05e44ca819113c619a440385b70d2124863c093fc900f124c24b85730afe15dc2bd897313ae2754a4e928b138a24441f3931f13b64974a8397530f5605b43a488068323277c49085730aee06444eb4921932a277c86189d50492276ca0f89c891cf0fbc804487b90f620944f1487b9056274c24987fd10f6572441487ab132a18941f283b38766243243dc82b13a6276c43bc44525c5214634384970b8219f4ada47fb83e2086a3dfc66f0f7d18ee57095db0c762afa3f4c02d200d1aa60668a6e8d0b576c55f466dad7a4e5a321c90f262a03bcb5e45eb812e46122f3c7810cce14242f3881a8b6f5d94487457d81fa200225fc19703e25082227c43d249910d61b8841e843f008400d820982224c5205ac16d0f56239a054c0a910f610d405a81790026008410f8209157e113c07284bf104e2b8225fc44f0186263c4de81f7092e4be4a4a8ad310de3cac4288aad01ea15f2227c1f7137a124c24b89e715c24be4569867f0a921e5c9aa4209886a21ec10f898f03ee02a44de81790026008428b85090cea03342bc80e7097e113c570824915a61fbc2dd9471041112fe4c789bd0026006c04f85b7155a01d4744444fa80228f210fc87b086a07dc05489bd016a0fec0bc864315c21fa433b92f915a612fc4ef8197089e564443b91d1292a030c2f58abf0a12087a2f5c493092e17aa25fc1f715c219dc3f48493047e114447e896723a247f425f9495100a2afc29285091c0a23fa321c0a910f610d40bc95bb157e11443f7850903ee190c56986a912ce579a321c249266e2ab22f5c67f2b9912fe8e881f70926125c2d6820d01865c1c2a487490cfe47f48e881f7041605dca688ad8886b05e43358f8f267d092631486810926004c01281870bbd02a612480a902f210d4ad7866b26d615544ea4435816a02a412283fb004a069421a83eb08c248dc41395c52db1))) (q (ReplayFast.packedGroup 6 0x372444588bb1112211432a85bf0c8e199472486f90e361344a2384b28ccb16fcab390b51b6e134402c8a3280fb222c45d8889108a0a7c2df804b157e3924ab390b51b6e1344017805900fa19940da8aa31bd52b0e3ec8e50957f16fc02586f90e36134455dc7d928923942134cabb053e16fc36e86d71c8a392c25c8dc904d20c1471d4abb984e00a401780391b6e37ac554caa91bed2ade1bb934d1c7d2ad6721832b1c752ab601f85c10b8a02bcb8e4aa98b7e1714552c1d103112a8e2df85c52e7523a6150802f070606ecac78c268b131274474858894df136c2908b0d0e522d22536c2f705fa215c7734a67ae4656c417d90ca94c75c8c8734a5f94be0c1418482fb20a1297e52a8f1105f23c8a52ac2fd060e3c1a524c3050612389a51ac3852e8d1f3e37387ce8037006c010810c8ac71a242fe85630cc11f3637087cc8c77149431d4a33825201ea39fc7d30e7d289eb028f2c943f3ca450f905705f6412250fc30505fe42e2505d1cb17c924b6078892c941319a430e94b927f927fe90f93fc93f31eccb764561815e04f42b0964293cb00c4abb46738c3a279231dc03d0c750d060158340838318940e044398ce610e24fbc2131f09279e2d393809047113441149e3848a55c24edc61927c5276636a90a48b371b5c2cd48598b8a21624ebc2f3261127561c095948b7b0e742de49b782725a4a4dac619205926ce2888e3683c30b5c0f0403b8db200ea4d4c2cd2b25131e33584c6906b1fdc41a40f98ffa03e24d2c315229926068f0809e92ff2adc04f4971869e0d2403849578e161ad46de40818bde0202493c9ff0315240635291d491e719fc67344c58c2e131245bc3c72d3921ee33f936e8ec318843b048598c02574a428c09922d520d63e993fe86c70d8c4db4829888e5bc2403c04d030d1f1e16d81db05b91e868d092fa8f0f1614b9c46fb819a19cc8e891fd25f6081c320816d23b51b0e0f896b28d53069475991888d2f1fdc9f9468586160bfc85e4665837601f213ed55d04f918ee36e934704d918b636b91268a270c1c1848ef2857f0a9c1529402855b19fc62942ab85560ab48af82bf057a3ae2156c2ab1d6a427416090ac85570aac15682a705523b3a156c2ab1d820abc87242ab854a0ab41558ec4853b144c14e907b054a0ab482f45138a26400415882b92145144e81e9039057e410214ec29d054632aa076c73b01d913ee8828fbf06f24452269caef15e6160c5e744bf9dda3bc41bd8eea887315e464840938c62024c0f2443786fa2762104c1b12d21072e3618372832306447f383291fad064619783231fed060622f810729e905e6941817914b22cba0bccbaf03ee19ac52d8a5d02f2307421c924108ee4aec4878911233e47448fd9547249608340ce819f015600cc41a885907b206020bcc4372dfa19ac23b9225117e186c8e88d3f249605b49bb40f38c2646a2054c18f004e069c4ac409f82f2027c0e581f1015203cc95d890f233e064407e8aa0832305e404f934501e503f607e8a0881e7027c0e580a903e203cc0c88209154227041f284bf25a22b6225fc9c10c4a124cad5816d2c59082605480f3041226b40bc809f097e0ece43f896f2d4d082604f81cb01e60824b7f922d07ca27da104c09f039602a40798191092657243d5922c8323084c8e18a9c81e7027c0e580a901e62a7457084470c6e28f2079c179013e072c05482130d860084358801b10521f1cbc1810f03222a8454a89850f6603cc7ae869b1eda15e45058a8883235e0c4148191169a532c4c94191af0620a40c8867712ae0824a658aba84135e0c5054191941603cc009802101ce06445618579019a1a6c771419180260084073899313662b0a054c09f039605e441582090152064210fc3eb035218ac80440a983e2091410f80a92575087e88b8ae1147a19dc3f38cc70f6a2b4c8dc8e0d1e92255455189008323072c415809f042605e4010801b021e0644570898f147a03cc3da911709163d72104c179013e072c4158209137a4d144e04209841226c4314821e867b1f9cb9a421f843e24249a28a3c843f2b848618ab484131f84ae78209043e2b4c56c8a35049319ac3e8421f92fe3f7c51e4209937a26d462a89a083972094104809f02f2072c41395bb153a2a2430e85090aee595c48788e101fa4d6c91d41cb813e07c44128209042605e424984970042006c0878827153a261412881cb0c3a19ac079857f1eaa3d5c34189e7232a1a443cc80c3150a246c7ac88552429072e54e8a89130a18740e54209813e07c40bc809f038715f48aa8972832318740f892b10153243c8cf857c813f02a404f824914fa209404f80a9150202a404f82091352500450f409f8492082404f89bd0322125c2e081c32bb6265455f8ad32bd628f20e1c09f049208244de819115c20cf456987b302ee484c47b917f108225142898a9d038608fca22821f14c5070e0bb87b3242623dc420917f128a144c54e862509261254582928f14c617ec0c983d3271e134c0e18713285e2ab219ec2490412027c4de833d14c6066c570932114790cf604f824915c208244de8625032205e4582931501de0cf411f8a9d07ca18b427d87ab076518b64de83e50aaf05b42228cb689f7124c2f185e50c5219fc5568abf097a15d4284855711c6242cba78a3c867b087c0c8409f8322) (q (ReplayFast.packedGroup 6 0x38ec1968dd9013a12dc268805a813b1acc3748aad064101f60008045000a3904165805f0312027202dc6d1054609aa01ec15f05ee00e40178e490da20e241388889112e00040028e410b7e1724756803b1312134401e82cb1c7638bc1968dd900b650a401f80cd1b91016e0028e4100020b2c01782650f8e37da01ec5170b7e016c4c4402f8002057c17b80051c8216fc16b95671c8a00f436e802f009637ac09e8e510b9226241c482711112225c756803b0a2e134402dceb7019a537c6e4404b80020104554402f800200bc2df95671c8a37dc13280051c82057c000818d1bd6372408c803d05ee052c09f8e470642376429082550156394406b91b31d5900be03e80019c7636dc01780051c820acc14f888b11760ae472380011c9a0cbc71783331c8626a472486d1056d00066db82b91c8e04b401782b3053e222c45d888911d621142dc804b1c921b4426f82cf0e3601ec000861f0dee066447c890f2515012e6db82b91c8e04b401782b3053e222442285bf0e02012c02d825f002238bc02c807b09a2136c85a8e44809736dc15c8e47025a00bc159829f110622644448845112e0a040af82f704ca16fc2fe85f31c960c844ec8e4506ae1b8c025826f08de12dc50681b501c6094c6fb42b99b6e0d0415c8e490f1e36dc1a082b91c920e4c72643419b6e0acc0af826506820c841ba87951c910d066db82b3005e0a7c4448845000e37641fe8e490f1e39240028e411c9a0cbc1a043fd856600bc14f8889108a001c6ec888b11761b447188e4d0ac209ac717437582be0bdc1328dc906421e2c4978e4c8573057c132805705720c82140cdb71c760a041ba4393800a39041978e2f059a1c1c19a870b1bb10dd601782b3053e222c45d888911d6211434686550b7216fc3238e47059e39241ba84d109b6391437190b50962012c3c9854c86eb0014720812d005e0acc14f8889108a001c03d8dd900b20d0671782cd22d90b3e09682b3005e1b4426f80070e36162c03d80010b1a1bd437b86250a12066447d88e30ab90ae62df84d109ba391429b96de856f1bd4ac0429f82be0bdc89386db0da2394409e8e4885031a6c6fb40578b7e015a0c6c5bf0b8a075c0c6426b8df21c6a0c4c1db1bed057e2df815f288239420afce3b02be0c141838dc91c9609ac0028e410312121c6fb426b871209a46f5418983121ff421841898b7e12e472282691bd617244098d2682bf0a04053815f000a39042df837f071238fc6f5934d07da062a0afce3b0502029c0c48a19000a390424480710db609ac440829f1c920b5c1668db71c5e32a415b815f0656390a15bc5bf194e170c2e28371193e38fc1ca9226853f1b6c140826b111622ec41f8887126206240d088131c9616fc1fe87510eb2393435186a70a2e1c6c3e084d109363914a278dc90a461e447234281831206840028e4109120a6c0ef41898b7e1ed43d98ca682bf22340538e410b7216fc1c883ed073a560c5c08ca71c7e1bfc30c973702be281a02dc5c30b821b7c9ac405789a2137426f8e452e1e391a003c057024201ea002c1891b6e00146f5805b000e38bc2e185bf1c760ac414082cf2ace31c472285c90f9a3942140ce49158616fca204189800a37ac02d80071c5e097c1df85c30b8216fc30085f300de0adc0dd81e916e62e7c0c48e511bc217244448e45108a096c38386e31c7609bc36382811b92049c1828001170213443b18848850338ec1328e4b060e0c845c0426f8b7e012c85a855909a2391c096800084b739443ec8e488313016c2f98005077e180403781e91bd606ec15b8b7304ca01bc2e185bf0f9a0b8a002c5bf0b8a09a40c7804f000a391402d8dc904ca19543238e4b0a9e0c2c29283211949001602d85bf031606d41df86010be617140c7804103d636dc15b804f1c8a1b741348dc9006a09bc2458889108a212c44f83411bb216fc17b8e3b024e01e4000800509b6035c723849b0311016e1c183851bd6394409e8e49057209a46e485c50502016c722825b1b6d09a602396ee84b70954725813d1c921374185863a84ab205c3e7413d8b864722003c3bf05062ad40038377156e21642038e3e800f0a7c2df82691112211400386dd0dae1b6c3688e451c96394472484b92ace37246db803500b2199403d807909a206ec2008dea800f001c1c98e3f156a170c1c885c5080e0dd203ec1451bed001e0038dc904d201f4722803d11122114440888d156a0a7c14183bf04ca11946db80592b061bf4726813d04aa376209ecdb71c8a04f471d82d90902096c92b44819b6e39142fe85f31c8e13f426d812d161504f608c813d00f6136c72344659c760cb46ec89b704b708a46fb4255865a38ea003c26900fa391401e88891102219c4468ab5053e095400384b280b716fc2e28041031d001e6fb848f090223a46f58a3305060efc2ff8601077238fc1c9800702ba096c41c83fb00b611946ec4a338b861714203837291d316fc2e28041154912ce134807d1c8a00f44448845053e16fc6db80590cca23a403c8deb036a062a0c4c143131101f6444884500fa372451985bf096606246db956709e62aec7244189806a0a7c2df85c500b2199447480791bd606d40c44a33808a013c6db8deb00b223a4332c1271c7512ce03e8dc9006a0a7c72384b3008a013c6db8deb00b204a447444b39c8e) (ReplayFast.packedGroup 6 0xbbc17d83031f410bbe77482fd1ddd0bb617782ed0d5a300a440ca6714c5219e7f692528a5714ac433830b2089219e78483011e352166228845719c51f1e3e39058909356e4424484b9e260bec8294849a0920bf483e48438dba0bf47c6483ba96a1caa41cc70f296a0a723e7c7cf10723e7c1be90da90730e0c1bb8f9c8f9f415cab78f828f9b007400780e48f8f43ac18090ba8f83003486e47a181663b523cac37b1c351e3e0e8878b8082061a3b9c3091ca91dc6335820c8ec70c2483e475787123e7c17c8f968ea344347d7838920e91c06380908505f2433a380c2fd29891bfe37791a28def0c047d046f1ab6e42e236ecf991f260c1c7c046d581965b1a368c3df02ea189492346cb89120b8a090c12d02423d9a353c26b2cbe5332351c70f1cb51a7e22892908ccb0f4c22b90148c77116c5f84209a9da06c411a8209264a1c2a045c245011607b22d3c5a70ee6152a30cc7a112c516e61e393928b1b05fc2e741f98ffa163463a8c6517ce319c0fc92928b1b16342dc8c7717d6170633b87b50fce4e322dcd1ed13162fa22c6cc8517e640bc63e458b848a0254b9296f289cf112c273408f8c52023c2d9954e8acb041c0a945618a164de22acc3ef2a9a07b229bc9112cdd14ae52f9061217a0bfc7984503819a21c446f941725f513ce1a7843d266512e61a784452d7d00de36a8037119a1d5a239d30708e512ce9b096b281af035c63944b185e202fc17782030cc111560b1818e88935624258844908aa308a258ce331831127e78f830306164122243c0b11da912062b2823688cb1dc42a743fd87fa1194870837720c511961c2837b20a91006793837b1e650ff6874905706fe436a1dec6812d490e4e1ea8b70806f1b5401b849c86eb02e40884341868204940968e8a86833a5c0918f508637400c74e81271df90b3e0168f011fea0bfc7e942cb8dd60c6c42b42b98cd6428410342b78c7e19049b8852a856b543c0c542a986b60f142248fa508fe3e9a153cba121f63492151c48b20290a7e313950e85030a54138c00b284909be14683ba84d700349fb425b927e0ef2118c70f077906ee30e87b52e524a820c6c6e30dc2494a0c4c3df2a35057e335946482bb4ceca0640a1801e02820a5c2450352585a09fc3e5174504f60ae803310763a9a06bcc7b06b6320a060d2eb03c90276313852680fb18ac29340798cee07dcbad93bc80bf069411e823080b71714b8d405787ca0f345c1404b8daa1cbc2928752808b0b6c14e80a680770b1c72d402f8452093a000c0011c2600bc16a80011c2600bc0218e3b0caa170c2df85c50c8e39240228e450096372402b8e51007606341688deb2cd61724725854f0a4a324c68c82a9070238bc71f839f06e100ee0008e130076015e2e185bf0dde4792025c0011c2600bc0218319296e3944724893705a2012a022c0011c261bc402285bf0002384c42d802f09e64f1432a86470a9a0c6c953404b8fb23902017ce3b0002384c32a85bf0c8e36dc02f81b5005e392402b82c100960c6c6e48e4b024e01e402d8e4480f314944f2402f8002384c0178e411b6e38ec32a85bf0c8e1b9409e82d30072394449b929b23565a240058dc9063639142a78deb1c9614942e48c931a320a9c1c08e2f1c7e0e7c5ac405f8002384c0178e410caa16fc323805f0dca04f41698e51126e4a6c8d596891b920c6c722854f1bd6392c29285c92f1205d468c405f8002384c6db8e3b1c920b040258dc900ae0bdc18d8e4b0d96017c72284dd2bde149444b893512561a7c38d405f8002384c32a85bf0c8e016e9e293e110b5015e724804b0002384c6db85fd0be64a9c722850109ba016c12a96851ca2015c6f5405b9c8a372471d86550c8e392c2a783091cad015e6db80011c2600bc72092a71c8a137471d85bf0b92333c24483471af9012e71d8db705820004709802f1c82012418c8057126e09a48a594b7254e0b146f586c91ca23914717932d0df2127a017cdb70002384c30085f3077e00146f581e90376012c724805b1b92012418c802f00ae52dc5cc83871ca1016e02580011c2617cc2df85fd00b64f1442d85a50a05016e71d8db7024e012c72480011c260efc0028deb037617cc30081e9057a17f4722850113ca13742928b991c960e1c12a8e50809736dc0008e13077e00146f581bb0be618040f48e3b057a012c6e4805b059237240008e130caa191c94d91ab063639142a78e4b0a4a2de202dce2f00b200ac71d8127057a0efc0dd80791086016c71f83791a95016e2e185c50bfe18041b9937b06e1012e0008e130dca01160248319229500f60bb8bbe8077096c720403985a65c0a017c5bf0bfa17cc28085030a724f12002c5bf0b8a27ba000c001009637aa000cdf7000a390400081db005e376401d8e5102be099471d803d007e05141968e2f05965682017c03b1ca200e40178e490002057c0028e4104ca01146fb81db1c760ad414f888b117600f401f8aad2852097c268805b1c5d011609c803d84aa0c8201dc001007a00ec09f8df6807700f40af82f7007200bc72486d1071209c4444889700020114722803b09b2391c0a58df6808b00040af86590caa17042e28045013a38bc12f805f2c0e030201ec15f05ee00e40178e490da20e24138803d1c8a01f4717809d805e39240008045111622ec0af82650b7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x262441284b91b490f861f281b508de0f846d189f7043b01fc10e898887c320942228da529a621fc4b796c4875f0ebc4128da4875f12e41d78988827b07dcae88677277a4e64a4a82c302790ebe1d787770f02291c6cf43d5897226241d7859f0f02367a1d7c7e707aa368c12083e117a60ebc40f896723fa24343da8d1887c30904a588d45160a51446b343d58fce0f545e9928b121e4874222881e87ab08e498183af886610ec8958d66867311848c4432d875e0ec449f42ff927e1c3c3eb4209960a08220f2c62f047a06940f242ab8cf63182154c0670bfa19842b19532844f0a7415580432cd506be5cb8d091a1653f4672403b888a32d200cc107007616845338019035e02160aa803f02a501163c9832080770aa401d859f105900ee01d81070b42109402282f1017e1e0c2b640458076109411c82a90032041c53385a1010a051406f80270092168421280df020e4c5402283f519c1037ea77850b155101162128107262a0fc406f8db9008a0fc440983630de1037e083931507e2109453385a12a122464203860909921d6c1b186f103bd021601d8425020e4c5411c82a90032299c2d081512a06393cbce80852a122464203860909921d6c29581de810b0fc41b18a1f008b1e34022403b855200640838a670b4210a4215876d00765434a8480df22ba0544021832080770aa4214842b047200640838a670b42167c11382ff0f0a4574042831902a2540c01d83f906c60ce47b19097065a42e219cc2bb1eca0ce484e43c59f3e43a41c090da85770c8c1938f60810b119c8ae842908561db45338321028a037cb038187010a132c03683a507562044546878d06c60f141ea82bb1d560b0482b43d598ce2dcc634928318e50f167b590e5064e432217fc76d0032041c53385a12a16315c48c879b01be13240a8808d00865a6439540198552006411c83c507aa041c98a826104ba16842cf815100de0bfc1f0889f0a550f86038899b140a24f450742ff84c2097421283210ede0bfc5268a23153226ac3b890b085ff0f842278a1b07960bfa227c3d7089e29842638175093f187c9ba444f87ae11049e1924d15b90f864cf89a3278626fa1eac26104ba10a4215876d06410f1611c825d04be041c2cf8145078a0b641df83f5262a0f8424f926d25ee269a1e2c1070b3e0f1498a83d507c3288c5348a9902be26aa1eac44f07c2269c4cf83d525ed0f861f0849f9472459c53d43e187c249b2227c9f513fa265c94189f2878b113c3b8849f13e227ac1e289968ee3293451183c51355127e1ea83c91435113e1f88e030d8a097412f826305fe2a3440891c906ba1efa17fca231472286c227899e8033041c2d08155020e168400c81528467127c8658f1f05fe41f200cca470552041c2cf87710bf6182c0d881a513b2192432e850b0466119c50e801915ba298454c95311371006612e825f003253e41f8878d053a1efe4fa8a0313e24f0c4f540198eee1acca1e8433098e380c2ef80190f7e186c2c094ba8f7f2ac45538a2914a61efc5414019802200645608a87157228ac3df8a56943b109451947718186291c3bb81070b3e08bcaec82350c9a07bc32e842908ce10cc93189d901c61824afd83bf143a1dc453488ad14f51dc61df8771157a2aac54c9451263a26e456c8ace8ee31fbc3b8911f10d1287651192f714390aa60838a670b4208fc0aa8153007e0aa40d74a47820e16842b689190cba58c20d7c107004e06bca5694ee8553041c11f82a9034a120c11a42a98b42041c11f815302aa00fc0c3927d047e06041b688270b3e2994154899f1472286cad48a1c85530aa44d391ed13450aa61548a7b29fa291a154c17505522cdc5304a65937e29945208a7f02ea0aa2585ca0d2a7d2bbe7fc8fd505f2402a56cc62b03ae4562565cacb157e0c1c51a4acb86ee0decaa84ac987124382562cde71c360e047154ac39c3a37a41c08e2c957f3c2c82a830920dd24e63578938957709141f79414956f5514aa1484b943e0ff41bb837b10952ad604f8a670d12041c7e24aad9e960e0479c4aa9801600540754aa580b21be4a704a67892e299a2b4c495092e15a404f4aa3892a125c04f85a11545281e0598a06954715a49fa80bf0ad5299e24a89d9013d298e6089335173d297e06a96c69467007cacd48fb88a223ea3f8cd731b4636a49e88d988cb7196cab587f0901b0c744069654941b007400780ea9087210c7c14a07807e03aa4f7c3871fa927962df9762901b010c0a6475b902e20343ad49d98b4215aa2d9c5b3267926de0bf92b522ee54f2424c3b107561ea473e475b8f521d6a378c8490de126a60ec96ef2b85262e00b800b031d24d646680b30a2524c60bf867122f24ad2497d0db20ca0c1c87b48bb805a407239ac489102620442458423084e1cd445d979091f7116c61547359bfa00b446691a30dca1cd2378c6f120ad23ae023804915191f1e31588988e031c043e348e984f223bc04548e3acd24982466c02d11a6233480348d3805a3fd2466c2f91fa522ee1768dfd0a2722ec2898fd3060a3c0245dcfc711a63bda295ca5f0a551c863f782e708a21c8498848998d024a9c7f68768912f1a042f242c780860b1c13c488b861242da444c8891f2e43341c090c0911322247cd8379218d22261c3837b1f29221e1bd8883a17e3c9418490d685df) (ReplayFast.packedGroup 6 0x23660c0848d03ee23644ddc7c90486060424689bb14bb22e44c449bb8476118491b92390cbe069476c823507d61a94a768ab523124bacb93808b2cd2011c026842f1dae5b2cb4a48d98476118441581a5046a0fac91c86a51b5e2b4cb9384512cd223f41ac909f12cd123641388d9185212344158d7291b320ac3e48243137623644c480cd292a21a48e8942b122259bc62548d991b226ee52e8dae91b306043e482430cea23649b58aaf187616046e148d998965b8c8f14181905606023e8ca7718751e1e005976a829f033433a8509029e23623b8c5090f0255cc4b3952312d506064138180875f03343c341818f92090c1d787710fa226ec5ef8be1175e06044c48af12cdd060611f8181197e2f624ddc7d114ea36bc6a889bb1a4d29d63e883af0f92090c53a861f251624445588421157928262c29303141229cc1a28786957b4e8c6584a73a6060ccc9fe47d1875e1dc42458b048ee31f443b88a728fa31f445394ab1a3fa4744bb743af875e2ac44138d7495632ac43e482430cce2d5a558c3af104e36ba1d7cab10ffa4c641d74ab9a74634b2558ca7517bd2aae97d8aa7ac7221a253bcd9b272234fa3e4c82b0f92145c0488d7314ee209c53ccdaf2dc619dcaee94d918950ece1d9975894ef145c0488bdf104e36bc53ad4011a4929ce6d78bdf276e312a3e4c82b0a2e02444138daf0cee34943e4929e94c7298c8e892df23fa114409e4a6392ce114447e49f38b5a038c11c8a6302ae075c4f94a6581960d4cb8b49f38ede16b47f5823926ee27ca531c76f034a16b47f580e304724bc44f9c9f302ae054cab3957f0f3529769b58c4c94b705b42ac4a578d82009a4f9c85b064127660938ffc92a707dcb594091a63202421f0c66b24ca2f1a0bcc1791a710f0e11c8b0481230f0c1f082430122356c22288ad19f502464ec8c290476069453c8a7513e60fac230956d247253b476c82351ac25c9c2fc83bb00ca254c048811125d60384b8c409184760694230823507d648e4b9385f9077601944a9865d1db253b493e85932ad62624385858701221564a9f831a93e734b430e8827274635d24ecc9d91ab6110c0f8866b25764904487891125b2467c8e889f319012766413848da8ce35d21e1c3e1048612344ec83c287931d7492243c387861a341e4882c91870f6423e43c991860f2458282391312294e1a7844524fd0f2622283c891871fd4341866b186a07fc582861d04721a4c4c4890f122248748e888c3103628ce32096b313ef109403843c3a70e28cc1e189892eea549467643c3878627dc219843d2ebe30724fbc5ad079208e4b9780e314a60d1c4fb4a53915a329a1e4c8ad18210f0e1f983c303fe2374baf8291086622b41e44a33986a34e430e81ff0fea1a0c33584570d26243c90e882111871ddc3c093431b150f0e3358c1d18222fbc21e83c12a6e0a1445e88c325ba49441e18692940b1dbc5024a1d983a30449e18c4c940b3fac0718409293127de0d282392286102440987e8879330446768c7104720f24aa449d9891a276412149f383921fec4c480ef012a07c492c947693b3276495d890f233e07c422181c901fa22b43fd89891a3e03bc2d697770eee45d24ecd2bb121e467c0f8845b2dc25a3c97f857d13121ddc07791811b15269e1a3927e891b0f8424688272bba266e626931718211e165c68988891b1e142464997819659e2418c04d29791e1622e92bb0f0a091495d845b121e5a3c97f83351ffd1236aee848d183a187441393a3189912363358827091a1e0ea338d50891b1874650444fa566257a1f0c3e119f612341f08d5b2576246c462891123a21e0c1f28a7714e6187c335844e87c31234346882d091a1e0c1f0868d048620c4582931504a603bc083813b09ca141c28c928b121e48742228cb527da347a28cc66b1a0e362c1ef8781267e49ec28c890e90631234418878287af05d41eb8fae906319ac4cb883107ae2e1c60849978cd649b4418cd07235a30d2246c78307c2090c413848d106235d4945890f243a4ff4981877706661e041a28d6d24fa12944c4815d1ac120c624688310f0524fe48892b0891b209c3c183e1048624fc0c58b05047e4c544c4928b121e4874077848d132e500498193fd0eee0ccc3c0815d1a3e129468849978c3e19ac693817507be4dd403a8d9b1f3e16940968fb0927f1e0c41387d18cd6298c99a8c4d29ce1f4244fc48b041607bc91c4831a66a30a23c1c783178e1efea928b9e8f0b243cb7089888f07209c5f09317173d1dc65f0946716d51d6e06d935c8993279c8c443f1847e06021f0c3f107c213246a888d719d91326945891324ee3f64a7e8d2687e30f845cf8be103762eba1f0c82707c20fc4945891b118a24448e8866b0c3e297469c8a5b19da0f5c227c17524f611f49ba8207041606540cc802b024e07d441843f1a516244c93b8fd9127a341a1f0cbaf178e337c5cf43d58196081a1d7cd751776235c67d4243875e359c12193191b450ebe1218da3075e0f546d243af875e209c6c243af8486368c1f083f118822c141d743e19a32122c6c282432a4a368a1eac7e7262634621d7d2b91a89090e4128da507c231041d7824307aa36121d7c44f07c20ebc62043e187c2113e4158d8487ff08e452342e785ce0ffa1f8c3e11b46111c4568d1887c311bc1f08bd32f06)) (q (ReplayFast.packedGroup 6 0x96c25680772cce05aa101c6790c4e52bc4d8846f0496080c2d5865f02f5080e237824b0c4e16a433c94af13621a1c2df820304d63284a88829f0d2e492400b8201035a045c118832d140b10c4206840901c61dbc502866102a20c8428682d117d108c65bc87d5046132862378c938bb632467f58430840719dc31385a90cf252bc4d886870b7e56ac943809d055a12b403b966722ae1f4c3d1816b04b625946138433065a41741dc913300ce0efc23b88bf02a2474406180e30a8207bc106416b8406143c0b5425b8cf2189c34385bf250e027415687d30f46259412d48199a92353440c8d429903312461f8819188931f622383d917124514b10816d118217a4943890b25a931de1e683d9180931be62286212a0e30fa636cb03257a2cca632c3cd07b22c6262bccff1ad633046164c53a54e3e1a311c7810c4625ca620c32f27dd30a61238c5c984f16fca8382ad099e59da60ec67703e2111c91687e70f564a1c0b69190981f060c8c74c0385524172155c2ab099646ba2d5c5ab0cf216fc28582ab2d6a08043ad9721235d2b560668ad5040d2fa68a983b895ab474456a455b8f02156a5f2c76b17c316945efc0892ea503068a080c097b316b48db4bd38d121f548134bcd8cea03541a3971681bf1a042d0876b120e4ce40bd80e101be46ba5ddc81124bd2ebe2cc89b31d1e1b1a2bfc57f0f0219b248ac781122902262879507094616940c180888aeb14242ba40c1834a08e491480c0973f12bc7f54b87834a08e489c4b79a31a453c3634b7386f63fea5b8c2472d592dae886907506fe43ca5acd0251f9a0dfc8074b4d8f5645ea5a4c7772eed2cde04f85a10ad12cbe3a3945d0c9248fc92f4b25830a07a22bac57527412c5ea1e85e28a5b1d3c06a9735298e18fc2964af1830a0ab256cd39119dd24fe260952d23a217a449f4ad7ac2a244256ac8bf13a9112e225914895a747448fe91dd25f5173e2e78d76959f0ebc5eb4951acde254445c8ac1122205b4320849923fa5cc44014ac1819a59bc45c89110c7e236c8974abda31a456a48ac577122a537255ccbbd23da2e82080c1010031295e0d2823924521a2c0ff87f510c223743308a570a29245648a8694956b060cb004a939ade377c6b140b5aa0e02d492e45a383ee1fbc2d143e18cf60f821d4c09510a2527439483a8938f271c00c4a8f8d064d0a53bc34711d929d631896e494bb4014b6e4a198a562826204840f076d27b604a96dc8c7303545a7444188825c5c31c847893ab1114921496392e62d52476d20112e5229e0379492879734843c083ca90c3041cbae480988ea47044b947bf850a3954034909c8f0b2c9c59891ed16711e0e9648b9283d7069c04181ea8efb05348be808d2a063de44e3469994ca28622c8c59125290f5e22283d6883319c420c4639917a19049464419901210644da45cfa3da34a22d1d5732d52259a28cd4ab0b9d0f061e0950489e708e4a0a448da2920dc20a7cbe7160e31b46378579029d0ea628283a88797348468988ed1a350e6632c822e83f307e464e4287820e46fa116c3cb10c2303a10ed2c70216009a0b7c22d02de08745b58181050e2f84412824f17be59343c242878efa2e7a0bec44302f908760b7822d03020a1c127821d088a5e04625421d87ca0872143c16f045a20941f28445265627b4626422d873205bc11682870f7e2f7a143c2870f050f3eb8088bd117e48748e8881d0c8218d410642878d3212345d7422d82de0e6411683e5088a32d49268d24845b209428c8989088a0d3c31283e508f622f4460921d121612e456a8ad7196a466c410881d0fbe1b343bd877f0fd608b20e2c34f0c4a0f9421e819b038a11ec2799199117a230496e890b24ee0e6cb098c0f079e0a1c36688a713a9146608c859f2ef6146412185a3265635422d1c62507ca10f40cd95311b561e042e8897312d225ac4859277116223943ef8c0f27520e6c71a8ddf0d9a05cc5524519aef6167c12085a317f217ec8a195d9086603bc28c94a71aa11466312819b2a6236ac6cd878112e612f462c863912d10f862d492aa873305bc0c0839917760f845ef85190f0720945f0451987322eec3f784452bc6259c96f91fd23a25d2409e439987ca11141cc924d0f050e664128445294e258a0b7c16f03022f1c61a845b2692534c6c8887f12de23f44128d9282df06045e38a93151e28246c880912632356c0408d39160a4c540778a5d286a1462040d28b122649dc485890f243a4b74312845703360f4ca788fd927d6070440e83992bd21e74366816f0fda020252ec10704a5229ea9088a6941306045e388251b265004683499b8ede1e6a34dc69b0f35258ea288d748ab703d42ad47d1820601b23e4c1f704191e0ea288d7282f334b40bc8d4e891b5dec25c8988867b14443a34181904e060424695dd067a266c53a433d904e1f241218181091a29d43c18989019a0cf4b37890f233e487450489628f0712340c087c9048629d419e95dd155e1f4430d85811c0e1e0a19ec1f114ba07c40a58421067a29dc2c0954b12224744b868a79a62e068253bd3171b350cf6693833d194d258e4b18d5094eb209c415818114f212324ddc1a703d523669088154891b209c46c8d75105635cc30e8ab911b20604246882b1ae608ec91c81ef13752366413931911b220ac6a791ed1a49) (q (ReplayFast.packedGroup 6 0x19dc1aa80f90b6a1a743268567269e1c2402f843325c623f44b788c525b24d3c638470990ee2fbc222864787c60d2c9be45678b6a18bc123869d0c9a11bc2b3846700be56249718c108acf21dc3f3844511fa259c4b791fd118a4d443a48c110b6a18bc123869d0c8e55d4343859f15fe1114b7e84750696159c1d48c708acf5bf40d284450ace1e6c38993730c4234422b3c5670c1e1c2466987d691ff03e425c887713111f7607c887702dd19ee0bb83e527b10d5607c8355087e11bc0b79783131246d41aac35507b203e4a07898902de55d42da8825048619ec47f8c4c8cf718bc123869d0c9a55d412181a50b3e017c117843301de57d46d585090f02188c62c8d9b09764ddc04b928086ab209433d80f907b2503c12180cd08de0d543ee842a86ab0f64a07816f2952313450e9393121a18844af8961187621c44628207118605b41aa96d317dd1f76066867501f20f64a07816f22ca4e5421995f5069e11046a8467b87b203e433d940f02de16a4317869d104a08f4a548c4d0fce24344aa895b12c2487448588c510361f74b1287770e26266c5ff496388c60fd24a3c16d15a901862df86b50d821af43eb860f00ce0184b9f438d871a1f7a496c50b17a6508a07cc82501f105c623b91972d6103e607c817091ff1114afa46a984721aa2331c4590cc5224e2458ffe85430a84449481998ca5baa3d0c5692a151a1606d8bd888cb1a0c23245a781c6169a31bc30914a917b609d93d68aeb0c14342427d91de09f218ac3130f4103b618a80ec8a7f19c44ed451d8c562bc210dc5991365056e3f38677088e23f44b391fd100a15d40f88c5f0bda23fc28e96c112da21f410d811d23a2082c019830901565dc40ad863725c614fa0dcc62103711b0e01296d88aeb19dcb1d45578c0e251a18fc269063d12b63739794878319dc361416b83ee284a0a0c3350ae903e61e0816b02822c142ab84ad07b22ca407c8af68aaf05ac62e44ad82d6050458283c1265212b20a0c3c102d611bc2ab83cd0282572c03f8c7682830f941e683bf1db6189c40c8aff275e050463248199db616d45744557a65220642ab8c29078231b22abd32910320f040b58edb0b6a2c0c2ab8af490330f040b58edb0c4e20648958aff086603bc5fc85b50b5e16745a88b4b28162d5240cc3c102d63b6c33c86270b6a16745998af50e7a25a44b1479f8cee57ca1e0c171097205ac3138bf91db616742d78573078204646408113125a0d3c7a843c182d63b6c2ce85af0c4e2fe425c85730cf22c141e081a5225658bc2198819259a0f34376c16d196d0f06237813f07ea0d3c7fe42038faa08c20b5c20302d608f461483c1095b2ca463e8b02878346d4101816b047a30541e087ab250e05b42228b88878305ac101823d182a0f0461081a907b219e43138445069e56745c49199189205b431095ab250e01f461f86ed0f3e59721e0c20302d608f41e0939f124605b432088bf11824a1c8e8890b0f564bec63796aa840730740b5823d185212e41018af688e71e8c03e43d7816249aa125c34f15d109063ea943a846f1ddc34d416b82d6092c1eb813f08e608dca288c56846f092c0b583d7027e11cc1209451167635ac222823688e74bdc5df43d7a656111433b964b23ce2dec3da8b948497092c09f83d708e612b42abc62503e25a1c22387ab2e9a49a2256c03b182911ce1eb824b174631f45b743d7849604fc1eb87ab0aae4a1a1ebc241049605ac1eb4237827e08dc90488bf0c823fca1ebc13f07ae18943ef894f118a111412d43d7827e2f5c57a8675019a0d3c222961f08e5096e8a290f48497092c0b5824104b605b499483d907ca4bb456a8ae684b719e4943809d0f461e7c99483bf27365bea09fc3d9027d092e99483d907ca30745b0423788ee451409f42318c121f4ca03420387b24ca20b5c46f085611bc11b824b02d6128c648416b88de08dc1258627136219e4a5785ab040605ac12d8c930cf2189c34385bf2a220a7c34b9249040206b4118425b84e209ac1258627136219e4a5785ab0b521a1c2df832d022e324ca88829f0d2e492410081ad140905ae33c8627295e26c434385bf08de56ac943809d055a12b403b96670fa605ac613896522664174033947701c610c2101c20302da11146504203adf611bc1fa8203046e4a1c3d58b791216096cbbf8bb307ae33c212dc46f08d908de2378627136219e4a5785ab048208dca838be9046e541c0b6925d03fe16a42379519194e273a11bc24108de189c4d88679295e16ac11b846304b64c5211bc1ff048211bc31389b10cf252bc2d585a92a3208dc0b68ca7139e112c14f49cf8bb6455c20f84310626273a653c43319435bec65b4237adf6546410181ff0c4e19e4a5789b10d0e56ac94382ad228212b43d580772cce59f40b58f79004e4174033823708665ba45bcd6b10fbe18845e8420388de080c2518b791922092a5bcc46f0c4e26c433c94af0b56080ca83824116f22fa6231894926292de62378627136219e4a5785ab04062de4a8345ab82f6197c0ff85ab04952de60ff82412a32189c2d486790d0e16fc5bc843308960a7c0c396670bb6455c9c4841f0a961dbc2584b79adf6586a101c2032df64ca2101c6790c4e52bc4d88203048207fc231931502f6096e12d894984d6112c4a4811084b719e434395ab250e) (ReplayFast.packedGroup 6 0x92c0ff8445068e11d445e921d103a190431a81cd164e263c4c68b3112e6503c5a9898902f6188c22040198032015a115c09f020e299a0efc0f9166253a459c4019803203e40ef844509721c4411c822b195232f41ec940f2bc633744b7862b118a273450b422b8472069491480f9088a1a2c1d383bf07b20f8c50a8a39147a33f46898c7312b207dc3f795e30c4202544e696d11a4a259c4b685f302da249c2dd867125c6474496f917f051a240c1078d29080a100c2e686150a0e030c17283590932346c3be84652cd208aca1143a7847203e422281a50f0a25a448583a707da02544e6948b2da21844315816d0fc61c4c1718273031e07ec11781070a124ba44f983ca8a1303e44f987f0874f03e422282390f0a25bc462847525b2259c96f81a524521a2c2d18c73140227f4641940f03ee1fbc4e58c9b080a32642df862b0d5225641948327074e183c25d8c590a0e142464a80e309c91e16af1882112e61ddc5238d6e8e2303e459391671671006607c81df088a12e423784670f0a03e411c93b303de05e4a76836d00321c420bcccb319524e7465e401981f2092c0d28239046a041c04f8103276607bca76922908de20b400c87ef2bc6259c96f840505ca05e451c80272c0e1db4b5b4179834a08e411a8107013e03e423791ed281e29840bc471188de03e412583f321e6035c1a590e283bf12e407c81df07862c54593844507b2109438847b792b218e689b863883bf03e412581ff097206940ef87b7141e28446548b15281e08e4914809511ba18e466e47b7897210943db41df89721edc237842503bd1ede07c824b088a1c4623b9329117a2d6c90e886112e636b234cc34f13aa5864b8b44b981f21a641ec8ca914b233f421280f9097234a234cc0f925ee168c34c8445197a33f423b92092b3a0d3c38846998d32168a388d40f117e190431a8d6f1ae64744b8b92fb0eda1a040618ea51ad11c26315868117751a6622287f503fe03e490484770c8222f445f921d23a2208497d8777084a3354ace86832686336231cceb32e7d188e0658638829b03a433f94b282834ddc0c187328033069491480f91a5e10f467e8a7b14fa092c237940f1ae618ac4ac8eb3170e0fcc0b6818303ae009c46e810303de053406180e31ad219d4107886923a2238445f8475003253e40a041798d5205e20a0cd691ade358c0a08a9284970f641e68cee80af03e423786230496015c127964d16da2d7c95d891b118a19ce22292be80af03e402b84450ce6269cbab8bbc8ce7188c07c8b8f260a2e1202bc24b01f20fec02b9315020e19cc3ee8bdb0cf7111453b46738c4603e43ee8b8e80af111402b89a7088a092c07c89e9068e11d445e921d104220744b987770c822f6c5e6810719162f5202bc4450c4603e45c7899d13322e0c02b86730c3a4aec45687112d563144366890f25ba4874410881d0ef61dfc1a9c32f0fd62492125c3532576246c462824b0c4619ec5718ae5088e4afa33dd2bb1236231438492bb121e467c33d4353849603e43118b8f15e62db4065835303e2111cb8b97010c6a48c2125c6230d3219ac95d9265123623141258b8515d61c2622297008497092c34cc0f908de094c3118b8f15e6032c1a987b7177a2c144f48bb1240e18d4220467b8c465df45af46238c4619ec3359265088a22b45ca467b8c4603e45de91671741188e07c846f0cf6093c311869900fe1114981842516dd1a66311867b2576243c22288ad16c25b8457346238cf603e45b6815b0c4519ee33d86990e124c5408387dda576243c90e844512e622b45ce47098cf64aec48d88c5088a5bec23b46998cf6092e07c846f04a62c1422292bb12362314335824a8cf703e4222867b0d324c540838bdb12e625bc462914517411a6607c89e9176249cc311467b81f211bc1298af3160a27a4b148623884a2f8a2e8c0e32e31092e30e876508ee0f3412545a381f2458a2cfc1bb16c50d5643e9758848f19c433a8242839b0d4c259413f8ce219ea07cc82506aa091c0ad846f027e5e0c22380f902de33245d1413f848e056c1aa8b29069e091c22381f10ba219c40ad86990b46167c1098355027e5bdc0e180f103925b843178d2310fe2134434859d12de07344108d1d0eee142c645948507c1168e123815b06aa168c59445d181f226248da82468b475b24123459f848e111c0ad80f908de168cbc1859e8b47091c0ad81f10b464c9c59945a3a57a091a2cfc16f19924af45d945678c2e1ecc28c42478e121f74123862f0ace0d542da869d182a193422282472aea0d5407c81a50b3e08bc2e891651a4e33fc69185a31a391746077859f06aa03e4222957519e2349c6918d1d079a185c3c085d10a12188c3898c591a2a12ec04b94d68fbb0d542b387090fba305411e9165035218bc1aa80f910ee0efc0f3816d2532296467f4877a5ee33fa3eec7090ace0d5460a862f047a2fe40d2844510ee4bdc23b92090fba22fc3208b3b1fe635aa43bc3bf079a079c59989471a911f769ca846f113618bc11e8bf90fba185c22280f908ee32dc90488bd117e23040b68641243a474448581e512e620843ef805d0eee172443b859d0d3a192477a956b26be0a647f0840906763fc243bcb5525f636823eec35501f2349a384c44501f205bc2b38355174605dc1f28cb68acf23fc3ee82470c5e)))) (q (q (ReplayFast.packedGroup 6 0x444b93806500ce01741f9860f03ca0b74b3e967f09cd03e600c8bb5172e47b45d340df8032583c0638d931a1602ac69e40c78cee479a055c3c7281d018641580610156037cbae8103047a5d7c00c8c292c1e1f2c06384091ff20ca41919037279e3fa2030c82b0156018406fc019183230e401d8c0880c300646519395086601846728b2d1a6a34f433a87b501bd01869ca8433047a069457f8ca303fe18bc00c80fd01f20efc1e381e71a1605b4b9580611a0d03f600c8b470f3e2c7207cd395086608f40d28aff194607fc00c80c700c2583c3e5840901f23fe430b940f06524b6c68540f9848e00641218d9301bf2b4cb2540618b7e103403040c7847a069457f9395194607fc6fd840d00c2583cad140618d0e18bc88786791db658bc330859d0176018428a40ab80322f2c5cb8ba7007719dc3da845723cd006600c92050075015e3ea826e8077037c00c80f900ae00ec609405780ae02ac0638019036a03e42379315160a094c08380fd02de04fc3dd8ca90cf6348207ec05701564c5407c846f003206d458282530206168c3fa846303fe5d0c07f822b018e1a2c4f280bf083e0d9c013813b028606c407e80c7003203e41a3803b195103f634085bf00320f9423e88c11216584c38988130f3603f4257970680af02ac1fd805681fb1a2c24040c7818e037e5fd8018818f168c21280ab888a006407c9451196a33f202bc0ab0536006407c80c7003218941f2819b124610f445e88c102e208b496e890b24ee05cc1cd8057275257a40e286cd09ae2a92055c01907ca49b400c80f90156031e01d8cee81570f940cd8923087a22f445b92dd1c6a31ca02bc3cd0fc500ce04381ec8033067c0f880df018e02ac01992bb12262354488917f23a2243c8cf866b0c3a006402b80f908de110c07e82190ff617bc07781c9012a056cb8587c92496030c0b6815128ee5b4c0be81c282b7015c06381c9012a00cc95d890f233e067c22187fb01de07c407e80df01560fb40ad891123a233e45a4824a8393067c0f880332576243c8cf81c901be056c9b58b1a838716840e1419f81be056c01992bb121e487400c95e3180d031e0ad8033033e031c2ee936b18cd031e063819e84b75b2c0a8419f833e056c019801904b64cc45f3425b87b20d2c019861d003258dc5f5419f80664aec48d88c5118600640cf8ec317cd092e2d0891902a253549f241c39a1e345c5be8d1e82b700cc41e815a833f19ac30e84430ec905f61f6862b14ba3a420adc01901be056c01992bb12362314339842517e9056e00c80df182a261c01940dfaa4a00ca055c0332576243c05584472eee4bfc19a927e818f20dc01940ab80664aec48d88c5003231dc906403381be03e401983d9015605f467e40ab80ae00cc1ec80df088e07c407c80ab1952070c1a38bcd1a421fcc92d8cc51a3502ae21280aa8067015c01980de8157056c07c8d2907b2031a019c0c7088e07c407c920908ee588c65b85cb0c6a1fb43f588bd117e17a40ce819f02da1eacbbb92ff23a22c7c37a820d0d9a00cc05592d7049610fc51d8a372791092e5668ad12791031e223815b03e203e456d8adf1a5210fcb108b890b9636bc2f4816d0f5618ac06392611b4d037e07c80191826037c02b824b07da03e400c844508de0f64a078c4b0c56096c12886ed1d21096e37689ec849703e400c844517e2092c07c801917e2304c07c8019088a191c62783e300ae037c0d489df13ba503c1c98c4b117a23042df862b106a487448589730ec2311c61e8bd3175d037e07c8019088a307c2d183cd13be277402b8c1323da503c6158c4b0c561a042128c01068e0e9c23a8c47117a22fc90e91d12436190431a84b31602037c621881126fe54f2125cc2b2bc6470496c421187da4f54b6941df881e1bc200cc05700324aec48d88c5121e4874335926503be0f64108844512e6208467c877707fe275458d421183be0f6410892bb123623141e18a53088a19cc9818b0f084a2ca20efd2bb12362314487921d0cd649940ef9525088a25cc23d882119f20d3c3bb83ff1635077e30e92bb1226242c3f1821112362314487921d0786118c12583ed2a4a077c4bb897b088a19cc9818821103a2c3c12d87eb0eda36fc884424baa4a111495d891b118a11ecbb9834b160d084695d890f243a19ac93282112a4a338c42c88212eea25cc3bb8b1b07fe33e2108d2bb1236231410883d9079a11143399303193e1094678421184224aec489890b0c3a1f7c3f186cd12362314487921d25ba19ac93288612ebe10cc456847b1042207437a87ed0fd61e046758a2f14624ada108d2bb1226242c30e87df0fc61b3448d88c5121e487496e866b24ca077c22288ad08f6208440e897712f62c6437a87ed06a5077e2229772839b173c6a9401980ae00640e681df088a0f0c11c80f9068e5d5c10883d919f9084623a91c10f09077e1a382f701f211141e59757167208441e741cd834a11bc22281cd08ce077c11c9229045608d4081810701f2092c17241df839a03e422281df0196296434c8d2f0c6a5d221e5c1ff088a03e4b5f847911da22f445f921d23a2208440e87770c8218d43f2970d14ca2d3c5ad8a8f16a507360ff80f9088a069412581cd047248a4430822b11ba0b9617283a7868e2022172c0f9049611bc6908ac7281e1edc6d441cd81f2) (q (ReplayFast.packedGroup 6 0x6443c801900e202740228825186e066c00c81c907be00640ba815b1b0e10946ae8675154e4c320adc01901c6241c6c684251aba056c6bf84a30b4d056e00c819f09ca1fbc312850708a21e04987815b287249dc26f81bc83370064022809d104a066c0e4ccbb1b21066e022809d104a006461b8071033607241df81e5003206d41298b051aba07dc5a281d91556361a0ecc0191afe05d40ec41e5803201c40cd81c9077e06d41298b051aba2d140ba8075037a58e442e41c982ea0f7c34081b504a63ddc408826b039218a492984a300322d146c3926b2e2907260da825300322d146bf930107ed066e00c8d3b23da10946ae40c9a4925042063d27703910276022809d105603246098489033632a40f2842119fa07dc2308d290fce19dc51c8a3d018e08fc84a927d231203bc690808d08a217443b88d1a818f33f46948461164e06d415381f708a24c4406389670f56474496f939925f657440b68d1b06b2238a0cdcd2919de1f9c654842119fa07dc226936d12ce4b7c202936d12d222c4226819b07a60e6c191957c83cb118424582088313114422b8d2e8193011404e882b0192500462740c9819250040d08b5b1976060411f8add15c210846bb85cf0fde354c230927d067248dc6d6808f08a2367499b8b9f1b4d03260ba940103420f7c65d81810192367431481d91b4e0334103886910da238493b93bf031206f438985ef00de524c6d680f52d85076692e84a30ede169445787ab0a9624ec0618cac819332ec1ef862515be2b6c0ba8075037a217442f8863108248748e89193129e4cbc10387df0fc6206c06180c9019a1ebc3dc87130e2a1ddc6d3867f0ede3a943cd8dad0ae612f43bc84a109c5072622b815a83872ccc8f68b3a833f12ec25e82871b1904ce93b9452813b011400c8133013a3654a008d088267006460494011871027600c8071036a067c04e816f2c1e26d48bf894508325074685409d83920064685809d19e658e4b4f409d8032412c58e8d0b0cf2189c0da94af136206c40ff9315160a118c07781c3013a05b44a485ab2c3a340c13b86fb019a217c427896729064ff447e8c690eee0ccc099869b0b061ca468041c9a8020f7c0ba842b0032412c5a386790c4e06d4a5789b1036207fc98a8b0508c6070c04e89490b5616746c480cd040e21b493b93bf037a1c4c037807523fe36020e1c6790d0e1f4c3fb8c02833f06d400c83f5033e05bc0c5960f0f9605dc4da8fb711e2256c486968c833f189c33c8019033e342c67287e708ae207439e8968833f00640cf94011a79067e0ba84570e7a056e43689691b650116022882702b505e665e81f702f1056e0ad8045104a00640388d09186e10946ae81f7033e0ed46c8419f8032342421280191aba47b469d87ef03ee1144988896712d225ac8e892df121623948a883590d0218ac2df81a50d16006454e8a99033e58bc0e18d7f1d1e4eb45f28d870cea07146c681710ee22d140778c62838b1664118964e838718ac0d28a9d15321d8464783ed139a4ebc7488b45010e060c2ad8027258e36320cfc62b0b7e06943458019153a2a6411c8b4525f6361c28e8be51afe156c3b08d8d191e55a42c98bd307da24b41188223076d05c63c0857901ea536a0adc045104a00644138bc881af47b4596407da622488495a40458032011403881a10cee01f45c78c012bba069411d8cbd03ee05e423083eb24720824a769237046a3b640cf407d808a00642d840618c5606a403e925f0fa61e8c1db405f8032357c68591ed1a79011602f806101ae056c0b880451826313c47d879e808b0fac0d4823b08c248e4352923729da3b6410482352d220a2c0b986c30ab25c9c05b953f03b259a40268ed705c60bd4022419f87d61a940d4817303021b0c52d856682e718acae2972682e300646ca8d0900ce35720adcbbd17c6019c5d040d781ae108400c8d951a1230dc98a80ef00320f0c5a281ff0cee2a7454c87b50f3e331c8dc8d9112aa257c607921d10a64ff4490877706663634479810b0212361c01380cd030a04cc2b985831afe596402940d7803210845e4406180c220ac21540618032035c8b2806110563022030c82b0032459461c867713a2274c0d4862f0d0e1ed43cf91b912aa257c90e887110a623d49fe8921256a1ddc1a28333186630d45b8859d0b7e19e457e80f918620334103812f026605b403785832b56149c0308c2e81f316fc28e817b0b22197c15540d78032035c5cb8e9516c1035e415801916ce5dec98a81ff03622bb40778019179619dc4d586870f6a1e7c66391b9178e25544af85bf0cf2189c90e887110a64ff4490877706662f14479859d17860334103812f026605b403785832b56149c5e080618fa613ac8ff405f80be018407c815b01ae354c67780671a5d035e2e7803b182619dc67e931112ce47f48dc885925be57444b4890b23a20694a61862b01ae05c459340d7836e239c689943701ad05c6a61862b19fa05c41df83ef2df20d34abe417184760694a2181e682b72ae45d840f980c2017c07c95dd1826050e627813f8076307a07ccbb117c600ec5d0406180be00646ca8d3b003200ec684405f80c220ac02f406788a21e7a02fc01901f2017c60c8c2323da302202fc4672bfa017c317823d0c9a1a740fe8659034a1a1c651910f0b6a16bc2ce87992e8a) (ReplayFast.packedGroup 6 0x257c438874f0cea14b4b9a820709320adc0b6857309a6515c31486490bbd03de1168ba100a6011407b8af3046e209c5f140f7845a2db41168af301ee2f8c413805281ef0114065822d1742014c3da890d12be23d495a81810f6a24344af887112aa238433b89b9137a0834103949503de18fc0b68bbd2a0e2f3c31085b9176205ec98a8bdb01de5d9a029c22d008a00645e48d09025e361c029810b186e07c400c80d5076a5c346c8886910de5024a1588951a763574607921d233e2a5c54c8a9b08b620042be82192d1e207407780fb01ee0cfc6c6819d0eee0cd43bf877b0fd60c342d087a10e9a00a49e4410b8032361c06a8239034a006468482e51b223acc1554053808a08b400c812f1b0e03546848bc905ee03a40298251085210c440a88131022091c95384852d8e3642029c045025e08b400c80531b2200646848a5f1b0d014e153822d00322f240d28b45025e361c54e8a99008a18ac34080bb03fe014c9d9822f2c5e2c1421981711b1a08740c195f9259902ee17b842880a700641168045179204bc15380bb00a634ea05dc0191b0e1fd434581ff13ca4c5405d8c0f106a1a0431585bf034a00645a28a9d15320aa41a4860f0be21f546c6851102161b1c01381850779014e3fa868b03fe279400c8d09078e0e4417b862b11321a040748b451b0e19d405f83490be236340cf8c8f03b2074c137925f0bbe014c3d584991afe160c3108503129a4a82137c62b03a6076ca9c92cc83b3204c119419f8536099c1f99056825f08b400c81d9186e09bc03f822d0032076461b81f11a1204bc6c88875033e21a2097c22d00322f2402281d9186e2d1407e8d3b035209bc078c62b01965b841a480f1109a21a409796a1040d09be0ec822d04a2006461b81f1054e34245e48045076a364416e8019153214742df81f10d062a743fa826f0697165428592a518c109be6c6845b1c7a15f20ecc22d003234245e4804503b236441378019015634ec58282dc85cb05fc3388019256a02ac47b8d3b10e62c1410781f71ab909be00c8d091b2208e436a8b4483b308b400c8bc9008a147413781d90557006454e8a9905ba069466d41d984de0114116801917920a9c17b862b0a3a0694155889903b109be022822d00322f2413782a685bb5d5c6ae426f803208e45a280cb05ee3bfc6bf85bf003210a440895db25ae142c0b68d8d04de081a155c68b029a4f5c9f842a7845a20b2137c26f10d108b6415822c84ef05fc2b3426f91c2156a125cf1106fe3ce2123cef31e0a0b3c1bf840f1df109060cd820c81fb07c4a0480fd10d218d4b59423d82ca54fa11bc7b52ec20f02116c1b70089079600c80cb01aa2cfa0ecc2f70852204c89584090a5506de412817985ee10c209ec0db12b2068c0d3875a8193575404a89e31d8e162a030c51d17c1017e11d81a525cd011603080c910560f4402293b700bd0186022806100bd0326022805f019200640308d08819300649db8061104a342a030c1750c4a0f7c450405f8192017c022813d19522e3c0308cbd02f2591c0d4896712d245fc48592b5030218aca398b150296239c6688761014d018665481b700c2052c668862103b2575431581810846330c0d041d98c42029cba581cd904e0682030c1b707d632a40f88b15076a06042118ca903421ed4486806112be19fc43892fb19a906de6548cb308b21e7c21181a0827b032402f8045027a06040ec843f19fa114c94883d0827b032402f804503b2079409e83eb039904f60f281cd036e33f421384532c8e259c96f91fd23a20e442e3813d1a5106de41381b683fb5a449928294836f073431581fd048a06dcaea8e9102da08b4a15894b128608c66ce8761193908b66bb8c8301be358a0fec1f103fa114cb23879f12da0d545ad41fd967235dc33b87e70f6a200c030895f0cfe21c497d8d68839b109cb3881c90f3e07320f2cbbd08a62e843cf842717c5076621080c8838b18ac0e241c995b234a20e2c47324bd067e00c96e116890326022805f003201c40cf8d09038a07246ae969b123a2e4406486751b0e241c7f141c9884a067a0e2c045033e00645a281c528e635720e2c01913ed067e00c8d0902b6365202fc82500bd03f622c92748193591c4b4890b12ce47440f893230586492c1bc893a813b16fc1eb405f808a20ac00c805f172e006468581f12f060ecc58e405f803201c402f809d02b65e0c5a380c928e6357a064c01903e25e0c5a380c91b12066c97d40c9803207c4bc18b47076a364c6078a9f154206a428e80fd0f561a5c943816d01920f84061820703375b8443440c98a1e0324120802681fb006455081f12f062d1c1da8d93153e14742d4876f17be36043178bf90c42116cb709759128621fc3ed896f0e2608dc410409b838a1f4c391809a81f3102c20883b680c319dc3cf87b508662434030895f02da48aa06fc6212e95027600c815b1795026e254918a80bf026c06f805e8137026c04e40df90521e7a04dc3bf00320fd41f9809b03361164bc180fc813718bc0f8801901362a8454f8d3d08b218649f780df1b121ddc3c080f91b1d026e0f8801927221ed49c9890d0bd218844aa8d33233e026c9ab95391a6d066e5d397831659027604e8019078e34f40adc45b0f3d027604e801908b6438c3cf8d3d1882198a04ec21308d9011604e8827013a))) (q (ReplayFast.packedGroup 6 0x16a44c082a98f1215a2153c68d00750a7e2298b3484ef40c4805812d1d4509be3378518848304940958e82846f04a477042318cde51e2117c6ab0d6a1dd2116d149049d08a60b3836c843b00fc072820f04d6541a10cc0191531083e00a947483bb003c1b641d9827601941149682839f1c348d341c985ee0bc20e0c7550d421d620dbc14529bd06d602487cd030e21ea0d3c2f701c9016602c807a83471934a25419f85220a4c00a959e833b07740e7860e831b19fc0c6410f92ca0ee2031c0b9021e018c589407b805601ea031c063021d066e374943c8313116c61741719a760a14647415b8132527439494fe827f10ec57d412f819603545a841179ff2402c17d8f0481ef210c36e82f90ded014e0168f7a808b011c02097188077011400c805300761cd443c403b808a0bdc21784310916045c5828053007603dc609819703e23b446944117808a014c01d80f719de0bdc218848b0906122433240f785ee32ba029c04500a61cd4029848900760f7c029848b008a0bdc21780f70076014c415845d202a0bdc2178b052802116c62740f7808a014c39a80f681f70c2477d40f78076014c415817507be03dca0086251aa644c462740f7808a0bdc217805300760f7c0ba81b509161224a728ffd1eee201c0c38fcb008e0c1477d40538076011402981b705ee10a42188175036a006431283df1976364407b8c37049e1b4403f80cb168903de3408019153a2a643fa82f70d162c1498a846303fe094c07f81030276279405f841f06b20d9c1c680270f5654a4409852a80a7011401d8053003234ec063c175018e0702029c2f70862204c40881b507ea0f7c33e868708521fd465d816f0b7e189c629805280bf0c143b14053a4be494c14f816313ca150405f823280770114116803b033e014c116803b17425774022873501ee34a433b805f01f6575455d862b02da159c0c040fb807608b402f805317425774022873501ee052c689862107d634a43f38677182607c412282f718e623a438c8ed32dc63a4407d816d025e346a07bc03b045a072460940dfaf3a09e402681ec8077014c01d804505ee032639a842e8077014c413805300be00ec03c845d045a011417b80c907d603dc0f880df022e23a4aea8abb0c5620c4b3440df898e037c0c0817f0ace26dc6d340df829606a41f582450c563a44473816d01bd04bea9e92ef298d037e06f953d10da21cc4858961033608c206fcda71b2e037c64a4117845a014c02f803b00f2032407b81f1048a011407d81810f9616b4498811701865cba08bc17f0ce25b342b384c5281e55e464e40fb88ba0fac35281a9048a01e42df862b1e9204f474889590cfe239c28785ad0d0a15240a987930bb602e434b8a71143e0f2431d8e25107103de0a58c4f187a1884661974b0302087c5f840c980a6017c01d8079045a2f8c0ad8b6c80f308fc582403b845a014c02f803b025e0604315804505ee01e413e83ef027d01e60298489008a014c02f822d0076577403c812f030203dc08b8483048a0bdc2d980c9141a062422d80fb0c9619340b84189862a02cc04580ea82e30bdc380841f06e2050e357979281f718ac17b9389259a0c5438084ad096a1212064c62b05ee050c22c8d531a82032407d414394e23cf4787840f06ee3cda09fcabb0b16239c42b81a72c8903de116805300be00ecaee8079025e060402282f70cfe042c2418489025e06047a4813f048a04f407b413f94c2170456e412f8ce205fc05585671aa5045e11680530076577403c804501aa045c6d385c11a8d045e116805300be00ecaee8079008a0bdc33f810b0186120c07bcf490a3a19fc2df95dd048a16b4b8c8153010603da07ec1a312b103ee06f8c7a81ef116c5388261082e02e41a5811680f308b40a1403b97c600ec5d8405f80a6209c07b8053045a0114097805f0c4601e407d819d16b503ee3f381f102e22c9c5a7879f298e11644db895f1662060443883eb1d2205b4a9e4079845a011407b805300f203f462740798fce08b402f84c7008a188c17b80e9025e03dc02980fb01fa304c03c8b0081fb0bdc65c407987d60bdc62187b50e9e531c03c895f07ba21c447a8bf1256a522c0c08c3d1d22160c0b682b72a7903ee3f3822d008a017c31182f701d203dc02980fd01f62c0207ec053045a0114aee8189033d03ee17b8c131886307c3da874f298e0f1c4ae889500f20fbc5f8826706a20c3a03ccf43095a3d0202fc22d00f22c9c5ad879f08b6017a078c26707ba0e3a02fc0f700a608b403c8b2716b61ed4486895f11ea4ad40c0862b131e2634580805f027d01e609780f700a608b402280791a5203ec62781f101fa0ed46a98181035203c207dd5dd2eae35da03cc045025e03dc07d8053045a011403c8c132bba067ebab8cfc80f319dc0228053045a04fc03c8277030101e61f580cb0c563d24748816d033e0fac3cf87b5086601e4352805f1855067e1f58e9102da19dc06595dd0f6a24344aa895f243a21c410781ef27fa1ddc4ee892111e6311a09fc22d027e0626029822d2bba06243cf419d898e07c4120419b8f6a24320b8c1f10fce5cd411b8d1a825f122c029410b8c564a9c7f6848481f7066c1e040f780a6209c11680f717aa2e84029804517c62bcc3f394c712be237c21c8bdb11ea255490e80cb27fa4ad43bb8181298e) (q (ReplayFast.packedGroup 6 0x344a4b80d281a3034425c83910b8e298a069d1ed1765034603380c598aa0602047c17f2799019e98c8b948013034c0478067003203fc30f928b121e2444489921d23a2242c93b810302be05d4a298a4b149e34ac246927b277e1f7c0ca81990d9a1ebc2128071265e081c40d80c501a20022081c06701fe023c00c8a25144204060408ce481ff034c047806700322e5c5d391ed176a07fc3fa80ff050e2f0c22b92bb121e244490e91d1103a1094320970d00e103fe0338019172e023c5d38bc5003219ac3c08457197e155441089691216187405592a1097a2f1a069c08f00ce19ac00c80ff0202040c30f928b121e2444489921d24ee514c69e82490fce034cb4b8d3681a705d48e8801928a634f410380c3123e07cc0fa87bd0f62330c69c91fd0fce20145268a4f149629440ff81070b4205ec69a80d30e96054403792ad032606645bb84c482070404033808f00322e9c0dd8bca8203019c047868d003206ba07fc01901fe040430f928b02be244c0998d2a820300645d391ed176903fe00c8b9719ca56a4679408f80ce1a2c04780ff03fe4c542318b0501de041c09d810102061fd494589131216244445491d1121e2384115946302de279428387810aba17bca37422b8fea05d400c838f25d2362c4f2842500e202fc20f820710260d642ba838a820719ac00c810308f21e04336857b11ae36246c094632c8254bc0b741038032235c6c74101a51624448bf890f243a238400c8d050f0258d423c857b1a0634042db8d0b07b61264251853f02dd03fe047928b12224744487921d11c206c4033866b003203fc0af817528c651bcb208d5b0bde1eac08181011ab1040e08385a102061ddca8484331b65040e33584c482031e04861934b1aaa49746ab400980121dec3bf91d881ff019c047928b121e487400c931119e5023e033866b00322e5c4d589ad011e4c5458280ef01fe040c083813b178a1e0423c866d178615ec5e0931717960f6c25384a3004e062c1b39140811f006403393191769019e11f80670202023c947819328dd023e047882709750406033808f047e03cc413928b121e487430f80d927fa33c45218a3f010103663c08d23274633aa047d28b1222474411f866b247207bc951823f00f203cc413928b121e48740478921262233fa047c66b16ae33e2033c0d9047e03cc1158067011e08fc22f80f3104e19ac080845704621e0465f85551042259c8fe88ab137e2f5c2648bd0846306ec5ee410193462ecc5d691890aaa1f9c5d489e7095d023e413808f174a06ec5df40f38b4203cc30581ab020103ce0839229138d023e04787810cd611443f78823104212bc5d9896712da03cc8fe9251030248f4ab287ab056d023e5d691ed1771019e11580d924fa01e44138067011e2efca9d840d239d023e11f8461246e209c33587ef08a255cc4b3896d22fe47f49289565034608c4314808f295e0ce2118d29f17a1068e335868d03021f84250858c80cf2f740338bb881b3267c4d0823f0cd6068c5c980d908be0fc48c48b9d197e15545cd89e71731036633581a31726209c5d1845711fa259c8fe87e7133e268411f8b95237207dc39087ab1702370c118857303020f4c5ce81070862021406c8f79138d0f4e5c9866b197e15545cd82b7a4ba0f4a0d1c82717461f9c11f8079212a49f491c8b9501de2e742289573056e259c5cd92df034611045c042878d060a1c2fe8c60898b082c99781ef2796207a25ec7ab213512ee945891324ee187ca29815f11ae34c21e9cb99175247b45db40738456261201ec4b90c3e19ac9458913121649dc97a8c8516760d341f38917290601cc1e987df1aca00f422c8d6a897319ac5ab8bbe87a71a3cab083d2896708c40c044af975a179c5d544a992225a8a1e9c5852abd0f3633483d2853f18ac1e6413f827e0a7a250c5c72935022624b808888ef25fc23b446586121192246d6fb2681012e184804a876706041d9419b8a86066a240d6ef0d4d02a6054818688fb316c52b4081ab5202021d4c6ad165d084610883a888f72124acb4129825229ba044c51d011111e6333891488ef14745f24475855e2a92239c041135111be3fc914e88db0e143ab446594da18da15fc2391395089e14d8226806f149401b428385060afa22cd52f0301114e285858f22d2506c99c4447805a408a0dfc5bb02ee14fc47c84d5037d110e2858595114a53bc3ad44418fde594a21fcd650aaa35c221ec90f122248748e8976d103910ee14a81e283471dbc07185ad034510e600c8a9c886316842b2442da8ce2d92213c18108331f9caad440da3de2482205c2a71059101617b842c8807006461b4339847e0ce21ffd16f26a10fdeb998cca87cb184cac543e3850a30621f0c5870b0a35e21ebcab10a6d0856109821487a7444cb5143d1805a1fa44698325204506e6b5188650b0e01d448988d524ee06e20f2c1e500e10f3e98a848c879b07448ac43cb803230e21dec56718290ed69888bb48767006461a43a780322cd21cdc01915f90e4e00c8b3c871b5a341c6438f87be34121c6cba3078e2eca1aac07f16cd0d4e5da936d174d0d4668183c71a690b7616e820c869f07c4611433fa086404c1c48fc8861f3a644ec8efa861b26243dd8b1c853f0a7c57e42e5817e198216ed40910d104fe223813e856f07dc22887708557) (ReplayFast.packedGroup 6 0x1d8463f80d300d6355c066806d0f561f143e192a11a562f4ca6786c70a2227940f788b880db18ac96b876902da1264a0c406b8c561a042df81a50d16147428595690ed6164cab5854d0cb6508c0a680dd03f6009ca9a8087099601ac0364103a63200f400c866b267e24448bf8d5b01e74ad467940d3a63200f400c866b0261019e98c803d003229a4004866b166a01d4033823901e604c204dc0f51ab101d600481370136218403a409b807a00644c48b1d061a486203ac00900ea18c401e83c3142a0fcc108868b0012069450a83c3012e07fc46e93770c6200f41f9809b04721c9c0ad4075807a00640698989163a03c403a40d3807a002400c975d2ebe0f0c07784330206034c3198d01015634ca09bd319007a0024335801914d60e9c6ad8cf3281e0efc50a82bf026104d65a08555072504ce0ff81a5047248a41e1895911ba18e2081c03d001226241e18102826335542aa8d58822319ac4a8410981ea362a081c0191a72024465f8d8a81eb03d42bf40898c6211dc2d2867f09464974044854922ae3cac0a64101807a4e1a07fc713114d03c691a92a881b34ddc0338a2302da025c11c94a129e649742e889f50e261eac03887db293e03c2033d3770306025c50a95af034a08e4759862b2452019a047c0191a6a02ac68140678d5205040478851074a019a069c0191a0a02ac69b409b859a14149378501009e5bba047c0270e661f42040c239120901d60bf9296807b209c047800901b20fbc069803d2bba08ec0d28075257624448bf809b256a060431580670c3a0efc040939326c6321204dd5dd0135023e413866b007a002406c81f7257624448e8820b02da244c485861d07de0efc06995dd0476069407f808f292e070c0c088b90c561f7c03387ab24c2325c9b18d4881ff19ac42c928481b3209c98c92bb1226242c48891d1121e487430e803d0012577411d81a50cd6026c04080ab078e4a840c084570c5620740f3864102da0b0c4e140d3807a0024aee823b01b20efc07993192576244c485861d104e020404d80d30fbe02ac22c8aae81b3002401e88272bba08ec50a80f32632034e3358081013606ec21f409b99fe216498140819a624c5c671407596562cec0dd8b1a80df002c00b80a880cf1a2c6da839900d100f6004823b247206942308235246e0fac352866b104e05cc0c0913512224744104823b034a118476c94ed07d61a94aee889f02da079c2ac81cb2cd1002601e809b091a019c04081750d1a002400c825307ea3ddc13582710316187c335928b02be3e4493d849f12262cb4695819300de01d448587e32bb234cc389951d0221026e01e868d0012094c00c806701022c149c381b102ea187c335928b02be244c59a890b07be518ca0e849f0fc605bc3d5806f00ea1c4c3408d5509564974a8e84331aae47146ac408180ce1a340048019007a094c3458aed0c3a4c5c95d8bcb121e2444489921d23a245fc48592b5178e16fc040848d07ea0d4c3ef87ab084a01c41ea80cb02da3bec1448896810300f400c868d00124aec487921d04a62c141da4067807a00645cb8a21144a040401e801900121a34129866b160a2d5c679403d904e034c04d803d0102019c945891123a205d41ea80d8810307fc033928b123621544899277122245fc004866b147e290c0408cf1262a03bc2bf8d23021203fc0c0818b0f9605dc29f9483093231d421081a101960d245138137114651b468a87290d9503fe5208a452516246c42a817b1a3a03342c283af02620d34037807518ea596c68a40d3813600f40ff80672516244c93b890b1222187c004866b165205d4a298b33262a03bca3183df283a06043f181bd0f561c4c03780d316a211e45aa951d1696160426e9419025e036621081a081a7264c4c8925d02f62d2c2aa8b548137019c46b809a81a31cc48d282e8813700f406881ff00ce4a2c488917f121e487430f93a301364ff450d930314e6484c3bb834501b20ebc0c088f319d1026e0ff80672516243c90e80090d1619ac0d8931501de15fca3481810b7e4ff43bb8a73075e05740698a2d1456345c68686292c9e086c9d6809a81a7034c47984a51451034e687950704e209ac08840d1807a019c46b81ff00ce4a2c488917f121e4874004897d12f2484c4908181164605ec5908ab108422c3a01ec0d10012019c069928b122649dc485891123a2187c07f817502be514c1ea8a8114fe34c40d08461036200f4a3183df283a0fa40c093bf037a1eac389806f00ea0b841718d65051609cc314925d2a7225046b58d7101de11e207fc66b16ae33fa069cb3b02be2ca2068c0670012034446b928b12362154487921d25ea24849818a7327fa33e43bb8345075e04d467b84a519e903463f393132516243c90e93111635019e41380d301a2019c0ff8009262e2bd45d9838d0156060430e92bb1226242c950891123a2243c90e92dd138226fc3358457103a20843208781058608c41cb817b065e0d0c56740d381a2034c95d891122fe068c03392bb138226fc0048af5262a03bc0ff866b0afe2f740bd8bd7075e0334487921d0cd622e421e86412ed1034e98b80d197464c0c0688457172503460048ae700ce07fc98a80ef17464aec487921d122247f43f389a1133e24845398b9d075e2e6c0bd84b280cf03440339317104e2efa068c82700ce))))) (q (q (q (ReplayFast.packedGroup 6 0x3fe0048b5d28ce2dfa07ac06703f103ce0478c4e81bb209c06e40f183ba458206ec42100ce00ea06cd2cb15f5034e089903e819b1abc1b840c5820a16142c08b4a818727fc95d40b5a746301204ec009013a187c004866b0d26244c485809d02ea3e44ba78c20813b167c5b7407386d25552036d1d10951019e039806d26d601cc0048c2d013a01cc67f8009185a07c40338d6b011e4aecade8913177e242c31580b511722cea05acaaf01a6359204ed2cb1a6101ce98c946700120272033c073171a019a050cfc906f23f2a039c00900e630b404ed317180d01ce004809d03ee019c047867f0cd64aec48891d112a608340d080c30ede3a94039409d8142027404740a180ce023c33f8009016a525c60581b916c101b600493191859019e047861d014218ac03380c503e24ac44878913233e242c0668b3b14fe223c6b28cff00da034eaea87611909033630e951f018b019c04780a10c5618740048afb185a301c06281bb182d0316aea974b17d5019e9b5808f0142187400480c51606305403389e1111e30fc31595d517e61c641ee930e818b023c050809d8c56187404e40a180124c6495d890f014203141af8c2c818b028498c946711ae002460340a1a6322efc004842c813b0fdc5a6945a811f209c0344089802e0282034c18118aa0604309866b00d21a4c4878009084e5b8460a407381ea3122034c82700d206042769219030201a420c8b2880d303144138181011201a489a89110c264b240478cf080d3209c0c08089226a24448e881f100e619ac0348245035210841f584c1041a05b40618abb289a23a45048a0b011e0682034d135122649dc488917f121e184c04e947f242614fc1f380690932540463a409d811e2e8a044c1810012209ca548009104e027420c8088813b209c90c89af0c2600243358b61182a052c3f38c0b077a3b4c0b6871915762f9a04dd33515d101f69d18b6280e701f40c08827226a2444039808fa3fa19ac957407da6d6209c03e8180811330540558c2080fb002434f807d182901d68f68af880e7315467f406da58234c2035c3851edd01a60cb81be80cf30548f68c2080130024345866b00ce07fc035863100da01a408087f50d02279428380732cde1614066891111b6026a039c00900ce01ac0368069023204040398e8f132a18c40d2803d0d1619ac00c8a8701ea360cb27859914ea080c64483f31a6a0d441a687be80e7109477f406980da16fc004806b0c62019c0d2803d0d16006408087f5132a1a047478c6b00ea145c039809d13062c7430e80891682593c2cc8a7504062c2413f806907e62cb440c8285207a3c5c85582670a4601c43b690ae811332fcb2b85770f02190c596407580ea01cc59f407588ee260c30e80d880e71a0463585bf0472025c9d8847c80db0024035863100ce00f400c806d00ea01cc2618089012259bc2c289131236242c42a859914ea3234047834d1a721874aaf80ff26c9022603580730986019c004807500da00f433580190c2644d4488891311b645fc48580890b0a03342cc8a75011e034c22b92330c8218f4a40852902fe17244358c6881a7006495a8ce4811f03342c28119001218c40d2868b262a118c0778c25075e374c7a293ad06561c2c78c4089a26a24448bf8075007a006495a8d0280e701b401e866b003201cc084407580da0464035806702021a0c03a876b084a114a03ac517012201ce0369135122245fc01e866b003203d495a8d0480db01ac004803d003201d400880231306063c9bb406b80ce07fc004803d0d1619ac00c806b011201cc315808f07c21a5448888db02021fd434089e50a0e01b4066809b8a5212644e485de80db01cc08086810012019c4ca806b0112023c00c803d07c201b433586951226242c48891d1121e48745438d030ec2322404d8d3508ae28cc40e409b8c5606945829315181e0fb414f8b252a6901b63358019007a0f8434a891312162444004862b0b7e07fc0d2868b150a2a0c6bc8101019a01b43fa87ab0f8a1f0c4f28d010a22187436392a117a634ca047c5bf0a16576c080407380ce002403581a5007a19ac00c83e50d2601cc9fd8433011e033421e408f807a019c04d8073262a023c1214073803200f4035809b07c2019c03981008137019c035808902021fd408c81ff0d06142c63085fd284e1dac2c984251d4a39642b5408980d619ac07a806b007a046400c80f10202019c004866b0d2a24448e881a51af6186c04493fb086628cc9194089807a01ce07784250cd600640388971132d01ae03381ff001200f4335801900d621840398983167a040403a817b0c362cfc58e85810d222444489890b01364c5459692a10f56022204dc66b007a00640048861167a186c0ff898302f62cfc2c0869112221fd434589e50d0218ac2df81a50ac6157c30780890f561f1455982031031022600c806d084a0792035c067001200f4335801900d62a2c54189830af65594bae890f01de2712035c067013e00f4004866b003201d4099813480cf4c6401e80090d1619ac00c8a690202019c08c933f122201ac0698d5b19e602246ab8585019a01b43d58ab307ba31fc53a809a81a74c6401e80190cd64cfc488917f01e501ae98c803d003219ac033933f1226242c48881190c3a29a40808a6b001206943458d550b0e040c2df862b19e6) (q (ReplayFast.packedGroup 6 0x1e403981a108ba01a40de86112cd20d9cb30866b021e06fc349867f122201b48e881750982081c06a8c4480af122c02b406d96de07c495d845b121e04044494057807a01141f4807300d2006cb39845d0d4a03740d080990f2e1e243c9810f166e0b8c16d808d051a06cc8d781ad2946499c2568aef08da3f2c1c38f6e808b122401e80dd034201a402282792a8209f402485f90bf6122c0364045807a01cc0348057003603740d0848b08ba1a9406e8fd1033201143cc87932ac62aa45068935119a009c207817b010901ce00d8073043e01a2039c01b007a01a406e81a107d6091406f845d033206a42df862b02de33346fc88cd02721e24351903e80c355040f2401b807a03740e6882700360024346824d011e117406e806107d2045407c406189120024346824d011e117401e80dd00ae018413e80bf2a8217e42fd806d94125e42030cfd10f26042a02bc00901fe31d200dc03d01ba073441380610916023c31583eb08ba0374a2c801b02ee06ba00dc08f07d63a440c2816d08ba18ac081948b0352015c01e8009116a1a9460780dd0036009c49a87970f120f2409780512bca0ae43d080c480c3023c245862b01ba09f41f5806101d2064a01ec4270ffa019c0528073007a0374036821f029901b605283e900e600f422e80dd00da053695d891123a2070ca33814d02ea2d7a052c073007a037405380a5254e09f4bce827911de5504aae929b0bca18ac024867f0346065c2448f3f09163ff41608e9880db06a445a806c829b519c5fa406d8c561ff40a6806d2a25053698b8ca502222c3a052c45d014a122406e8073014e05340d182a3091603740538fd11ffa1e34199901e829b03740d4862b048a0532052c48900e60374053868d036a4aec12681a3032a24447e88fcb1ffa47443cc82b30386406474c816d0b0a0294a838196836b01cc245862b035203740a6c1e700db05b403681c280e71ff40398066817f06d40744073807a01ca04cd6730d4a566428988cd126a105c2078aa3261659a405f82f110a202643569667062a2c5a07cc0f90217566428988cd082e103cb34814c81f31e5c3c487930ad20b6c171828d021501ce2458072813316fc33f80e1286101ce07c807307d211743fe80dd013204560dc845d022a0f420dcd2a7082a105c20781b92cd2178c135912d05e1045606e92a708ba0fa43cb9655063a1e243c98569001a010c1708157051a071c028867f022a06b204cc5bf0ffa0264acc8513119a105420b840f01664c2cb3482f1029a1ab4b33846f10a219fc9338b1681331a9433487fd0e921e5c3c487930ad20b6c171828b051a042c0468099235e06b425684b50366499c2f1861107fe332a0d9ca0b2bca054a0d6c6a50b7e19fc3b3875d079246340e7410b82160144207873b038e4c2cb3487752d76083a085c6a50b7e19fc3b3875d043a0f248c68a0b039622d207cc48b08ba01cc1f481a90c56575406e81e728b203e40858177858e19fc0f1840f00a103e60b680f9029f144c0bb88cc81f31d24b518ad7079901ce244848b08ba0374039827d04f2550449b966905e65e42039c07301f2117435280dd0332558c0d6814f119a103c05981e3118e25920d6c07301f2037422e81991552053c46681dd081e1f5421d414f8e92053a0ccc45d01ba144c5058797081e054c0bdc95703c505be3159459035216fc2078a0903c6181435140f988ba1ff406e867f03de3a14022c45d0b7e01142fa85f90bf659a407c8a0903ba104c0bd40458cfe16b422e86a50b7e03744d880450c0e18340d981ad02de1d6cb3391570962282a022c9b10cfe16b422e86a50b7e037445a8527008a061cb2f8165076e18143ea8abd0792063446681990f3507be2d686a50ffa06a43158eb3181e07ac06f8f49004e1d6c0a980b91415053e3f383cc80e70374346807301d207bc126845d01ba01442078199261659a40f1827d24e2144c3a487970f2615bc7e89317029d07be039848b01ba18ac13e80e90ffa064ea2c81a903ce117406e80510a26103c39d87972616078c3ba96bb2b0901ce245867f08ba1ff406e8061032617ec306827d02de599c03985272a2a09aca0982f1059d064e3fe845d116a018433f85bf0036064cb3481e3076e149c3ea82808327117445a86a5081e104c0c988cd03cb24dcbc8419381ba55041e48df90faa064a030c67f08ba1a942df80dd035218ac06f962f1e9222d40f280612a2a49720f2c45d035222d4a2c81e70d4a0374b3a963f1d6e18143ea81e328260f24167841d08360b920eec48b141223320e7c369116a107c0e5c6070961070e260932f26262fd20dfd529101d06f695381af0c9619340dc85e304d6201c89681651d7906e6b339661296e529420f41afa54e219a0d1c3dd2cd9066620781cf03c5065e5fe8ca512122e2a0cacae511ae2c3a0c9c0dd085e282407c88cd00a205ee29a8a0a82ef02cca094173889e473a087c009021e2e8a0b7d50f2a2206b41db415d8cfe12120add3a31835043e99a8c14804b003c0128165021d052e3358e6282832f8c5d992cb16dd03fe07f95bd17e504dea338cf0813b0f7ca71809c826b18ac8d595272ca21212099c009166104c60048bb0822733c4a438c1482132c0c9658b32820b01a46944103810e26ea00dc495092e027c00d85708203467c22d87ad1001) (ReplayFast.packedGroup 6 0x37a045c24501ba01c449a8513020a3b5404540a98912091406e85b30c56209c054808b096a178c06e81432a2902a606e8827028602148948013091218ac00f81832bae209c415806101ea120c009862b048a07ac00f8185235e03742d984b5030602a44138143045e12b43eb87970f12121446c86450c92192c239841f099e03942b6410581ba01c449a80eb0a25027e06e851300e101860308085803600ea030c0dd033e07bc03080af27723b54244808a80c3004c03080c9033e120c06e807103260a6c41381ef048a16cc04f81e503e6283449c837104b22aa400f8147010a05548d7872b083e1b843259553090a04120aac01303260184064819f090607bc14d809f03ca1c1406e82450b66283449c83710e062aa400f808502aa46bc244841f1c22042c32584730c5645620f9c22f2c4d027e06e8aa9013d07be14d82450b5a07cc0aa8db503e6067c030819306ba004c00f8827048a12240f7813d0f9507ce14d81930106067c04b809f00c207940f9872b0dc207ba0f9c0610326020c0cf809f03ca209c03b81ef8026007c413824501ba01c42448793027a0414aa941e589120a720cfc06103260792030c1930536091406e806100e1051e3cc814706b9064e009801f0536091406e848901be042c0cf829d0f32064c0a98157017203f49754193802604f40c9419f81ba0a6c0cf410583021eec08241e581ba01c41228a0a809f061c0c5804f0ed107761288045808a07741c189ee83bb40841c48fca8143077421b80a083bb3dd47bb83771edd01160228f7e839f0a9c00c81cf191e32349ef8c86839f0a9c00c8c8f00320244af08bec839b0ca487c41cb8652446a0e3c1c31c3e39e41bf8e668387070c3ca8e2a83870ddc1c28e6c837f122c0dcc0dd037106f60de8f4306fe3cd20dec377070a3cea0ddce5d23f237b2082c2a703021ecc08241b9941601c20d9cab70f9e287c1bb8379036506d60da90cd06ee431a0dac38506fe43020c4c445031106ce7c082fb1dc906be44081a305fa0c0c20040fb81f63ff20d6c381204106860d081a306f211947c941a391163c720d0c2ef05fa0c0c1bc8f26833306844404197910206641bc8196832b06540d190f7070244620d1c195070e0de488341a183320dec8778f4b05f6435a0ccd0df1e720bec862419785de3e620cacfc11f560dec7d94193862a281c0f6417d870e554a0bdc38507123eca0bbce151c520bf470c410f81ba043a0bace17149237120b7c305061643bc1bf90de829b0534125837f060e3c9a0a6cf4b060e3cca064c0dd019201c202fc3fd159624bc02f8f4306fe3c3208ad06b211e0dec83c410f8e6a01c2080c84b156d03e684983091e29008e3b68070803f004400c801f1446008c4d583df0012538c4e84023803e002400c801113a2040454f801f1446315495d8a911222474407c87ab004503e6b9e92d68047006400889d1003e1a349658a4d2576244c485890f233e288c62a8a910c3a0974011825f04c61f7c3ed83bf07ba1c4c35289f5086605f416f87fb2d1e1e3c1a180f88203004400c8a23262e007e1538219002300ec24580dd00e2098412e88cd00261b0401184890022007c35986c50906240406e80710e6a097412f879305b6089c4f58a03037627c2077c5db0a910396009826128d5027e12f829100d3091406e83ef15760254037806919c2591442b406f80260054037406985c24e1416c4021a6da259c96f844d01ba01c41ad82e6802703bc20580dd00d2027c249801300420404ab180e50cfe16541548560820301a404f8493092e043c33f8100821f037400986bf0d621dd48a5812e80d3006403480ef021e20ac550410f80d2043c155806910562a22087c069013e16742b48777021e20ac54a8a8527fa48844fc410f813e01a42ce85690a2e1ac43c6859680d3043c03480ef00320452087c43900d303bc034803a81df0064412814d104e10e44e992bb03e2243c8cf96e11002043c0778a66829b209c0048825087104e62928242826b03dc85483812aa504be06e80710916144a08acaa10012519c4e9410f80322612085c08f007504062c9854881ff415483183811f0503e67ee8fdb06ee3f0a074c46908923ffa06ac317277503166ad8d550936355a053c50d0e72151a04cc45b088a308a038c03b003201c4004809917ea209c00c8071003600245fb81bb0341026600c807100364b2c64f809914f102960b687088133006466b408d8faa1adc1dd83b9080e5a02039c01917d901b631585bf03521f5435d86b90d5601ac340806d07d60fb409a8073275a183c266881125ae12140c1922f004e143c35d86b90d0216fc4058813016219848d780bd064210a2039c8110d0201b41f6813507d601ac96b88910306075c40986f3072201cc6f98df51b62383cacc86db054101e6189945e80e71aec35c870d051e0e941cf802700f201cc868833080e7194c3288321083e10a2036c7d50d761ae403581a90c561a042df806d0e1e1c34147828d0e0e1a2c09a8e5f10224b5c0c18027102601cc03cc0b3015e376a039c07300f2109423581fc80f310a450c80a680e7037439a80a680db1f540d483bb0d6e0ee420396810e1101ae0c2870880cf002401d4057a91e5c32022c06b1eed006e413801a807b0dfc7e5401b80ce209c06e8057254e01141f4803d0036))) (q (ReplayFast.packedGroup 6 0x4418f405d81b614ec297853d028242a40b182090cc1012e13f978b0f8209ac29c815c806b0efc01a81bd00060efc0fc816f07fa0c8c81d8327064a3d7c7e481d920cd00d6001802320de01c483982a7077e2a341fe803520e21f6483683d9009620fc44e805d0232049c7e482a91d51012e39790730da62a343a9804b0a2e148c83484f1022901761ab829b054a0cd481d916d1ebd00d600190730f1a1f648364003877e000c0de80d5004628d41bb8385151a438401a86d700e20ac402e8191054e049c80982a91d95017636b82b1006a04640c8400381aa0ddc1c283bf151a07e41fe816f000601741938f690276404a02ed223064e3da2001c0d5004628d41df81f902de0ff415888eb151a1b5c0388377070a070c00f8517000610ac3fe86830b3624cc442832704da53dc7b491031d96017429980b710161982001c3bf0a2e008c51a81f902de1cc41fe82b10dae0fec3a980d11266000c442862c81ab0ddc1c283bf03860ae447583fd060e0be488390c701aa0b064d28ecd082e14d213ec68104f90ae61bb8385077e0ae487042ab85560e141bb8e6e855738b41bd8e1c837b06f415542bf9cf60dfc71042b9860a06f215bcdf31c020ddc6ff42b38c561214917925e836306c411442ab9e160dec78942a983a2094a151c5210b110a860eb81d302ad08de038842a804701c4011840a832300649d5412383223ffa08fc125023e3a1a08dc1230235042e7b3812d046d0266228809881ff03fc0858f9d06fe3e8a085c37d1591032e08580ca839f073c009429f867e43f47bf40b5816a00645f692c318f10a7602d81c6807b408401e900c85231e94b40428fa06240641c28fce830710440b4836c82230a9c0884137880e11a208ec11d1f16423c1c39078823b04747df83851f6104761c183892229044e2248469223a3ee41c490828223074c127410b821642241c0906682170e241be90fe81973e9c7c4837f1f7503268018efd023a3d5a05ac2a701570064647409180265784048408f843e1ab403c408b81563062029c38700a5020e39c86e903c901a60c18026802700ec00c806900262c7405a808303f6002433592bb0196022c48881f126a5020e04780690032020a009c0090116006403480130107519c6854013816a07ec00c80690012022c0f892bb121e24448cf91d12e1a340c009857d1a0901a600480710e6a020c008806881070324004808300e21cd40f8810b25262ca2085c009010607c4335807101960b72064c0090106006c0388735026d02d6064808f00324dac679408f8012022e047808381060a9c00d8c128107023c0898735182a022c5b08c05054e304c05a808315ee49e49678c0b228e3042045c08f02260a9c60987350022305457b87e7021618ac08880cb01160a3c3d5925d24c2302c0b6858705710a3e15392e1182502d605a811380e2023a05acc0d054e304c0478735182a020c1eb8af6811f00646044083854e304c0088b610c3e006c05a4069854e20b4038861d0036020c08996a3011e1f9c48891df15621eac034828f180a022c57b925d24f2302a147d6a31222474496583c11631046e0908f6702363cba146c46f04990a2644190ef06063cca143c6cf09b21bd4274424b8d9e137423a411382262e8a009c01f0a16092c341876b09ca02ec00980e10fea17140a3419f85ee067a0a1c2f70285037617b955880e3037403840bf85ee02fa142c2f710ad0a0617b87c684ff0bdca09427d85ee2c2a13dc2f7101909e617b85b284e70bdc243426785ee555a131c2f72709098617b86fe84bb0bdc176424d85ee12c2125c90700e1092617b87cc848b0bdc2f6424385ee23ba11fc2f7253508ee17b95e4846b3fac038423185ee52da117c2f72ab908ae17b84ac844f0bdc2a0421f85ee468a10ec2f711650866b4c807081eb03d4038421785ee4fd2108c2f72981083e17b9266841b0bdc76a420b85ee46c2104c2f70e85081e17b912c84070bdc8a541fd863201c20fdc42500e107e6189807083eb0c4403841f385d601c20f7c2f704f507ae17b827883cb0bdc3ba40eb85ee03aa0e2c32100e106d617b842e81c7038c038419fa82609a43e0867f016101f628b807c829f03740a78070832700b47e9416f836a411c829837b2091056e1bd8fd482ab122c466414d82de0532051c271014501f603e803a8027004c221414780260d2a0a0c0130eb504f6009873e820b004c2ab40fd80261c8a07ac0132c0d0396009896481bf004caeb40b7802602da061c013299d030600986c6804f004c013407d801201a630e882b002201a400d814128ce01f2054d3170281020e3c18b6080d301a4041801b01521f9c945930301860f3448987770e92242c2d6879b0e264fac22d8c048153006c08980838022006c04e40699056020c0548da7001201a2054c03b0106519c00d86250012056a045c0091819020e415801117aa2f5c00d800917564e445b440699b4e311400d94871a9100460088095042e01a410f810a80c3554c378837b215100460858011002609140458061091204f2030c013011619fc28e862b0b5a20ac4138061048a5c640a9808301520fac0eb9261038a455c06080f5235e5804072847f083d02a6122808b2e32020c2d681530a3a037403880df1416004c05c80fd01c9022e08584890152022c06fc24501ba) (q (ReplayFast.packedGroup 6 0x50c2428154828709ac10c412580261aac35686af225204cc04d82a70286052c416881503f60554242812482ab1f0410c414b8026026c0a183fd105e54fc0fc815d02de1e1c91182970575050e02f86f111d602cc0d34133802601c402f8133105e54fc09fc01102ba5e2a099c071003a072403b41318dc21b7c37286af00262a341b7840f0e4a01dc0098a8d081e0a9c04d86f1025307ec41640b5a14e02d4153801902e224fc1f1412584a600f2090c3bf09f60e1c1bd8fa8823f07a4b6e822882370bf48274119a1020c1c88c40e1870a0dec070410982120e1c1bc90e082133e8c1bd8f9c81f30a241c382ef1f2503be440819908020bf444381a280bb017479d83791e8501761c383811e69008603d80130042017417782fd155a101c1928f4681b30b4c11f405d80f600840098f2311063b9c1c083871e3a220420380d9019a0e7c02e40d9858a0172010c01305f60c2401040d780260a9c61b8c550765008686b80d71f3246f486986d90486098c86a960d237a434c02580211d7d035e8de90d30db20e1c1c090cb218a012c75f8021047e033486a8391073e4cb484c88c90df20abc446958280430a6c16982c521aa426426e86f900421c6a067c02d0026064c167838900563dea057c0b9015e040205ec0bd233900d63fa80131cee39d483e8811102a44640bd837f21ee103c0b284110466089c01a953f02ba20ba041c409081e020a063c1b5046d02962fc860909fa4e9a04dc3d907ba0f1c63c40759d7601662c3925480431374494892b119621141b080cf00b1001e01d8007004201d400d82a704a62c141cd8019266a2bb203ac021000e00ec03a84230136029457a800927222b8a052c03b0042026c063801281370a9c099809b15f101d601d800900ea008401d8afd15f224f45714075804200ec00c8aed290e2cb2010c03b000e00640108075001202942118108814b00ec00c802100ea00241cd92cb165901d6004801300360e6c5a395e113124aec48891d1014a1302010c03b262e004a003c0d9000e004c15380ef00ea04cc010816b01ad03be06c936b00750366003803b1656002406c4007810a0e9c04280ef00260a9c8b3800681df0214009813f01de459c57e40ef8fde052c01d40ed8026170c2e285fd0bfe18042f980ed1686101c1b8839f0002373c19b8dc681a3034407c80ef1b820e1c6ea40f981a237bc1c38e8081df1d2418480d11bda0e1c73240ed9b8237541c08dca81ab37bc74083811cd5010e245807100861cec41381e50dd61b9c06a40e1a0ca387400140d580e2004c0da8489081e014601e82b701aa056c0014043808603840dc404381c201c4bc7804301da01440ab827b0b42569a076c82700e25e3c00786eb028607940da873708be07fc582843481c30c744138023002606d4bc58011041e1224070840f01da2a32070c31d00ed030e37395150bc214d40a1407780e2122c50580c3002201dc244848b002601c46fc8aef008a011c0c38165007a0dec00140c380ee0464244848b002601c40df978b049215142a1804504fe54fc242826a80ef01c408781b5023212243cb848b0906004c373951704aa1f2c03b808b01f2030c20f865d0402038408d80ef0365046e3298267014103860388011141602840708186823305540384115888e3f9419b88d2819b07ac0f7800f019900fe01f804703d9009600e802481e703cc1e5408180220202085c4891ff900c6018824a8187007c061406584be0192080c52b038903e611580228193091c00940b7819202dc76f812b1ea102de09284f8815b0ecc38b8c08815302dc05680a9023e3a3205bc11b021501960578065004d02a605b8121015901ee07c807b077e09841188211102259843e5966702f206d4080822b0a3a0ab4054845d2cd102a600982a7078e0f7c0544101877e003400981c9032d02a65d88131015103e607c81010dde1d2403d8211002609840d0810f2cc104064088231001a599c0e4407b80f603e206dc5f9263501ee24480f90916098403d80da81f320440bc40db81f64072068cdcd0ee639d203dc81700f60a9c245882c816f0484120408b902e08ac33f87ca80f7205c117829b046200a48de82612c7a050c0bc85170f121e5c24493e92032405c80f82872035017617e80f906563c8202ac3b3088a022a025c2d12f3d00d613e82728057067cbc5400780122d12001c003077e2a3401a8007005601740a28fc8805701ec0158007006a000c15383bf151a070c0808abf009610247e4823b045a1e3a025c9a500961012015c3bf0006001c0158a8c8097082c9ee402b83a23f22003c3bf0006012c08a8ea9006a41cc54681c307fa00ac02a88eb000e42a418a807b02f202ec34187f50812020e20a828c80f7000c2458fc8800f001c05b820e800f0af428b854320d21b6401884db093a234442380071ebe09147e4406f85820c5202ac3bf02022afc11d815080570efc001804b022a3aa41fe812d057a00d48398a8d038601740de8101157e2694015805520d252fc2eb881301050156290812905c62c32015c9a5005604b428b876b036a105c29890690db2136c24e82a311a2154c423807b2d9e01541ba8f5e80bb09fcbc587c104d602cc92e815d033642a2025c003077e070c546803500961e5c55f404b803e012c0a4806f00ba0c5410790a9016f) (ReplayFast.packedGroup 6 0xb64046806701f10236009805f038e2a3406281d50472036417f83b101320ca4843402f80260424408800d0046204c030402380260034084881100be071c405881500a2008c04180ba804700340848811101620540288009003e07ec05587a9004600bc08580c0805f004c38f870703c6009604d80a2804702ac3d481fb00262a3400f8467023a0304383808d004a4f1c0178023009d0476009805f038e0472055c01303f6017c0e3801f0156119c09e811d8e8a11ac3308223007902ae0fd801300be007c085813d00ce02aa085c01300be071c546874503e6198403382748213014420541059fde3ff4194901e81f3004c153811c81e318c4314818a80e701cc378404f809e04c201bc167006e08a40d4804e81bf004c15382530089036602f8e3908d202aa062c01f002623ac08240ab81be1124070800306ee4222054c013054e09447078df3070a3802052c01308d602647118e71070a39fa049c29d002500de0098a8d045206c40d48130805f069427040238356069415a400d81560144153812905aa00dc00491ab0156008c3cc80a503fa4fa40179703001e1e9c026800d018e03c402d8373102a06a435e8939012618c49d284fd0a2a180c330820526ee0884054402f806e01441fc80c500465c0c00591ab015607f416a8009054e1e64052815102ae00bc1278225105a378c0fd83bb01e1031601b80ab03ea0144153825307f20d8c7f78f531ff900de03380368167055c07c40a98152001a01bc2a700a202ac41681fb006e0b4c16480230166059414888070352485a059c2a700a202ac41681fb102a204401b82d305920314059925e80b3055c00c803b000e016418d40c5815607f415380510f320b5406c824f02ae20b40fd872910b64fa400c803b0232355c00380c515810366153805105aa0b4c055882d03f600dc16496dd016711ac2a840398072004a01bc02305a60b2405581f505aa014400982a7105a07ec9278037023e18ac03384490073006401d803902fe04646ad403780ce00da011c051054e008c4164037854e123406c4023815607ec4058811006e0134b8182c9001225d401181f500a2007c15380b3100e062c0b0878d0e520424246806708d21124127901482134f1c1dc83a9027903e6187800681b3093c7fe8fef06463f72059c0ab03f6202c4088037009a5c0c164800912ea05b401181f500a2004c3c687290166006401d80670c3a1ffc60c80f9184502ce0b6801f0352078c9e383b9086604f41d48039803200ec033893f01ad00de028840b00a200dc16983f900720efc055871303f601ac00c803b00ce017605a80ad26d6356a01bc109002602ac01180d9018e20440ca81f511121cc40fe805d0ffa00243c6812105921c1c8d5872b07b21344085803701664442090c01307b2004c08580b321660cec88d4119802607dc9b58c35226a45c443a4109802602ac0fa80d9018e20444448023032a07f402e87fd0f321e3408c810902420f74095852306ae1cb40e041198026042c05981cb21d102ce1c080b28217073486d40f987220f1c1ad8469089243ca06cc0ab00a20a9c09440b39f3e0ca47da40ab80a2002400980d902f202ec1318203043e01ec409800d0156275c0ca805d061204241e240ab80f602ac00940518012004c0388489021e031c3c98051081e01e4131821f00f602ae440802101f101e608780c7081e01da039c17d01ed01463c9807100a2472403d86bd00e601e403b407380e201ec09740518f26122424580710012004c0288263043e065402e83090212042a02ec05d097d0146009848900a1017e15580aa8013004c37286df0dc2002408c807300e2043c24180c700ee103c546805f2cd20c5447580b3031a069c008818a823b093c01e40738012052c0d480730032046437186e10dca004c153804500ce09442f58799023a102c44b803b01ae0244af0972c829701cc08c86e10dca050e033813080e7046437086df0dca1abc00982a700e6019c1278125007b00f40708fd506ee0aac00141338032004c1538c3716ce4aec1ef8b1080e705b400c86e30dc21abc356801f0e2603f4392840b102a121401d806707ca1ffc00980ad07ba01ca098c013054e093c022411989120efc37186e10d5e1ab400f82a70e26046407e872508160fe440a848528c21f8a08cc489129a494408c872507f1036e2f2925301b60496b40840f1066040208cc4890dc61b8435786ad003e0a9c07e840b102a1214a3092b10075002600484890e4a0fca05ac71700250146038848b00a102ae15f8e68806b123404a848505b2005e4c582988013004c37286e10d5e04c489483fd0dc61b7c36486ad0d56007c3c680fd0e4a04cc04d80b5002e056414b90a7006a046400440a380ce037a004c2a701120a0c05581630146002455a81ce8233004c04d8163001e0a9c083882c8147004c04d82a701460a0c0558009049e00f2083c2350026205440581fb01be1a2c040818b0902494c08385f71231037e234844916d500d612b801307fa05e405d86f1006a24bc08c83fb08120c1c3ce8b6b20ee41fc1ca848f0dfa1cbc1b240b58d5a1abc89481330026049405a817900be205441784852a7d02d6009809b0d5e44a40b686ab003e050c417953f03f218ac06f84850ed2192c326842b083e10cc14980b482870a9c416881503f6)))) (q (q (ReplayFast.packedGroup 6 0x8c26e81ef0d921aac0f5802900160a5423a8fe4804f043c05d4023a2463ef41c09100803b3b7474983811d91003e0fb834e801b06140344009a0b6422c17e904c80070144001801d004e00241ce8741080e060c04081368013009c007800300a21c4c00480c7077e019c04c800d003200ec0118dd11845008e00c82a7266a24fc0b692d7049e0d52006c0190045002601387930f1a00740078003077e003402880090e26104c20781010056102c34b881503f61c04017803500664c5409d8b04806b0e7c01a951101b618a412c4035a5ae0acc0e982788067111422d80ac805f0efc00f87130a2e5174060871f07f25d7c036803b088a0244056402b8f26003400e840f0202104c013800f00060efc0288009003e004c153871307e60fd49a687292ebe20b440a81fb0e0200ec2228189016a186c01792d70c564e2415981d3028e00aa017c055259234e2013c0670f261e6400e800f00060034028802707e60b5c09b82a704a2001c13b882d101600bc0fd840f2b32033a017c013249e03a42248113025a3a6a013c2a700a2094401387930f1a1e6400e8003001a002420583a1073e0e7440a802f119a07ec04c8122805f001c1538251081e02ec02d81f9207e02bc01786891d4a00cc16b81e1107500ce1538251063600641f0803a805f0a9c12890ed00b1009e3c9878d003a000c02880090e521c741fc83f3035218c41cf83a3004e4e9403382a704a2034a013c01f0b8a170c5a18656803b0074007800d00a2004c153879300ce094414f802f105a07ec013402f8a2624d413f4027802602642358b58803b01443898067003a0a9c10a8132803b01440068003001e1e64153882d102a202c03383bf003e1c4c00e81fb004e075c15081d3008e09a446c80eb028e0064015c2a70056497403f84031866430c617402b80fe02b2013c1fb00261c4c07f92d7068e02b401d8025812207c402b402380ba00ea00ec051001a000c00780670026026423580cb03a62d62007c051054e204441640038006003c3d191c8801f0144153882d00060034028801310262054405800f269a060c00e802302ca493c0fd840f0f1a1bc4080809b091a08f40238095090a087411380651bb5008e4098003001a004c01181fb081e01ca011c00f001a0144033844902624b5c01c401d8006003c0068051003a493c0338013054e077200ec051001a009c4058813003a000a007c80b1026000c00680510046009c007801d83f6103c009807300560402007c0250e520094006809300a202ec0118027101620544098003054e003c35e836b0f3200bc01a801c805f02c404640278d1602a200ec02f003e004c00e802700d6037c9fc8067051e001c0868340805f0a2c16c80872602037a00ec0bb003a00bc0c580de805f00fc027401d803e063c013803301bd003e012800d0126014405d802300060024009968106e6037c96b801d001e05a425b804510162054409800d00a2002400f95870cc21e6438f80c1014e1d1407381c4804b008c40a88130006003402882a7005e05941b580df004a02240f6803580ce0942012c051001a000c4098815005e059406f81670126007c15380fd004a086c0f3803504a20eb4225402f812602ec1b986b70d7a1e9449c8025006e00bc01a80412306561c46784850f8208f4027c2f50389010602084f70a3500d68c281e709de561c0ce402f80ea037a012c0f10c62037a011c813000600340288035005e1e64012893906d6008c033804e80eb03c415a404f826203c40274025806a0094001802f001a5a040288142805f00bc4098003001a01d201ac02f1026000c006803500eb077c0fd40359026000c0068051017601d401a8142811b02f40e2407580a20034017881300061e6405d809505b20eac009808d0ea213cc04c402f902a204c001800d00a2002401787290f3259cc03a80bb011a050c96b84f3013200e2046d673003e0594b40803501ea1af404a825b038901d600f801303f6103c34b836700e60404092823d02820aca01ac8332d0209acb3281c4805f01441b18025901620544098003001a0144004801f00261e643c6802503f6103c208869700e60404134823d090a01b411380c10c9e1d1a012c02312721cac9d387072cc6019c2354023812602ec0d485eb01e24bc450a809705224e9401181c502a211c473983ba804706a42f5829102ca285405d801f047a03d405296e6800700340288009003e004c15381091026204440a880b038e017c011802f03f60ff408088eb01621e643c6803500ea038c012808d2c060cf405180e100060f641b18377012e423c75882bd21e1028e00983fd02de028c009846b01322daa051c013151a28541388de30646429a012c025002501d6009810111d62a3400f912528ba01d4051808d827a03941dc87a90e0e030203ac013003e026c1b1813d03520ee423d83b6806b04243c687991016004c0068811038e017c40a802310260404058802f151a0144004801f054e1ca438f8035224a517406087a90c1204f494a808d01c2000c1ec8377000e01d4847408d802607ec05140358e3e1ca4084878d1022004c011800d10260404475802f03f62a34405881500a2002400f80e304b2023406087a90bf204f43b480352a7e058c083408d8202004c0b786bd067a00f40718013038e017c05883fd036e) (q (ReplayFast.packedGroup 5 0x36446be80910b02010484640278056204440980050016040440a880b021e000401180bb054e093c129813b006500960e988328047554c080801300e60184378802f004e0e1400bc177044d0016087802b0016204c40588151022004c8de8005009a00a400b80250062074c01140318176004c4038165083e258c010402580260a9c088824f00470a044fd80218062066200bc005050a1aac4088815237a043c05d804d004600a412180031026002c015800110160a9c13f820d004e05240a28c610a8e107c03384ff0c9e044412782e1050207541968016800b46f4033810f1022225c01240018176000401a8265000a00fc01080391cc100fe00285c30be602ec00982a701ba0124122803f05fa0354203934d079e09444f6824e807f012412280dd000a170c2f980bb00260a9c6f68e65070e0e0472a8e53009616f49a683cf2dba093a01ac00100260404aa9826901ee0e2471382fd1c2d00ae08788131022004c01580bb081e00d41348005029a05d201ac10f001600ac4058815102200d405d840f0026020c345811100bd00ae015825d0056474c1328813102a2044009803f009e00e406a404f805620448de8897021e202c40a80250d16020a01fc08f0057043c409880b102a204400980bb081e03fc0158307158a2b0c0414033a62a0fd2012c0190076009406b4031835e2204077837b06120a22005c10f017600fc018800b102620544088033007319542df801302ea46f42a7800501a203b418481bb02723972019c03f0016204c01680330a2600d61038034806700cc207880b102a204400980390105010628f811b09e900fe08780bb102a202c0058031005a00fc6f88df3010500fe005808f005900e66ff8de50702383a01bd00d035a3dda01ac023039100ce016800a8063002c180810f102602ec019800b0602204c4698031021e02ec405881510220994009829f04d2020c707837f1bfd00ce20788d28063043c05d800b061609944098811019100be20880ba805700ac017910706fa3f02017c38906fe3eaa015d0911f1a0e048374029acbe121422a400b8016043c409880b102a204400990351c1638247e9838906fe3dec8088029059e02c411e8027041a02ec2e9875e8053043c20780ba804f08f424288328017204c40a8811000646f400590332052009c80e82d1058a401c74f8fe5069200c2013d035237a004c1c3837b1ef6404402681650921008e13582810f81002e40980030046002c819402381ba5e7c8038f01024e3a7a005c02701ba090c40988110026002c20780cd080e008c1cf81148047220400ec0532069002e409881100265e7c121801d237a) (ReplayFast.packedGroup 4 0x6048f880f2801b000c002807100f6122400782cb00260084245800d0f36085c00ac153000f02dc003400d800a0a9c24584890076006c00780710486000400985730f22005400680190f6a05ca00cc09d16dd00360b6801f001a0604a5480f30c2609ba006c00d0c56040a00ac03b003601c403d82cb0026008414286ab002a02e414c903e802f5774063400f800a122424580710002004c00c8789003a01ec18e800f23a6045c08283871ee6005c7b8401d808a545c0504019800a122424580710026006403c80a08033004c03d800f23a600b400e88ba802f0ca47be400f806e003c7bf83792025003e1bd83871ee9002e005800f061203ec77c837b1e09003e808903506f64072005d00b16e63ff2004c001018d0016205800180ce006400081fb021e001401d80090015001600c800103f6043c4088013000a00ec335800103f60064087800f25e500160b6817f25ae0012005cbb526d62d9a004c01300ce057c99a8c22800b0a9c6ad8d9100ce0462000c02b0016043c409880b102a204400980bb000200140808023001204d4023811103a609140c393150e824522004c811102a202c409810f0056000c0058001000a008caa98101002600bc01280f70712009c96b801703b6004c1c48101054e00242e4806704a20ecc0a4801909fe))) (q (ReplayFast.packedGroup 3 0x1a004c0050f2e01dc244848b0002003c063840f0026062c2df8009056e01ba004c07104760052001c0050912120c24580010006004c0078009001a0064a768017160a1e2c41782e300361e5c5ba80b280370004002800d0032003c2418017091653b4417809e8033001401d801d00020a9c009801b262e006200ec0050002003c0b680090916122401d801d0b7e00440068077082e103c0388013007a0adc0a7808b2cce0932006c005001e120c245807100020a14357801f001a0214894401fa9da005c403400d800a01c403d91bd001e05b4000800d0076007409f8071041e01f405f40198032313a00ec013054e) (q (ReplayFast.packedGroup 2 0xc8de807b001e0b2c003800904fe5e2c135815d0f810026038801100fa083a003c07b00265e448e9800a8007000c002807709160004007812f029e01f418a4003800a000c10980770002122c24480430f2e269400480c7082e103c008876700e2004c007803d056e09543e585d90baa461c0618c6100c6) (ReplayFast.packedGroup 0 0xa122424580710002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37973 : (runProg 6 (evenMask 217) (s37973,get4 s37973 0) p37973).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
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
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [40] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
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
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h60 h63 h64 h78 h87 h88 h90 h94 h120 h124 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u63 (R u60 (R u43 Z3005 43) 60) 63)
  have good : Claims4 f s37973 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3180 u30 30) u64 64),(R (R Z7336 u16 16) u88 88),(R u1 Z3 1)⟩,⟨(R u109 Z663 109),Z4296,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1488 u30 30),Z5217,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u107 Z2234 107),(R Z6256 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z167,Z3488,Z7451,Z167⟩,⟨(R Z934 u90 90),Z4548,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u94 Z1654 94),Z5367,(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R u109 Z2361 109),Z6694,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z330,Z3722,Z7714,Z330⟩,⟨Z1102,Z4779,Z1102,Z1102⟩,⟨Z1887,(R Z5608 u90 90),Z1887,Z1887⟩,⟨(R u113 Z2602 113),(R Z6928 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z483,Z4008,Z483,Z483⟩,⟨Z1317,(R Z4953 u90 90),Z1317,Z1317⟩,⟨Z2060,Z5759,Z2060,Z2060⟩,⟨(R u63 (R u23 Z2807 23) 63),Z7189,(R u63 (R u23 Z2807 23) 63),(R u63 (R u23 Z2807 23) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64),(R Z7360 u16 16),(R u65 Z30 65)⟩,⟨Z752,(R Z4429 u90 90),Z752,Z752⟩,⟨(R u94 Z1547 94),Z5256,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6312,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩⟩,⟨⟨Z190,Z3557,(R Z7506 u88 88),Z190⟩,⟨Z992,Z4584,Z992,Z992⟩,⟨Z1756,(R Z5433 u90 90),Z1756,Z1756⟩,⟨(R u49 Z2491 49),(R Z6776 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z359,Z3771,Z7821,Z359⟩,⟨(R Z1144 u88 88),(R Z4830 u90 90),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1956,(R Z5633 u90 90),Z1956,Z1956⟩,⟨Z2664,Z6963,Z2664,Z2664⟩⟩,⟨⟨(R u43 Z531 43),(R Z4072 u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1389,(R Z4986 u90 90),Z1389,Z1389⟩,⟨(R u120 Z2085 120),Z5821,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u113 Z2924 113),(R Z7234 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3339,Z7406,(R u65 Z63 65)⟩,⟨Z812,(R Z4462 u90 90),Z812,Z812⟩,⟨(R u63 Z1579 63),Z5286,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u45 Z2311 45),Z6410,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z244,Z3616,Z7578,Z244⟩,⟨Z1008,Z4642,Z1008,Z1008⟩,⟨Z1807,Z5464,Z1807,Z1807⟩,⟨(R u113 Z2517 113),(R Z6819 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z386,Z3854,Z386,Z386⟩,⟨(R u23 Z1166 23),Z4861,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1987,Z5675,Z1987,Z1987⟩,⟨(R u113 Z2720 113),Z6997,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4116,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1414,Z5012,Z1414,Z1414⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6034,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2971,Z7288,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3434,(R Z7430 u88 88),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4494,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1604,Z5322,Z1604,Z1604⟩,⟨(R u109 Z2328 109),(R Z6478 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z286,Z3680,(R Z7641 u88 88),Z286⟩,⟨(R Z1040 u88 88),Z4704,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1858,Z5501,Z1858,Z1858⟩,⟨(R u113 Z2550 113),(R Z6889 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3879,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1278,(R Z4924 u90 90),Z1278,Z1278⟩,⟨Z2032,Z5719,Z2032,Z2032⟩,⟨Z2768,Z7085,Z2768,Z2768⟩⟩,⟨⟨Z611,Z4246,Z611,Z611⟩,⟨Z1430,Z5045,Z1430,Z1430⟩,⟨Z2204,Z6140,Z2204,Z2204⟩,⟨(R u60 (R Z3076 u59 59) 60),(R Z7313 u16 16),(R u60 (R Z3076 u59 59) 60),(R u60 (R Z3076 u59 59) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3184 u30 30) u64 64),(R (R Z7340 u16 16) u88 88),(R u1 Z18 1)⟩,⟨(R (R u14 Z693 14) u16 16),Z4332,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R u94 Z1494 94),(R Z5237 u90 90),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u107 Z2238 107),(R Z6278 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z176,Z3495,Z7466,Z176⟩,⟨Z960,Z4560,Z960,Z960⟩,⟨(R u128 (R u94 Z1664 94) 128),Z5374,(R u128 (R u94 Z1664 94) 128),(R u128 (R u94 Z1664 94) 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6725,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z341,Z3739,Z7744,Z341⟩,⟨Z1111,Z4789,Z1111,Z1111⟩,⟨(R u45 Z1892 45),(R Z5612 u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2612 113),(R Z6934 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z507 u78 78),Z4026,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1327,Z4957,Z1327,Z1327⟩,⟨(R Z2072 u56 56),Z5766,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u128 (R u120 Z2868 120) 128),Z7194,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩⟩,⟨⟨⟨Z35,(R u128 Z3306 128),(R Z7379 u16 16),Z35⟩,⟨Z758,(R Z4434 u90 90),Z758,Z758⟩,⟨(R u94 (R (R Z1566 u78 78) u90 90) 94),Z5262,(R u94 (R (R Z1566 u78 78) u90 90) 94),(R u94 (R (R Z1566 u78 78) u90 90) 94)⟩,⟨(R u107 Z2270 107),Z6336,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z194,Z3564,Z7514,Z194⟩,⟨Z996,Z4600,Z996,Z996⟩,⟨Z1771,(R Z5438 u90 90),Z1771,Z1771⟩,⟨(R u49 Z2505 49),Z6782,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z366,Z3794,Z366,Z366⟩,⟨(R u23 Z1152 23),(R Z4836 u90 90),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1965,(R Z5645 u90 90),Z1965,Z1965⟩,⟨(R u120 Z2673 120),(R Z6972 u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u107 Z548 107),Z4080,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1395,Z4993,Z1395,Z1395⟩,⟨(R u120 Z2089 120),Z5838,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨Z2942,Z7242,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3375,Z7413,(R u65 Z67 65)⟩,⟨Z822,Z4472,Z822,Z822⟩,⟨(R u23 Z1583 23),Z5296,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2315 109),Z6430,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u14 Z258 14),Z3632,Z7592,(R u14 Z258 14)⟩,⟨Z1019,Z4656,Z1019,Z1019⟩,⟨(R u107 Z1827 107),Z5468,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2522,Z6835,Z2522,Z2522⟩⟩,⟨⟨Z394,Z3861,Z394,Z394⟩,⟨(R u23 Z1204 23),Z4868,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1991,Z5685,Z1991,Z1991⟩,⟨Z2734,Z7025,Z2734,Z2734⟩⟩,⟨⟨Z592,(R Z4204 u90 90),Z592,Z592⟩,⟨Z1418,Z5016,Z1418,Z1418⟩,⟨Z2175,Z6050,Z2175,Z2175⟩,⟨(R (R Z2994 u90 90) u124 124),(R Z7296 u16 16),(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3451,Z7437,(R u65 Z128 65)⟩,⟨Z904,Z4514,Z904,Z904⟩,⟨(R Z1621 u127 127),(R Z5342 u90 90),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 Z2332 45),Z6496,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z297 u78 78),Z3690,(R Z7650 u88 88),(R Z297 u78 78)⟩,⟨Z1067,Z4739,Z1067,Z1067⟩,⟨Z1863,(R Z5590 u90 90),Z1863,Z1863⟩,⟨(R u113 Z2554 113),(R Z6905 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3883,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1293,Z4929,Z1293,Z1293⟩,⟨Z2043,Z5727,Z2043,Z2043⟩,⟨(R u120 Z2773 120),Z7126,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z615,(R Z4261 u90 90),Z615,Z615⟩,⟨Z1444,Z5196,Z1444,Z1444⟩,⟨(R u43 Z2214 43),Z6176,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3115 45),(R Z7318 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 (R u94 Z3197 94) 128),(R Z7349 u16 16),(R u65 Z22 65)⟩,⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z4352,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨(R u94 Z1498 94),(R Z5241 u90 90),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨Z2242,Z6296,Z2242,Z2242⟩⟩,⟨⟨Z181,Z3517,Z7484,Z181⟩,⟨(R Z983 u87 87),Z4566,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5380,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2457 u16 16) u47 47),Z6758,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨(R Z349 u87 87),Z3759,Z7752,(R Z349 u87 87)⟩,⟨(R u94 Z1126 94),Z4803,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨(R u109 Z1930 109),(R Z5619 u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2617 113),Z6942,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4042,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1360,Z4964,Z1360,Z1360⟩,⟨Z2077,Z5774,Z2077,Z2077⟩,⟨(R u128 (R u120 Z2874 120) 128),Z7205,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3321,(R Z7386 u16 16),(R u1 Z39 1)⟩,⟨Z773,(R Z4443 u90 90),Z773,Z773⟩,⟨(R u94 (R (R Z1571 u78 78) u90 90) 94),Z5269,(R u94 (R (R Z1571 u78 78) u90 90) 94),(R u94 (R (R Z1571 u78 78) u90 90) 94)⟩,⟨(R u107 Z2277 107),Z6352,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u65 Z225 65),Z3575,Z7528,(R u65 Z225 65)⟩,⟨Z1000,Z4614,Z1000,Z1000⟩,⟨Z1778,Z5448,Z1778,Z1778⟩,⟨(R u113 Z2509 113),Z6791,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3811,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u23 Z1156 23),Z4844,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1975,Z5661,Z1975,Z1975⟩,⟨(R u49 Z2688 49),(R Z6978 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z557 107),Z4092,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1404,Z4997,Z1404,Z1404⟩,⟨Z2093,(R Z5968 u16 16),Z2093,Z2093⟩,⟨Z2953,Z7251,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3395,Z7419,(R u65 Z71 65)⟩,⟨(R Z827 u78 78),Z4476,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u63 (R u23 Z1587 23) 63),(R Z5314 u90 90),(R u63 (R u23 Z1587 23) 63),(R u63 (R u23 Z1587 23) 63)⟩,⟨(R u109 Z2320 109),Z6442,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u14 Z264 14),Z3641,Z7610,(R u14 Z264 14)⟩,⟨Z1029,Z4675,Z1029,Z1029⟩,⟨Z1837,Z5476,Z1837,Z1837⟩,⟨(R u49 Z2526 49),Z6857,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3866,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1213,Z4881,Z1213,Z1213⟩,⟨Z1995,Z5696,Z1995,Z1995⟩,⟨(R Z2756 u56 56),(R (R Z7056 u16 16) u88 88),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z602,Z4214,Z602,Z602⟩,⟨(R u60 Z1422 60),Z5027,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2179,Z6072,Z2179,Z2179⟩,⟨(R (R Z2998 u90 90) u124 124),(R Z7302 u16 16),(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨Z152,Z3456,Z7441,Z152⟩,⟨Z908,Z4528,Z908,Z908⟩,⟨Z1630,(R Z5346 u90 90),Z1630,Z1630⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6540,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨(R u23 Z308 23),Z3710,(R Z7685 u88 88),(R u23 Z308 23)⟩,⟨(R Z1091 u87 87),Z4745,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1875,(R Z5596 u90 90),Z1875,Z1875⟩,⟨(R u113 Z2558 113),Z6915,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u14 Z466 14),Z3976,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1304 u90 90),Z4937,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2048,Z5736,Z2048,Z2048⟩,⟨Z2777,(R Z7175 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4266,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R Z1460 u90 90),Z5203,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R (R (R u43 Z2225 43) u47 47) u59 59),(R Z6234 u16 16),(R (R (R u43 Z2225 43) u47 47) u59 59),(R (R (R u43 Z2225 43) u47 47) u59 59)⟩,⟨(R u109 Z3137 109),(R Z7325 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u94 Z3204 94),(R Z7356 u16 16),(R u65 Z26 65)⟩,⟨(R (R Z747 u16 16) u47 47),Z4364,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1503,Z5248,Z1503,Z1503⟩,⟨(R u43 Z2246 43),(R Z6304 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z186,Z3546,Z7497,Z186⟩,⟨(R Z988 u87 87),Z4570,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1731,Z5398,Z1731,Z1731⟩,⟨(R u128 Z2480 128),(R Z6769 u16 16),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z353,Z3763,Z7764,Z353⟩,⟨(R u94 Z1138 94),(R Z4826 u90 90),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1946,(R Z5626 u90 90),Z1946,Z1946⟩,⟨(R u60 Z2648 60),Z6953,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u43 Z521 43),Z4061,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1383 u59 59),(R Z4982 u90 90),(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u120 Z2081 120),Z5802,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u128 (R u120 Z2883 120) 128),Z7223,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3325,(R Z7399 u88 88),(R u1 Z43 1)⟩,⟨Z808,(R Z4450 u90 90),Z808,Z808⟩,⟨Z1575,Z5275,Z1575,Z1575⟩,⟨(R u45 Z2306 45),Z6372,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3591,(R Z7568 u88 88),(R u65 Z232 65)⟩,⟨Z1004,Z4626,Z1004,Z1004⟩,⟨Z1782,Z5455,Z1782,Z1782⟩,⟨(R u113 Z2513 113),Z6801,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z380,Z3823,Z380,Z380⟩,⟨(R u23 Z1160 23),Z4854,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1982,Z5666,Z1982,Z1982⟩,⟨(R u113 Z2713 113),Z6988,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z573,Z4102,Z573,Z573⟩,⟨Z1410,Z5005,Z1410,Z1410⟩,⟨Z2102,(R Z5984 u88 88),Z2102,Z2102⟩,⟨(R u60 Z2961 60),Z7266,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3417,(R Z7426 u88 88),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4488,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u63 Z1591 63),Z5318,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u109 Z2324 109),(R Z6462 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z276,Z3671,Z7630,Z276⟩,⟨(R Z1036 u88 88),Z4688,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1849,Z5489,Z1849,Z1849⟩,⟨(R u49 Z2530 49),Z6871,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z406,Z3875,Z406,Z406⟩,⟨Z1254,Z4892,Z1254,Z1254⟩,⟨(R Z2020 u47 47),Z5710,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R Z2760 u56 56),(R Z7063 u16 16),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z606,Z4228,Z606,Z606⟩,⟨(R u60 Z1426 60),Z5036,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2200,Z6118,Z2200,Z2200⟩,⟨(R u60 Z3067 60),(R (R Z7308 u16 16) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨Z162,Z3463,Z7447,Z162⟩,⟨(R Z930 u90 90),Z4532,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5353,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2356 109),Z6562,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z315,Z3716,Z7694,Z315⟩,⟨Z1096,Z4772,Z1096,Z1096⟩,⟨Z1883,(R Z5601 u90 90),Z1883,Z1883⟩,⟨(R u49 Z2579 49),(R Z6921 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z475,(R Z3998 u90 90),Z475,Z475⟩,⟨Z1310,Z4944,Z1310,Z1310⟩,⟨Z2053,Z5753,Z2053,Z2053⟩,⟨(R u63 Z2801 63),(R Z7182 u16 16),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u45 Z634 45),Z4284,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5212,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2229 107),(R Z6244 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3151 109),(R Z7330 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3181 u30 30) u64 64),(R (R Z7337 u16 16) u88 88),(R u1 Z4 1)⟩,⟨(R u109 Z664 109),Z4306,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1489 u30 30),Z5220,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2235 107),(R Z6264 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z172,Z3489,Z7462,Z172⟩,⟨Z936,Z4554,Z936,Z936⟩,⟨(R u128 (R u94 Z1655 94) 128),Z5368,(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,⟨(R u109 Z2363 109),Z6713,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z331,Z3724,Z7716,Z331⟩,⟨Z1105,Z4782,Z1105,Z1105⟩,⟨Z1888,(R Z5609 u90 90),Z1888,Z1888⟩,⟨(R u113 Z2603 113),(R Z6929 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z489,Z4010,Z489,Z489⟩,⟨Z1321,Z4954,Z1321,Z1321⟩,⟨Z2062,Z5761,Z2062,Z2062⟩,⟨(R u120 Z2816 120),(R Z7190 u88 88),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 (R (R Z3237 u47 47) u59 59) 63),(R Z7373 u16 16),(R u65 Z31 65)⟩,⟨Z753,(R Z4430 u90 90),Z753,Z753⟩,⟨(R u94 Z1549 94),Z5258,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u43 Z2251 43),Z6320,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z191,Z3559,(R Z7507 u88 88),Z191⟩,⟨Z993,Z4592,Z993,Z993⟩,⟨Z1768,(R Z5434 u90 90),Z1768,Z1768⟩,⟨(R u49 Z2495 49),(R Z6777 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z360,Z3773,Z7828,Z360⟩,⟨(R u23 Z1149 23),(R Z4831 u90 90),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1959,(R Z5636 u90 90),Z1959,Z1959⟩,⟨(R u120 Z2666 120),Z6967,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u107 Z542 107),Z4074,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1390,(R Z4989 u90 90),Z1390,Z1390⟩,⟨Z2086,Z5823,Z2086,Z2086⟩,⟨(R u113 Z2928 113),(R Z7236 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3351,Z7409,(R u65 Z64 65)⟩,⟨Z813,(R Z4463 u90 90),Z813,Z813⟩,⟨(R u23 Z1580 23),Z5287,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R (R u45 Z2312 45) u47 47),Z6418,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩⟩,⟨⟨Z247,Z3618,Z7580,Z247⟩,⟨Z1009,Z4644,Z1009,Z1009⟩,⟨(R u107 Z1815 107),Z5465,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2518 113),(R Z6823 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z388,Z3858,Z388,Z388⟩,⟨(R u23 Z1167 23),Z4862,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1988,Z5678,Z1988,Z1988⟩,⟨(R u113 Z2725 113),Z6999,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z589,Z4190,Z589,Z589⟩,⟨Z1415,Z5013,Z1415,Z1415⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6037 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2978,(R Z7293 u16 16),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3436,(R Z7432 u88 88),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4496,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1610,Z5325,Z1610,Z1610⟩,⟨Z2329,(R Z6484 u88 88),Z2329,Z2329⟩⟩,⟨⟨Z289,Z3683,(R Z7644 u88 88),Z289⟩,⟨(R Z1041 u88 88),Z4734,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1859,(R Z5587 u90 90),Z1859,Z1859⟩,⟨(R u113 Z2551 113),Z6895,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3880,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1279,Z4925,Z1279,Z1279⟩,⟨Z2035,Z5720,Z2035,Z2035⟩,⟨Z2770,Z7097,Z2770,Z2770⟩⟩,⟨⟨Z612,Z4248,Z612,Z612⟩,⟨(R u60 Z1431 60),Z5049,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2205,Z6160,Z2205,Z2205⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),(R Z7314 u16 16),(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u128 (R u94 Z3188 94) 128),(R (R Z7341 u16 16) u88 88),(R u65 Z19 65)⟩,⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z4336,(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨(R u94 Z1495 94),(R Z5238 u90 90),(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u107 Z2239 107),(R Z6280 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z178,Z3496,Z7470,Z178⟩,⟨Z970,Z4562,Z970,Z970⟩,⟨(R u128 (R u94 Z1667 94) 128),Z5375,(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6732 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z344,Z3741,Z7745,Z344⟩,⟨Z1114,Z4790,Z1114,Z1114⟩,⟨(R u109 Z1918 109),(R Z5615 u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2613 113),Z6935,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4028,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R Z1328 u30 30),Z4958,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R Z2074 u56 56),Z5768,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R u120 Z2869 120),Z7196,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 (R u120 Z3310 120) 128),(R Z7380 u16 16),(R u1 Z36 1)⟩,⟨Z764,(R Z4438 u90 90),Z764,Z764⟩,⟨(R u94 (R (R Z1568 u78 78) u90 90) 94),Z5263,(R u94 (R (R Z1568 u78 78) u90 90) 94),(R u94 (R (R Z1568 u78 78) u90 90) 94)⟩,⟨(R u107 Z2272 107),Z6342,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3570,Z7525,(R u1 Z195 1)⟩,⟨Z997,Z4602,Z997,Z997⟩,⟨Z1772,(R Z5441 u90 90),Z1772,Z1772⟩,⟨(R u113 Z2506 113),Z6783,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z369,Z3799,Z369,Z369⟩,⟨(R u23 Z1153 23),Z4838,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1967,Z5653,Z1967,Z1967⟩,⟨(R Z2678 u124 124),(R Z6974 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u107 Z551 107),Z4082,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1397,Z4994,Z1397,Z1397⟩,⟨Z2090,Z5841,Z2090,Z2090⟩,⟨Z2946,Z7244,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3378,Z7415,(R u65 Z68 65)⟩,⟨(R Z824 u78 78),Z4473,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1584,Z5298,Z1584,Z1584⟩,⟨(R u109 Z2316 109),Z6434,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u14 Z261 14),Z3633,Z7593,(R u14 Z261 14)⟩,⟨Z1023,Z4668,Z1023,Z1023⟩,⟨(R u107 Z1828 107),Z5471,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2523 49),Z6837,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z397,Z3862,Z397,Z397⟩,⟨(R u23 Z1206 23),Z4874,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1992,Z5688,Z1992,Z1992⟩,⟨Z2742,Z7032,Z2742,Z2742⟩⟩,⟨⟨Z593,Z4206,Z593,Z593⟩,⟨Z1419,Z5019,Z1419,Z1419⟩,⟨Z2176,Z6058,Z2176,Z2176⟩,⟨(R (R Z2995 u90 90) u124 124),(R Z7297 u16 16),(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3452,Z7438,(R u65 Z130 65)⟩,⟨Z905,Z4516,Z905,Z905⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z5343 u90 90),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6518,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3694,(R Z7663 u88 88),(R Z298 u78 78)⟩,⟨Z1078,Z4740,Z1078,Z1078⟩,⟨Z1866,(R Z5591 u90 90),Z1866,Z1866⟩,⟨(R u113 Z2555 113),Z6906,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z455,Z3884,Z455,Z455⟩,⟨Z1296,Z4931,Z1296,Z1296⟩,⟨Z2044,Z5730,Z2044,Z2044⟩,⟨(R u120 Z2774 120),Z7132,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z616,(R Z4262 u90 90),Z616,Z616⟩,⟨Z1445,Z5197,Z1445,Z1445⟩,⟨(R u43 Z2216 43),Z6182,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u63 (R u45 Z3117 45) 63),(R (R Z7320 u16 16) u88 88),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 (R u94 Z3199 94) 128),(R Z7351 u16 16),(R u65 Z23 65)⟩,⟨Z724,Z4361,Z724,Z724⟩,⟨(R u94 Z1499 94),(R Z5242 u90 90),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u43 Z2243 43),Z6298,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z182,Z3521,(R Z7489 u88 88),Z182⟩,⟨(R Z984 u87 87),Z4567,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5391,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6760,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R Z350 u87 87),Z3760,Z7754,(R Z350 u87 87)⟩,⟨(R u94 Z1129 94),Z4805,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨(R u109 Z1931 109),(R Z5620 u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2628,Z6944,Z2628,Z2628⟩⟩,⟨⟨Z512,Z4044,Z512,Z512⟩,⟨Z1362,(R Z4979 u90 90),Z1362,Z1362⟩,⟨(R u120 Z2078 120),Z5777,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u128 (R u120 Z2877 120) 128),(R Z7215 u88 88),(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3322,(R Z7388 u16 16),(R u1 Z40 1)⟩,⟨Z774,(R Z4444 u90 90),Z774,Z774⟩,⟨Z1572,Z5270,Z1572,Z1572⟩,⟨(R u45 Z2299 45),(R Z6356 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3578,Z7529,(R u65 Z226 65)⟩,⟨Z1001,Z4615,Z1001,Z1001⟩,⟨Z1779,Z5449,Z1779,Z1779⟩,⟨(R u113 Z2510 113),(R Z6794 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3813,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1157 23),Z4847,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1976,Z5663,Z1976,Z1976⟩,⟨(R u49 Z2694 49),(R Z6980 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z558 107),Z4096,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1407,Z5000,Z1407,Z1407⟩,⟨(R u120 Z2094 120),Z5972,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u60 Z2958 60),Z7253,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨Z87,Z3397,Z7421,Z87⟩,⟨(R Z829 u78 78),Z4478,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u63 Z1588 63),Z5315,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u109 Z2321 109),(R Z6450 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u14 Z265 14),Z3649,Z7614,(R u14 Z265 14)⟩,⟨Z1030,Z4676,Z1030,Z1030⟩,⟨Z1840,Z5479,Z1840,Z1840⟩,⟨(R u49 Z2527 49),Z6863,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z403 u88 88),Z3868,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1215,Z4884,Z1215,Z1215⟩,⟨Z1996,Z5700,Z1996,Z1996⟩,⟨(R Z2757 u56 56),(R Z7058 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z603,Z4216,Z603,Z603⟩,⟨(R u60 Z1423 60),Z5030,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2196,Z6078,Z2196,Z2196⟩,⟨(R u107 Z3041 107),(R Z7303 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z158,Z3458,Z7442,Z158⟩,⟨Z921,Z4529,Z921,Z921⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5347 u90 90),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 Z2337 45),Z6552,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z309,Z3712,Z7689,Z309⟩,⟨Z1093,Z4746,Z1093,Z1093⟩,⟨Z1876,(R Z5598 u90 90),Z1876,Z1876⟩,⟨Z2575,(R Z6917 u16 16),Z2575,Z2575⟩⟩,⟨⟨(R u14 Z470 14),Z3984,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R Z1305 u90 90),(R Z4939 u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2049,Z5738,Z2049,Z2049⟩,⟨Z2780,(R (R Z7176 u16 16) u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4270,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5206,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2226 107),(R Z6236 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3139 109),(R Z7327 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),(R Z7357 u16 16),(R u65 Z27 65)⟩,⟨(R (R Z748 u16 16) u47 47),(R Z4422 u90 90),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1509,Z5250,Z1509,Z1509⟩,⟨(R u43 Z2247 43),Z6306,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z187,Z3547,(R Z7501 u88 88),Z187⟩,⟨Z989,Z4571,Z989,Z989⟩,⟨Z1742,Z5403,Z1742,Z1742⟩,⟨(R u128 Z2481 128),(R Z6771 u16 16),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z354,Z3764,Z7766,Z354⟩,⟨(R u94 Z1139 94),(R Z4827 u90 90),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1949,(R Z5627 u90 90),Z1949,Z1949⟩,⟨(R Z2651 u56 56),(R Z6959 u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u43 Z522 43),Z4062,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1385 u59 59),(R Z4983 u90 90),(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨Z2082,Z5805,Z2082,Z2082⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7225,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3326,Z7400,(R u1 Z44 1)⟩,⟨Z809,(R Z4451 u90 90),Z809,Z809⟩,⟨(R u63 Z1576 63),Z5279,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u45 Z2307 45),(R Z6402 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3613,(R Z7570 u88 88),(R u65 Z233 65)⟩,⟨Z1005,Z4628,Z1005,Z1005⟩,⟨Z1784,Z5458,Z1784,Z1784⟩,⟨(R u113 Z2514 113),Z6804,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z381,Z3830,Z381,Z381⟩,⟨(R u23 Z1161 23),Z4857,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1984,Z5667,Z1984,Z1984⟩,⟨(R u113 Z2714 113),Z6990,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z579,Z4103,Z579,Z579⟩,⟨Z1411,Z5006,Z1411,Z1411⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5997,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u60 Z2962 60),Z7270,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3418,(R Z7427 u88 88),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4489,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u63 (R u23 Z1592 23) 63),Z5319,(R u63 (R u23 Z1592 23) 63),(R u63 (R u23 Z1592 23) 63)⟩,⟨(R u109 Z2325 109),(R Z6464 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z277,Z3672,(R Z7633 u88 88),Z277⟩,⟨(R Z1037 u88 88),Z4701,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1850,Z5492,Z1850,Z1850⟩,⟨(R u49 Z2531 49),Z6872,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3876,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1255,Z4896,Z1255,Z1255⟩,⟨(R Z2021 u47 47),Z5711,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u120 Z2762 120),(R Z7065 u16 16),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z608,Z4232,Z608,Z608⟩,⟨Z1427,Z5037,Z1427,Z1427⟩,⟨Z2201,Z6120,Z2201,Z2201⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R Z7309 u16 16),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩⟩,⟨⟨⟨Z164,Z3464,Z7448,Z164⟩,⟨(R Z931 u90 90),Z4534,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5358,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2357 109),Z6564,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u23 Z317 23),Z3718,Z7695,(R u23 Z317 23)⟩,⟨Z1098,Z4773,Z1098,Z1098⟩,⟨Z1884,(R Z5602 u90 90),Z1884,Z1884⟩,⟨(R u49 Z2587 49),(R Z6922 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u14 Z476 14),(R Z3999 u90 90),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1311,Z4945,Z1311,Z1311⟩,⟨Z2054,Z5754,Z2054,Z2054⟩,⟨(R u63 (R u23 Z2802 23) 63),(R Z7184 u16 16),(R u63 (R u23 Z2802 23) 63),(R u63 (R u23 Z2802 23) 63)⟩⟩,⟨⟨(R u109 Z657 109),Z4293,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1466,Z5213,Z1466,Z1466⟩,⟨(R u107 Z2230 107),(R (R Z6246 u16 16) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3153 u127 127),(R (R Z7332 u16 16) u88 88),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3182 u30 30) u64 64),(R (R Z7338 u16 16) u88 88),(R u1 Z8 1)⟩,⟨(R Z665 u78 78),Z4322,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1490 u30 30),(R Z5235 u90 90),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2236 107),(R Z6265 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z173,Z3491,Z7464,Z173⟩,⟨(R u23 Z941 23),Z4556,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u128 Z1661 128),Z5371,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R Z2381 u78 78),(R Z6715 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z333,Z3733,Z7721,Z333⟩,⟨Z1107,Z4784,Z1107,Z1107⟩,⟨Z1889,(R Z5610 u90 90),Z1889,Z1889⟩,⟨(R u113 Z2604 113),(R Z6930 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z500,Z4012,Z500,Z500⟩,⟨Z1322,Z4955,Z1322,Z1322⟩,⟨Z2064,Z5762,Z2064,Z2064⟩,⟨(R u120 Z2819 120),Z7191,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 (R u120 Z3304 120) 128),(R Z7375 u16 16),(R u65 Z32 65)⟩,⟨Z755,(R Z4431 u90 90),Z755,Z755⟩,⟨(R u94 Z1554 94),Z5260,(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6332,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩⟩,⟨⟨Z192,Z3560,(R Z7510 u88 88),Z192⟩,⟨Z994,Z4596,Z994,Z994⟩,⟨Z1769,(R Z5435 u90 90),Z1769,Z1769⟩,⟨(R u49 Z2496 49),Z6779,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z363,Z3774,Z363,Z363⟩,⟨(R u23 Z1150 23),(R Z4832 u90 90),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1962,(R Z5638 u90 90),Z1962,Z1962⟩,⟨(R u120 Z2667 120),Z6969,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u107 Z545 107),Z4076,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1391,Z4991,Z1391,Z1391⟩,⟨(R u120 Z2087 120),Z5826,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u113 Z2934 113),Z7238,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3357,(R Z7411 u88 88),(R u65 Z65 65)⟩,⟨Z820,(R Z4464 u90 90),Z820,Z820⟩,⟨(R u63 (R u23 Z1581 23) 63),Z5290,(R u63 (R u23 Z1581 23) 63),(R u63 (R u23 Z1581 23) 63)⟩,⟨(R u109 Z2313 109),Z6422,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u14 Z255 14),Z3619,Z7584,(R u14 Z255 14)⟩,⟨Z1017,Z4652,Z1017,Z1017⟩,⟨(R u107 Z1818 107),Z5466,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2519 113),(R Z6824 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z390,Z3859,Z390,Z390⟩,⟨(R u23 Z1168 23),Z4863,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1989,Z5681,Z1989,Z1989⟩,⟨(R u113 Z2726 113),Z7010,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4192,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1416,Z5014,Z1416,Z1416⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6042,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2989,(R Z7294 u16 16),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3437,Z7434,(R u65 Z126 65)⟩,⟨Z883,Z4506,Z883,Z883⟩,⟨(R Z1619 u87 87),(R Z5340 u90 90),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 Z2330 45),(R Z6486 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3684,(R Z7647 u88 88),(R Z294 u78 78)⟩,⟨Z1042,Z4736,Z1042,Z1042⟩,⟨Z1861,(R Z5588 u90 90),Z1861,Z1861⟩,⟨(R u113 Z2552 113),Z6902,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3881,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1280,Z4926,Z1280,Z1280⟩,⟨Z2038,Z5723,Z2038,Z2038⟩,⟨(R u120 Z2771 120),(R Z7108 u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z613,Z4254,Z613,Z613⟩,⟨(R u60 Z1432 60),Z5193,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2206,(R Z6172 u16 16),Z2206,Z2206⟩,⟨Z3105,(R Z7316 u16 16),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u94 Z3193 94),(R Z7343 u16 16),(R u65 Z20 65)⟩,⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z4338,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨(R u94 Z1496 94),(R Z5239 u90 90),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u107 Z2240 107),(R Z6285 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z179,Z3498,Z7475,Z179⟩,⟨Z971,Z4564,Z971,Z971⟩,⟨(R u128 Z1670 128),Z5376,(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨Z2435,(R Z6736 u88 88),Z2435,Z2435⟩⟩,⟨⟨(R Z347 u87 87),Z3756,Z7746,(R Z347 u87 87)⟩,⟨(R Z1119 u30 30),Z4791,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u109 Z1924 109),(R Z5617 u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2614 113),Z6936,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z509 u90 90),Z4030,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1330 u30 30),Z4960,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R Z2075 u56 56),Z5769,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u128 (R u120 Z2871 120) 128),Z7198,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u128 (R (R Z3313 u124 124) u127 127) 128),(R Z7381 u16 16),(R u1 Z37 1)⟩,⟨Z767,(R Z4440 u90 90),Z767,Z767⟩,⟨(R u94 (R Z1569 u78 78) 94),Z5266,(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨(R u107 Z2273 107),Z6344,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3572,Z7526,(R u1 Z200 1)⟩,⟨Z998,Z4604,Z998,Z998⟩,⟨Z1774,Z5444,Z1774,Z1774⟩,⟨(R u113 Z2507 113),Z6787,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z372,Z3800,Z372,Z372⟩,⟨(R u23 Z1154 23),Z4839,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1968,Z5657,Z1968,Z1968⟩,⟨Z2681,(R Z6975 u88 88),Z2681,Z2681⟩⟩,⟨⟨(R u107 Z554 107),Z4084,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1399,Z4995,Z1399,Z1399⟩,⟨(R u120 Z2091 120),Z5845,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u60 Z2949 60),Z7246,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3392,Z7416,(R u65 Z69 65)⟩,⟨(R Z825 u78 78),Z4474,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u63 Z1585 63),Z5301,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u109 Z2317 109),Z6438,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u14 Z262 14),Z3635,Z7595,(R u14 Z262 14)⟩,⟨Z1024,Z4673,Z1024,Z1024⟩,⟨(R u107 Z1830 107),Z5473,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2524 49),Z6842,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3863,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u23 Z1207 23),Z4877,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1993,Z5691,Z1993,Z1993⟩,⟨Z2753,(R Z7054 u16 16),Z2753,Z2753⟩⟩,⟨⟨Z594,Z4208,Z594,Z594⟩,⟨(R u60 Z1420 60),Z5023,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2177,Z6062,Z2177,Z2177⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7299 u16 16),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨Z139,Z3454,Z7439,Z139⟩,⟨Z906,Z4520,Z906,Z906⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z5344 u90 90),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u45 Z2334 45),Z6526,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z299 u78 78),Z3707,(R Z7665 u88 88),(R Z299 u78 78)⟩,⟨(R Z1089 u87 87),Z4741,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1870,(R Z5592 u90 90),Z1870,Z1870⟩,⟨(R u113 Z2556 113),Z6907,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z459,Z3885,Z459,Z459⟩,⟨(R Z1301 u90 90),Z4932,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2046,Z5732,Z2046,Z2046⟩,⟨(R u120 Z2775 120),Z7161,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z617,(R Z4263 u90 90),Z617,Z617⟩,⟨Z1447,Z5198,Z1447,Z1447⟩,⟨(R u43 Z2218 43),(R Z6186 u88 88),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u63 (R u45 Z3119 45) 63),(R Z7321 u16 16),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 (R u94 Z3200 94) 128),(R Z7354 u16 16),(R u65 Z24 65)⟩,⟨Z741,Z4362,Z741,Z741⟩,⟨(R u94 Z1500 94),(R Z5245 u90 90),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u43 Z2244 43),Z6300,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z184,Z3531,Z7490,Z184⟩,⟨(R Z985 u87 87),Z4568,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5392,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6766 u16 16),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R Z351 u87 87),Z3761,Z7757,(R Z351 u87 87)⟩,⟨(R u94 Z1130 94),Z4808,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z1939,(R Z5623 u90 90),Z1939,Z1939⟩,⟨(R u60 Z2636 60),Z6946,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R u43 Z516 43),Z4056,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1371,(R Z4980 u90 90),Z1371,Z1371⟩,⟨Z2079,Z5781,Z2079,Z2079⟩,⟨(R u120 Z2878 120),Z7216,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3323,(R Z7393 u16 16),(R u1 Z41 1)⟩,⟨Z775,(R Z4448 u90 90),Z775,Z775⟩,⟨Z1573,Z5271,Z1573,Z1573⟩,⟨(R u45 Z2300 45),Z6362,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3579,Z7555,(R u65 Z227 65)⟩,⟨Z1002,Z4616,Z1002,Z1002⟩,⟨Z1780,Z5452,Z1780,Z1780⟩,⟨(R u113 Z2511 113),Z6796,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3816,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u23 Z1158 23),Z4849,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1979,Z5664,Z1979,Z1979⟩,⟨(R u113 Z2708 113),Z6982,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z565,Z4100,Z565,Z565⟩,⟨Z1408,Z5002,Z1408,Z1408⟩,⟨(R u120 Z2095 120),Z5976,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u60 Z2959 60),Z7254,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨Z88,Z3399,(R Z7423 u88 88),Z88⟩,⟨(R u49 (R u1 Z840 1) 49),Z4480,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u23 Z1589 23),Z5316,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2322 109),(R Z6454 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u14 Z267 14),Z3654,Z7623,(R u14 Z267 14)⟩,⟨Z1031,Z4685,Z1031,Z1031⟩,⟨Z1841,Z5483,Z1841,Z1841⟩,⟨(R u49 Z2528 49),Z6869,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z404 u88 88),Z3873,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1218,Z4887,Z1218,Z1218⟩,⟨(R Z2017 u47 47),Z5708,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R Z2758 u56 56),(R Z7061 u16 16),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z604,Z4220,Z604,Z604⟩,⟨Z1424,Z5031,Z1424,Z1424⟩,⟨Z2197,Z6094,Z2197,Z2197⟩,⟨(R u107 Z3045 107),(R Z7305 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨Z159,Z3460,Z7445,Z159⟩,⟨Z922,Z4530,Z922,Z922⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5350 u90 90),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6554,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R u23 Z310 23),Z3713,Z7691,(R u23 Z310 23)⟩,⟨(R Z1094 u87 87),Z4749,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1877,(R Z5599 u90 90),Z1877,Z1877⟩,⟨(R u49 Z2576 49),(R Z6919 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u14 Z471 14),Z3988,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1306,Z4940,Z1306,Z1306⟩,⟨Z2050,Z5741,Z2050,Z2050⟩,⟨Z2785,(R Z7177 u16 16),Z2785,Z2785⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4274,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z5209 u90 90),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2227 107),(R Z6240 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3141 109),(R Z7328 u16 16),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),(R Z7358 u16 16),(R u65 Z28 65)⟩,⟨(R (R Z749 u16 16) u47 47),(R Z4426 u90 90),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1510,Z5252,Z1510,Z1510⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6308,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩⟩,⟨⟨Z188,Z3551,(R Z7502 u88 88),Z188⟩,⟨Z990,Z4572,Z990,Z990⟩,⟨Z1754,Z5410,Z1754,Z1754⟩,⟨Z2483,(R Z6773 u16 16),Z2483,Z2483⟩⟩,⟨⟨Z356,Z3765,Z7806,Z356⟩,⟨Z1140,(R Z4828 u90 90),Z1140,Z1140⟩,⟨Z1953,(R Z5630 u90 90),Z1953,Z1953⟩,⟨(R u120 Z2660 120),Z6960,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u43 Z525 43),Z4063,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1387,(R Z4984 u90 90),Z1387,Z1387⟩,⟨(R u120 Z2083 120),Z5809,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u49 Z2902 49),(R Z7227 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3327,Z7401,(R u1 Z45 1)⟩,⟨Z810,(R Z4452 u90 90),Z810,Z810⟩,⟨(R u23 Z1577 23),Z5280,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2309 45),(R Z6404 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3614,(R Z7574 u88 88),(R u65 Z237 65)⟩,⟨Z1006,Z4630,Z1006,Z1006⟩,⟨(R u43 Z1789 43),Z5459,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2515 113),Z6812,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z383,Z3842,Z383,Z383⟩,⟨(R u23 Z1163 23),Z4859,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1985,Z5670,Z1985,Z1985⟩,⟨(R u113 Z2718 113),Z6993,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z586 u16 16),Z4104,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1412,Z5007,Z1412,Z1412⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6006,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2964,Z7274,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3432,(R Z7428 u88 88),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4491,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1599,Z5320,Z1599,Z1599⟩,⟨(R u109 Z2326 109),(R Z6466 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z283,Z3675,(R Z7635 u88 88),Z283⟩,⟨(R Z1038 u88 88),Z4702,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1853,Z5494,Z1853,Z1853⟩,⟨(R u49 Z2532 49),Z6879,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3877,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1275,Z4921,Z1275,Z1275⟩,⟨(R Z2022 u47 47),Z5712,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u120 Z2763 120),(R Z7066 u16 16),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z609,Z4234,Z609,Z609⟩,⟨(R u60 Z1428 60),Z5040,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2202,(R Z6121 u88 88),Z2202,Z2202⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),(R Z7310 u16 16),(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩⟩,⟨⟨⟨Z165,Z3465,Z7449,Z165⟩,⟨Z932,Z4536,Z932,Z932⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5361,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2358 109),Z6620,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u23 Z320 23),Z3719,Z7709,(R u23 Z320 23)⟩,⟨Z1099,Z4774,Z1099,Z1099⟩,⟨Z1885,(R Z5603 u90 90),Z1885,Z1885⟩,⟨(R u49 Z2588 49),(R Z6926 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u14 Z477 14),(R Z4000 u90 90),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1315,Z4947,Z1315,Z1315⟩,⟨Z2056,Z5755,Z2056,Z2056⟩,⟨(R u63 Z2804 63),(R Z7185 u16 16),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u109 Z659 109),Z4294,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1477,Z5214,Z1477,Z1477⟩,⟨(R u107 Z2232 107),(R (R Z6248 u16 16) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3158,(R (R Z7333 u16 16) u88 88),Z3158,Z3158⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3183 u30 30),(R (R Z7339 u16 16) u88 88),(R u1 Z12 1)⟩,⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z4330,(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨(R u94 Z1493 94),(R Z5236 u90 90),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u107 Z2237 107),(R Z6269 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z175,Z3493,Z7465,Z175⟩,⟨(R u23 Z954 23),Z4558,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u94 Z1663 94),Z5373,(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6719 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z335,Z3735,Z7728,Z335⟩,⟨Z1108,(R Z4786 u90 90),Z1108,Z1108⟩,⟨Z1890,(R Z5611 u90 90),Z1890,Z1890⟩,⟨(R u113 Z2605 113),Z6933,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4016,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1323,Z4956,Z1323,Z1323⟩,⟨Z2067,Z5763,Z2067,Z2067⟩,⟨(R (R Z2839 u87 87) u127 127),Z7192,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 (R u120 Z3305 120) 128),(R Z7377 u16 16),(R u65 Z34 65)⟩,⟨Z756,(R Z4432 u90 90),Z756,Z756⟩,⟨(R u94 Z1560 94),Z5261,(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u107 Z2269 107),Z6334,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z193,Z3561,Z7512,Z193⟩,⟨Z995,Z4598,Z995,Z995⟩,⟨Z1770,(R Z5437 u90 90),Z1770,Z1770⟩,⟨(R u49 Z2499 49),(R Z6781 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z365,Z3793,Z365,Z365⟩,⟨(R u23 Z1151 23),(R Z4833 u90 90),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1964,(R Z5641 u90 90),Z1964,Z1964⟩,⟨Z2670,(R Z6971 u88 88),Z2670,Z2670⟩⟩,⟨⟨(R u107 Z547 107),Z4078,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1393,Z4992,Z1393,Z1393⟩,⟨Z2088,Z5830,Z2088,Z2088⟩,⟨(R u113 Z2937 113),Z7240,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3359,Z7412,(R u65 Z66 65)⟩,⟨Z821,Z4470,Z821,Z821⟩,⟨(R u63 Z1582 63),Z5293,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u109 Z2314 109),Z6426,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u14 Z256 14),Z3620,Z7586,(R u14 Z256 14)⟩,⟨Z1018,Z4654,Z1018,Z1018⟩,⟨(R u107 Z1819 107),Z5467,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2521 113),Z6833,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z392,Z3860,Z392,Z392⟩,⟨(R u23 Z1203 23),Z4866,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1990,Z5682,Z1990,Z1990⟩,⟨Z2731,Z7012,Z2731,Z2731⟩⟩,⟨⟨(R Z591 u16 16),(R Z4202 u90 90),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 Z1417 60),Z5015,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2155,Z6046,Z2155,Z2155⟩,⟨(R Z2993 u124 124),(R (R Z7295 u16 16) u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3439,Z7436,(R u65 Z127 65)⟩,⟨Z894,Z4508,Z894,Z894⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5341 u90 90),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u45 Z2331 45),Z6494,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3688,(R Z7648 u88 88),(R Z295 u78 78)⟩,⟨(R u23 Z1044 23),(R Z4738 u90 90),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1862,(R Z5589 u90 90),Z1862,Z1862⟩,⟨(R u113 Z2553 113),Z6904,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3882,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1292,Z4927,Z1292,Z1292⟩,⟨Z2041,Z5726,Z2041,Z2041⟩,⟨(R u120 Z2772 120),(R Z7112 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z614,Z4256,Z614,Z614⟩,⟨(R u60 Z1433 60),(R Z5195 u90 90),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u43 Z2212 43),Z6174,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u63 (R u45 Z3108 45) 63),(R Z7317 u16 16),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3196 128),(R Z7345 u16 16),(R u65 Z21 65)⟩,⟨(R (R u14 Z696 14) u30 30),Z4350,(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨(R u94 Z1497 94),(R Z5240 u90 90),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u107 Z2241 107),(R Z6288 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z180,Z3501,Z7477,Z180⟩,⟨Z982,Z4565,Z982,Z982⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5377,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6742,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩⟩,⟨⟨Z348,Z3758,Z7749,Z348⟩,⟨(R Z1121 u30 30),(R Z4800 u90 90),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u109 Z1925 109),(R Z5618 u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2616 113),Z6938,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4032,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R Z1333 u30 30),Z4961,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2076,Z5772,Z2076,Z2076⟩,⟨(R u120 Z2872 120),Z7200,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3318,(R Z7383 u16 16),(R u1 Z38 1)⟩,⟨Z772,(R Z4441 u90 90),Z772,Z772⟩,⟨(R u94 (R (R Z1570 u78 78) u90 90) 94),Z5268,(R u94 (R (R Z1570 u78 78) u90 90) 94),(R u94 (R (R Z1570 u78 78) u90 90) 94)⟩,⟨(R u107 Z2275 107),Z6350,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u65 Z221 65),Z3574,Z7527,(R u65 Z221 65)⟩,⟨Z999,Z4613,Z999,Z999⟩,⟨Z1775,Z5445,Z1775,Z1775⟩,⟨(R u113 Z2508 113),Z6788,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3810,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u23 Z1155 23),Z4843,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1973,Z5658,Z1973,Z1973⟩,⟨(R u49 Z2682 49),(R Z6976 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z556 107),Z4088,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1403,Z4996,Z1403,Z1403⟩,⟨(R u120 Z2092 120),Z5855,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u60 Z2950 60),Z7249,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3393,Z7417,(R u65 Z70 65)⟩,⟨(R Z826 u78 78),Z4475,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u23 Z1586 23),Z5305,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2319 109),Z6440,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z263,Z3639,Z7608,Z263⟩,⟨Z1025,Z4674,Z1025,Z1025⟩,⟨Z1833,Z5475,Z1833,Z1833⟩,⟨(R u49 Z2525 49),Z6843,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z401,Z3864,Z401,Z401⟩,⟨(R u23 Z1209 23),Z4878,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1994,Z5693,Z1994,Z1994⟩,⟨Z2754,(R Z7055 u16 16),Z2754,Z2754⟩⟩,⟨⟨Z596,Z4210,Z596,Z596⟩,⟨Z1421,Z5024,Z1421,Z1421⟩,⟨Z2178,Z6070,Z2178,Z2178⟩,⟨(R Z2997 u90 90),(R Z7301 u16 16),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩⟩,⟨⟨⟨Z141,Z3455,Z7440,Z141⟩,⟨Z907,Z4524,Z907,Z907⟩,⟨Z1625,(R Z5345 u90 90),Z1625,Z1625⟩,⟨(R u45 Z2335 45),Z6528,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z300,Z3708,(R Z7683 u88 88),Z300⟩,⟨(R Z1090 u87 87),Z4742,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1873,(R Z5593 u90 90),Z1873,Z1873⟩,⟨(R u113 Z2557 113),Z6913,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u14 Z460 14),Z3886,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R Z1302 u90 90),Z4935,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2047,Z5733,Z2047,Z2047⟩,⟨(R u120 Z2776 120),(R Z7173 u16 16),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z618,(R Z4264 u90 90),Z618,Z618⟩,⟨Z1456,Z5202,Z1456,Z1456⟩,⟨(R u43 Z2223 43),Z6218,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R Z7322 u16 16),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u94 Z3202 94),(R Z7355 u16 16),(R u65 Z25 65)⟩,⟨(R (R Z746 u16 16) u47 47),Z4363,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u94 Z1501 94),Z5247,(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6302 u88 88),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩⟩,⟨⟨Z185,Z3545,Z7491,Z185⟩,⟨Z986,Z4569,Z986,Z986⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5395,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z6767 u16 16) u88 88),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R Z352 u87 87),Z3762,Z7759,(R Z352 u87 87)⟩,⟨Z1131,Z4811,Z1131,Z1131⟩,⟨Z1943,(R Z5625 u90 90),Z1943,Z1943⟩,⟨(R u60 Z2642 60),Z6949,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u43 Z519 43),Z4058,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1382 u59 59),(R Z4981 u90 90),(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨Z2080,Z5791,Z2080,Z2080⟩,⟨(R u128 (R u120 Z2880 120) 128),Z7217,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3324,(R Z7395 u16 16),(R u1 Z42 1)⟩,⟨Z776,(R Z4449 u90 90),Z776,Z776⟩,⟨(R u23 Z1574 23),Z5272,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 Z2301 45),Z6364,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3589,(R Z7567 u88 88),(R u65 Z231 65)⟩,⟨Z1003,Z4624,Z1003,Z1003⟩,⟨Z1781,Z5454,Z1781,Z1781⟩,⟨(R u113 Z2512 113),Z6800,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3817,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u23 Z1159 23),Z4853,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1981,Z5665,Z1981,Z1981⟩,⟨(R u113 Z2712 113),Z6984,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z568,Z4101,Z568,Z568⟩,⟨Z1409,Z5003,Z1409,Z1409⟩,⟨Z2097,Z5978,Z2097,Z2097⟩,⟨(R u60 Z2960 60),Z7255,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3415,(R Z7424 u88 88),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4482,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u23 Z1590 23) 63),Z5317,(R u63 (R u23 Z1590 23) 63),(R u63 (R u23 Z1590 23) 63)⟩,⟨(R u109 Z2323 109),(R Z6456 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z270,Z3656,Z7628,Z270⟩,⟨Z1035,Z4687,Z1035,Z1035⟩,⟨Z1847,Z5486,Z1847,Z1847⟩,⟨(R u49 Z2529 49),Z6870,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z405 u88 88),Z3874,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1227 u56 56),Z4889,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R Z2018 u47 47),Z5709,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2759,(R Z7062 u16 16),Z2759,Z2759⟩⟩,⟨⟨Z605,Z4224,Z605,Z605⟩,⟨Z1425,Z5034,Z1425,Z1425⟩,⟨Z2199,Z6117,Z2199,Z2199⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7307 u16 16),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z161,Z3462,Z7446,Z161⟩,⟨Z928,Z4531,Z928,Z928⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5352,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6556,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨(R u23 Z314 23),Z3715,Z7693,(R u23 Z314 23)⟩,⟨Z1095,(R Z4771 u90 90),Z1095,Z1095⟩,⟨Z1879,(R Z5600 u90 90),Z1879,Z1879⟩,⟨(R u49 Z2578 49),(R (R Z6920 u16 16) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u14 Z472 14),(R Z3997 u90 90),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1309,Z4942,Z1309,Z1309⟩,⟨Z2051,Z5745,Z2051,Z2051⟩,⟨Z2787,(R Z7178 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4276,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R Z1464 u124 124),Z5210,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2228 107),(R Z6242 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3150 109),(R Z7329 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R Z7359 u16 16),(R u65 Z29 65)⟩,⟨(R Z750 u47 47),(R Z4428 u90 90),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1518,Z5253,Z1518,Z1518⟩,⟨(R u43 Z2249 43),Z6310,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z189,Z3553,(R Z7504 u88 88),Z189⟩,⟨Z991,Z4582,Z991,Z991⟩,⟨Z1755,(R Z5431 u90 90),Z1755,Z1755⟩,⟨(R u49 Z2490 49),(R Z6775 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z357,Z3767,Z7815,Z357⟩,⟨(R u94 Z1141 94),(R Z4829 u90 90),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z1955,(R Z5632 u90 90),Z1955,Z1955⟩,⟨(R u120 Z2661 120),Z6961,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4070 u90 90),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1388,(R Z4985 u90 90),Z1388,Z1388⟩,⟨Z2084,Z5817,Z2084,Z2084⟩,⟨(R u113 Z2921 113),(R Z7228 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3328,Z7405,(R u65 Z62 65)⟩,⟨Z811,(R Z4461 u90 90),Z811,Z811⟩,⟨Z1578,Z5283,Z1578,Z1578⟩,⟨(R u45 Z2310 45),Z6406,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3615,(R Z7576 u88 88),(R u65 Z239 65)⟩,⟨Z1007,Z4632,Z1007,Z1007⟩,⟨(R u43 Z1793 43),Z5462,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2516 113),Z6814,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z384,Z3847,Z384,Z384⟩,⟨(R u23 Z1164 23),Z4860,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1986,Z5674,Z1986,Z1986⟩,⟨(R u113 Z2719 113),Z6996,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4114,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1413,Z5010,Z1413,Z1413⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6008,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2965,Z7281,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3433,(R Z7429 u88 88),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4492,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1601,Z5321,Z1601,Z1601⟩,⟨(R u109 Z2327 109),(R Z6476 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z285,Z3677,(R Z7639 u88 88),Z285⟩,⟨Z1039,Z4703,Z1039,Z1039⟩,⟨Z1856,Z5497,Z1856,Z1856⟩,⟨(R u113 Z2549 113),(R Z6885 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3878,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1276,Z4922,Z1276,Z1276⟩,⟨Z2026,Z5715,Z2026,Z2026⟩,⟨(R u120 Z2764 120),Z7071,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z610,Z4236,Z610,Z610⟩,⟨(R u60 Z1429 60),Z5042,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2203,(R Z6124 u88 88),Z2203,Z2203⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),(R Z7312 u16 16),(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩⟩,⟨⟨⟨Z166,Z3467,Z7450,Z166⟩,⟨(R Z933 u90 90),Z4546,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u94 Z1652 94),Z5363,(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u109 Z2360 109),Z6624,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z328,Z3721,Z7710,Z328⟩,⟨Z1101,Z4778,Z1101,Z1101⟩,⟨Z1886,(R Z5606 u90 90),Z1886,Z1886⟩,⟨(R u49 Z2591 49),(R Z6927 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u14 Z478 14),Z4004,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1316,Z4950,Z1316,Z1316⟩,⟨Z2058,Z5756,Z2058,Z2058⟩,⟨(R u63 (R u23 Z2805 23) 63),(R Z7186 u16 16),(R u63 (R u23 Z2805 23) 63),(R u63 (R u23 Z2805 23) 63)⟩⟩,⟨⟨(R u109 Z660 109),Z4295,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1487 u30 30),Z5216,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u107 Z2233 107),(R Z6252 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3179 u64 64),(R (R Z7335 u16 16) u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37973 ok37973)
