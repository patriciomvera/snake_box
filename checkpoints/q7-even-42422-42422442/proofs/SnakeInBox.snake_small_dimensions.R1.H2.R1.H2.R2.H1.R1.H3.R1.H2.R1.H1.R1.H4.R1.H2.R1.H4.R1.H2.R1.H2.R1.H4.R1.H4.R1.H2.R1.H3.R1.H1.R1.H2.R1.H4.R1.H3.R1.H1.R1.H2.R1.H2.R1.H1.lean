import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s39955 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277117) (lf 1044949475108126776) (lf 90117)) (node (lf 8707709976289488437388) (lf 1117024662070427760) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8560262138234951729288) (lf 8855364999165921312826) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803303) (lf 10738532360) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 109960357789828) (lf 3260781) (lf 109960357789828) (lf 109960357789828)) (node (lf 16443220133) (lf 1117004865827602462) (lf 16443220133) (lf 16443220133)) (node (lf 132505178579145) (lf 9150539935839179931724) (lf 132505178579145) (lf 132505178579145)) (node (lf 1080995317913796814) (lf 10738581518) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14295408773) (lf 102265520603176) (lf 14295408773) (lf 14295408773)) (node (lf 9224227824150620029098) (lf 1080976068271767592) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101272265) (lf 14161133582) (lf 15101272265) (lf 15101272265)) (node (lf 8121147447) (lf 855781796473192498) (lf 8121147447) (lf 8121147447))) (node (node (lf 1315106069256880132) (lf 927843788759089210) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 869299194305118384) (lf 1117024660526923888) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925349) (lf 116012436881464) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 8707655927592038826022) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3375433) (lf 127555966140476) (lf 1597579)) (node (lf 7449600039) (lf 100067101294622) (lf 7449600039) (lf 7449600039)) (node (lf 42336231399437) (lf 8265042170506912530496) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742763) (lf 936845488643506184) (lf 7315742763) (lf 7315742763))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015777091735) (lf 1135043453861691422) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 9150593983432754987092) (lf 1744981) (lf 1744981)) (node (lf 132507192074417) (lf 13959806990) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10330573028832359645192) (lf 138551552344104) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 12685107373) (lf 900819992575541302) (lf 12685107373) (lf 12685107373)) (node (lf 2056413) (lf 129756533358700) (lf 2056413) (lf 2056413)) (node (lf 13872496543862660726840) (lf 12751994942) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 57727112241189) (lf 927847087293972544) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115941660810297348) (lf 8855301946572114755638) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 12617244732) (lf 7852597349) (lf 7852597349)) (node (lf 3375377) (lf 8707664936990316838954) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000343173) (lf 3490127) (lf 15570960488) (lf 10000343173)) (node (lf 132504104607917) (lf 954863182198259742) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510062301325) (lf 8855392024062220468288) (lf 121510062301325) (lf 121510062301325)) (node (lf 13429788193594314408036) (lf 13959757832) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 647183) (lf 13086556190) (lf 647183) (lf 647183)) (node (lf 1515577) (lf 927841584031383592) (lf 1515577) (lf 1515577)) (node (lf 680007) (lf 950360685572194312) (lf 680007) (lf 680007)) (node (lf 16577880243) (lf 828752502127525924) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805747853) (lf 123158389948512) (lf 10805747853) (lf 10805747853)) (node (lf 4362592311) (lf 1135009372222488634) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 950360687585460262) (lf 15101305045) (lf 15101305045)) (node (lf 2072827) (lf 6936723459416915230756) (lf 2072827) (lf 2072827))) (node (node (lf 57728185999369) (lf 954873085252239432) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893181639) (lf 8265096208204882935862) (lf 13893181639) (lf 13893181639)) (node (lf 16443547845) (lf 1071986467847127148) (lf 16443547845) (lf 16443547845)) (node (lf 3408159) (lf 8707691961886615994416) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355786375) (lf 3375457) (lf 13355786375) (lf 13355786375)) (node (lf 16308986035) (lf 927847081589604382) (lf 16308986035) (lf 16308986035)) (node (lf 131405666967755) (lf 9150512912042392404040) (lf 131405666967755) (lf 131405666967755)) (node (lf 9298240007368016167116) (lf 8707691942095406694412) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 149536802701320) (lf 123156241842206) (lf 149536802701320) (lf 149536802701320)) (node (lf 136352328261814) (lf 918839882200645672) (lf 136352328261814) (lf 136352328261814)) (node (lf 2023575) (lf 1044951121422778380) (lf 2023575) (lf 2023575)) (node (lf 16980549875) (lf 846770199171924010) (lf 16980549875) (lf 16980549875))) (node (node (lf 10551960982613777367054) (lf 954870335600754742) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738222010417) (lf 927853684967718988) (lf 35738222010417) (lf 35738222010417)) (node (lf 1585320401457348696) (lf 116012436815920) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 114852565098911132447113276) (lf 104464611000356) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 130304007577771) (lf 954876383787122766) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455614661) (lf 9150449853951027707962) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911015) (lf 936826796945555464) (lf 16040911015) (lf 16040911015)) (node (lf 3260715) (lf 8707908134668730171440) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 127555697705016) (lf 77978150488493595035746308)) (node (lf 7449485355) (lf 11543052318) (lf 7449485355) (lf 7449485355)) (node (lf 5302231115) (lf 8855392020763685584954) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388489) (lf 90169080578056) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 1098981675520901268) (lf 1080977167783411742) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1080978823360118984) (lf 9298167931624653324364) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856913457) (lf 93468018163726) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 188423) (lf 109962102112296) (lf 188423) (lf 188423)) (node (lf 1548349) (lf 1008922871206674472) (lf 1548349) (lf 1548349)) (node (lf 761931) (lf 950360686377500692) (lf 761931) (lf 761931)) (node (lf 16712130743) (lf 855785095008075832) (lf 16712130743) (lf 16712130743))) (node (node (lf 1368103) (lf 1008908582051905594) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 7379535399074901999670) (lf 1597507) (lf 1597507)) (node (lf 1990887) (lf 1071972722139840568) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 6936804525309719674918) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 3490121) (lf 936856487383826494) (lf 1089541)) (node (lf 11142328850567661928462) (lf 112161729380382) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 12249124496039062568972) (lf 7600977398250670227520) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16846266603) (lf 8560090965708674318344) (lf 16846266603) (lf 16846266603))) (node (node (lf 13758472331) (lf 3539321) (lf 13758472331) (lf 13758472331)) (node (lf 105015642841255) (lf 109962706092072) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762089264516544363790356) (lf 9150666047623862812768) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057660081) (lf 134149948997646) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2080595987) (lf 107214598930486) (lf 2080595987) (lf 2080595987)) (node (lf 16980123837) (lf 1008906383632629814) (lf 16980123837) (lf 16980123837)) (node (lf 1728667) (lf 1310815) (lf 1728667) (lf 1728667)) (node (lf 136905641238713) (lf 1062977066146562152) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 31338833174537) (lf 1008913531800387648) (lf 31338833174537) (lf 31338833174537)) (node (lf 112713432342661) (lf 7822320307239519846454) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 116012436979780) (lf 7315693637) (lf 7315693637)) (node (lf 3490065) (lf 8707709972986590625834) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074117765) (lf 3424597) (lf 16376266868) (lf 11074117765)) (node (lf 131954281685164) (lf 1135007169977434142) (lf 131954281685164) (lf 131954281685164)) (node (lf 130306960629901) (lf 9150593972437638709312) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639725) (lf 134149546344456) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 113259295359110) (lf 13087637534) (lf 113259295359110) (lf 113259295359110)) (node (lf 3825655849) (lf 1116992771199516712) (lf 3825655849) (lf 3825655849)) (node (lf 581655) (lf 1062965519663857672) (lf 581655) (lf 581655)) (node (lf 68727597867123) (lf 765703206855852070) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14832377997) (lf 136350985904248) (lf 14832377997) (lf 14832377997)) (node (lf 34638576148511) (lf 954868685662224448) (lf 34638576148511) (lf 34638576148511)) (node (lf 14832804045) (lf 116012436733990) (lf 14832804045) (lf 14832804045)) (node (lf 2056435) (lf 6567806592340562624548) (lf 2056435) (lf 2056435))) (node (node (lf 3959775243) (lf 1117002669690388552) (lf 3959775243) (lf 3959775243)) (node (lf 13893165191) (lf 8855446061760190873654) (lf 13893165191) (lf 13893165191)) (node (lf 7449944167) (lf 15973638254) (lf 7449944167) (lf 7449944167)) (node (lf 3522847) (lf 8560136023695180660784) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3490145) (lf 11208417415) (lf 11208417415)) (node (lf 12416606357) (lf 1116998268757737502) (lf 12416606357) (lf 12416606357)) (node (lf 1071971074416656582) (lf 9298113886230101524552) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9298240007367613317292) (lf 127552744914956) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3422773267) (lf 136347495194654) (lf 3422773267) (lf 3422773267)) (node (lf 67624193466427) (lf 1080969471201902632) (lf 67624193466427) (lf 67624193466427)) (node (lf 5973385289) (lf 950340894765252622) (lf 5973385289) (lf 5973385289)) (node (lf 16980582645) (lf 801737501433020464) (lf 16980582645) (lf 16980582645))) (node (node (lf 303139) (lf 1080971125167358006) (lf 303139) (lf 303139)) (node (lf 1441187619047702576) (lf 1117004869317623884) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1013430876934635680) (lf 950360688390766642) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 1139548161054703804) (lf 134151425392676) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 130304812884139) (lf 1135020366734786638) (lf 130304812884139) (lf 130304812884139)) (node (lf 119311039013061) (lf 7822320309438543102010) (lf 119311039013061) (lf 119311039013061)) (node (lf 1908841) (lf 81372987424776) (lf 1908841) (lf 1908841)) (node (lf 3162419) (lf 130853695766576) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 134152767569976) (lf 1335429)) (node (lf 7449485327) (lf 109955994943518) (lf 7449485327) (lf 7449485327)) (node (lf 13893214411) (lf 9150593969139103825978) (lf 13893214411) (lf 13893214411)) (node (lf 1117024664621465828) (lf 8560036922513145774088) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9597722763) (lf 3482023) (lf 9597722763) (lf 9597722763)) (node (lf 31339772796967) (lf 1080980466318344222) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728595) (lf 8855392031758801862734) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992432) (lf 936849887092736014) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12282159239) (lf 116561319460904) (lf 12282159239) (lf 12282159239)) (node (lf 173731159187514) (lf 1080987063388209192) (lf 173731159187514) (lf 173731159187514)) (node (lf 680011) (lf 1071972719723921428) (lf 680011) (lf 680011)) (node (lf 2023607) (lf 12349341752) (lf 2023607) (lf 2023607))) (node (node (lf 100066766635142) (lf 1116994973108994106) (lf 100066766635142) (lf 100066766635142)) (node (lf 1614019) (lf 8855274924974350483510) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 950367286131720252) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 8560145025396877279270) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3440973) (lf 129755123646526) (lf 4630585349)) (node (lf 7583703081) (lf 131952938975262) (lf 7583703081) (lf 7583703081)) (node (lf 114912724082829) (lf 9150503900445091135552) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 936852085713371144) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891447050372) (lf 3416479) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015642742935) (lf 123156845821992) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406084) (lf 116010825539640) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8892402629997261095088) (lf 1062937482922655764) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1269899) (lf 107215270019136) (lf 1269899) (lf 1269899)) (node (lf 1548461) (lf 864793394579767354) (lf 1548461) (lf 1548461)) (node (lf 1126020867216195738) (lf 1044951123033391140) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 1121531563521933496) (lf 1071986464424575084) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 26940786647049) (lf 1116998271643877440) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670172896167502018) (lf 7822338321638029361206) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 14161576004) (lf 6778560549) (lf 6778560549)) (node (lf 3293461) (lf 104465013653546) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221798021) (lf 3424599) (lf 134155988795496) (lf 13221798021)) (node (lf 11289668611578869858322) (lf 927843783054671902) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8707854109071898132620) (lf 9298276011418640646208) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057823917) (lf 6493920523659648335884) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1006739465) (lf 107214866432030) (lf 1006739465) (lf 1006739465)) (node (lf 66524816023593) (lf 918836583665713192) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777863) (lf 950340894631034892) (lf 1777863) (lf 1777863)) (node (lf 68727597867093) (lf 846768000148668454) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 990879889287708812) (lf 138550008840259) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12953575611) (lf 1135012670757371968) (lf 12953575611) (lf 12953575611)) (node (lf 1810637) (lf 1098994318696153126) (lf 1810637) (lf 1810637)) (node (lf 16846250171) (lf 8560081973902582349860) (lf 16846250171) (lf 16846250171))) (node (node (lf 129205167038635) (lf 954875282128011340) (lf 129205167038635) (lf 129205167038635)) (node (lf 40136939708425) (lf 9298239977124063477814) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927751) (lf 720654014831771656) (lf 7449927751) (lf 7449927751)) (node (lf 3309861) (lf 104465416306736) (lf 3309861) (lf 3309861)))) (node (node (node (lf 73735) (lf 3228003) (lf 73735) (lf 73735)) (node (lf 16443138197) (lf 1008916274136809502) (lf 16443138197) (lf 16443138197)) (node (lf 1071970524325265550) (lf 9298239987019668127816) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7584211023) (lf 765699907113009166) (lf 7584211023) (lf 7584211023))) (node (node (lf 5704425491) (lf 138549404860446) (lf 5704425491) (lf 5704425491)) (node (lf 34638576115755) (lf 927851479636181032) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120967257) (lf 950360685974847502) (lf 8120967257) (lf 8120967257)) (node (lf 139104664461525) (lf 882802294725836848) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1351843) (lf 864793393975787578) (lf 1351843) (lf 1351843)) (node (lf 106115691421873) (lf 1135020367338766414) (lf 106115691421873) (lf 106115691421873)) (node (lf 876645) (lf 1044951123972915250) (lf 876645) (lf 876645)) (node (lf 1139544861982818492) (lf 7231889380094826070054) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 130304007577741) (lf 1117009268907638868) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595131529) (lf 9298059835337991585850) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642281) (lf 801728703729385480) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326259) (lf 103366038880306) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 936856487249608764) (lf 1335431)) (node (lf 4228210703) (lf 123151745089566) (lf 4228210703) (lf 4228210703)) (node (lf 13893197963) (lf 9298276008120105762874) (lf 13893197963) (lf 13893197963)) (node (lf 1117024664621449416) (lf 936842190108573704) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 11476787339) (lf 3228021) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407757334) (lf 1117015860944044062) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1745107) (lf 9298167932724164952142) (lf 1745107) (lf 1745107)) (node (lf 132507192107241) (lf 104463134605326) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3825377289) (lf 123158389325864) (lf 3825377289) (lf 3825377289)) (node (lf 12953559227) (lf 1135039055815114792) (lf 12953559227) (lf 12953559227)) (node (lf 1007643) (lf 116010289201200) (lf 1007643) (lf 1007643)) (node (lf 13872496543863466164312) (lf 1044938478381236284) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1035927981061849222) (lf 900825489529700416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 46734412161093) (lf 7527136373262611120182) (lf 46734412161093) (lf 46734412161093)) (node (lf 1597603) (lf 1071972722408276028) (lf 1597603) (lf 1597603)) (node (lf 3178765) (lf 130853024677926) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483200005) (lf 3359055) (lf 129755526299716) (lf 2483200005)) (node (lf 4362477609) (lf 864791188308672542) (lf 4362477609) (lf 4362477609)) (node (lf 121510062301381) (lf 8855365002464456196160) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023324234301610) (lf 936856483759947784) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2080497671) (lf 3539325) (lf 2080497671) (lf 2080497671)) (node (lf 9076653869361651925142) (lf 837769590141796392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002017000365523092) (lf 950349690455752712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1990771) (lf 129752305074196) (lf 1990771) (lf 1990771))) (node (node (lf 10805797013) (lf 116561320181844) (lf 10805797013) (lf 10805797013)) (node (lf 1564735) (lf 954865387127341114) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 14161313828) (lf 8389402717) (lf 8389402717)) (node (lf 1121530463204868280) (lf 16375873652) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 57727112224777) (lf 1135012667535679552) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172895966150788) (lf 9298077847537477845046) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 1062977069569114216) (lf 15638241445) (lf 15638241445)) (node (lf 3473689) (lf 134151828045866) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4764803079) (lf 3440987) (lf 4764803079) (lf 4764803079)) (node (lf 12550856883) (lf 1116994970222805022) (lf 12550856883) (lf 12550856883)) (node (lf 12322920488879339946054) (lf 9150503904843137646664) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104127590605) (lf 91268860657676) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 149534520999944) (lf 112161125400606) (lf 149534520999944) (lf 149534520999944)) (node (lf 12953526455) (lf 1080966172666970152) (lf 12953526455) (lf 12953526455)) (node (lf 2023635) (lf 950360685840629772) (lf 2023635) (lf 2023635)) (node (lf 139104933028083) (lf 11141382182) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 990895282853150860) (lf 878307492667850806) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1581121) (lf 1008916279237279816) (lf 1581121) (lf 1581121)) (node (lf 778271) (lf 950360688256548912) (lf 778271) (lf 778271)) (node (lf 68727329235005) (lf 101166076067876) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8633913990596238000266) (lf 1080976073842098252) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12101460469257547055112) (lf 7600923351756606799930) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15638257863) (lf 6493893499862860808200) (lf 15638257863) (lf 15638257863)) (node (lf 3457321) (lf 1044949474571255856) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4899282953) (lf 3309929) (lf 4899282953) (lf 4899282953)) (node (lf 12416491669) (lf 927853678659469342) (lf 12416491669) (lf 12416491669)) (node (lf 123709085573321) (lf 9150512914241415659596) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192058063) (lf 846764700405825550) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14295408787) (lf 100059182333987) (lf 14295408787) (lf 14295408787)) (node (lf 105015911276715) (lf 1117002666804314152) (lf 105015911276715) (lf 105015911276715)) (node (lf 991321) (lf 1044951121556996110) (lf 991321) (lf 991321)) (node (lf 9298276040563618513108) (lf 1071953479075741744) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1351717) (lf 900827140340645946) (lf 1351717) (lf 1351717)) (node (lf 106115691323553) (lf 1135023665873649748) (lf 106115691323553) (lf 106115691323553)) (node (lf 876611) (lf 14161428530) (lf 876611) (lf 876611)) (node (lf 16779231422) (lf 7010555472807673069606) (lf 16779231422) (lf 16779231422))) (node (node (lf 8707709976289488486564) (lf 1117015865977405536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107668906121) (lf 8855355991966666555450) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807456308923179341512744) (lf 114359947821064) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178809) (lf 134152364916786) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 1062963873617641528) (lf 155653)) (node (lf 3288686631) (lf 1135039058432458864) (lf 3288686631) (lf 3288686631)) (node (lf 8560262142083443769480) (lf 9150512904345811009594) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789404873) (lf 6125057697579801018376) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 109960357789828) (lf 3309933) (lf 109960357789828) (lf 109960357789828)) (node (lf 16443023509) (lf 1135019264605519902) (lf 16443023509) (lf 16443023509)) (node (lf 132506252353741) (lf 9298113888429124780108) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 90169483231246) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 107214866432040) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029082) (lf 1117004865827602472) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711950553) (lf 950349691261059092) (lf 16711950553) (lf 16711950553)) (node (lf 16712130803) (lf 1044932980823097394) (lf 16712130803) (lf 16712130803))) (node (node (lf 11611185285) (lf 927843783054745658) (lf 11611185285) (lf 11611185285)) (node (lf 869299194305118368) (lf 1135039059036438640) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990885) (lf 1044951124375568440) (lf 1990885) (lf 1990885)) (node (lf 3227907) (lf 9002803832771928522790) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3408201) (lf 129754989428796) (lf 1335443)) (node (lf 7449403407) (lf 102266124582942) (lf 7449403407) (lf 7449403407)) (node (lf 59928551661581) (lf 8855337980866691924032) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255266859) (lf 8560081958509419560968) (lf 8255266859) (lf 8255266859))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 135802505339063) (lf 100067101294632) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327672045637) (lf 9150666041026793046100) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507191877809) (lf 127552879132686) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1261056277933637640) (lf 100067101294627) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 16980091067) (lf 918834391085056054) (lf 16980091067) (lf 16980091067)) (node (lf 1810587) (lf 130856044986478) (lf 1810587) (lf 1810587)) (node (lf 13872496542763149099064) (lf 13154648132) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 31339370061863) (lf 927848738507571264) (lf 31339370061863) (lf 31339370061863)) (node (lf 97926681115943859833552900) (lf 9150449851752004452406) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 1071972722542493758) (lf 7047258181) (lf 7047258181)) (node (lf 3408145) (lf 97867943788586) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074084997) (lf 3539279) (lf 1071986467645800556) (lf 11074084997)) (node (lf 12886352044) (lf 1008906378532012062) (lf 12886352044) (lf 12886352044)) (node (lf 130306155323533) (lf 9150539929242110165056) (lf 130306155323533) (lf 130306155323533)) (node (lf 13429734148749317144652) (lf 9003056017858387312648) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5301854223) (lf 11543011358) (lf 5301854223) (lf 5301854223)) (node (lf 35737953558569) (lf 954863182198259752) (lf 35737953558569) (lf 35737953558569)) (node (lf 974931) (lf 950362884595482632) (lf 974931) (lf 974931)) (node (lf 16846315699) (lf 846766900637040676) (lf 16846315699) (lf 16846315699))) (node (node (lf 12684894357) (lf 131952939393136) (lf 12684894357) (lf 12684894357)) (node (lf 35738356211743) (lf 900825490133680192) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305037) (lf 950362886608748582) (lf 15101305037) (lf 15101305037)) (node (lf 16980599027) (lf 7010510435711887654948) (lf 16980599027) (lf 16980599027))) (node (node (lf 89464347790445215167578120) (lf 1008916278633300040) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 15503794375) (lf 8855392018564662329398) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 1099008065611399276) (lf 16443547813) (lf 16443547813)) (node (lf 3440927) (lf 101166881374256) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134610055) (lf 3408225) (lf 10134610055) (lf 10134610055)) (node (lf 8929061901273685835922) (lf 954868679756480542) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858300559) (lf 9298086864632337252424) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298240007368016167084) (lf 936852085981806604) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1812111379) (lf 123158389325854) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 927847081589604392) (lf 1531963) (lf 1531963)) (node (lf 1108004269683425430) (lf 1062965519932293132) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 16443662549) (lf 855777398426681386) (lf 16443662549) (lf 16443662549))) (node (node (lf 86441664369572064459407374) (lf 1008906383028650038) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11806208975238779568176) (lf 954875282731991116) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 193520556818520) (lf 1062965522348212272) (lf 193520556818520) (lf 193520556818520)) (node (lf 14020088509751603462204) (lf 13959987236) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 103915460059301) (lf 1008919579315667022) (lf 103915460059301) (lf 103915460059301)) (node (lf 110514274869385) (lf 9298023806540972556346) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 8559928836122088685576) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 127555160834096) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3473729) (lf 9003074058645175894072) (lf 1106053)) (node (lf 3288653839) (lf 100059182333982) (lf 3288653839) (lf 3288653839)) (node (lf 7181279307) (lf 9150539925943575281722) (lf 7181279307) (lf 7181279307)) (node (lf 136904835899593) (lf 6494001586253917896712) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1006739467) (lf 3375473) (lf 1006739467) (lf 1006739467)) (node (lf 1098981675118133396) (lf 1117005965339246622) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1080987069898670284) (lf 9150666036628746534988) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129722695729) (lf 936845489046159374) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 450583) (lf 109964249595944) (lf 450583) (lf 450583)) (node (lf 68723839311931) (lf 1080980466318344232) (lf 68723839311931) (lf 68723839311931)) (node (lf 1007709) (lf 950362885400789012) (lf 1007709) (lf 1007709)) (node (lf 2023667) (lf 1044936279357980728) (lf 2023667) (lf 2023667))) (node (node (lf 3691323431) (lf 1008913531397734458) (lf 3691323431) (lf 3691323431)) (node (lf 565315) (lf 7527109351664846848054) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 1098994319904112696) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 7010609516003201613862) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3244363) (lf 8560172060188781084734) (lf 872488965)) (node (lf 1450033) (lf 113261241024542) (lf 1450033) (lf 1450033)) (node (lf 12249124504285601153036) (lf 7822338327135587500096) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15906726091) (lf 8560117987306438590472) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835723) (lf 3187075) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015642841239) (lf 112161729380392) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632852) (lf 9298240000213807661152) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132506789224625) (lf 747685509006147604) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2080595979) (lf 102266125443130) (lf 2080595979) (lf 2080595979)) (node (lf 12953559213) (lf 1080963977670688822) (lf 12953559213) (lf 12953559213)) (node (lf 2056395) (lf 950350791846445092) (lf 2056395) (lf 2056395)) (node (lf 136905641107641) (lf 1071984265401319528) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 57728185999399) (lf 1080969471201902627) (lf 57728185999399) (lf 57728185999399)) (node (lf 125908377215173) (lf 8265042165009354391606) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693605) (lf 1044951125180874820) (lf 7315693605) (lf 7315693605)) (node (lf 3522833) (lf 103365502009386) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221601413) (lf 3473749) (lf 9003074085033454960744) (lf 13221601413)) (node (lf 16107700401) (lf 864793387331960862) (lf 16107700401) (lf 16107700401)) (node (lf 8707854109071898132676) (lf 9298167925027583557696) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900154029) (lf 720654015100207116) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13825597578) (lf 100066497314846) (lf 13825597578) (lf 13825597578)) (node (lf 66524279136297) (lf 1135007169977434152) (lf 66524279136297) (lf 66524279136297)) (node (lf 974871) (lf 1098994316682887176) (lf 974871) (lf 974871)) (node (lf 66528306159701) (lf 792724804620124198) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14832607393) (lf 136350985551939) (lf 14832607393) (lf 14832607393)) (node (lf 4228341791) (lf 1008911881190768704) (lf 4228341791) (lf 4228341791)) (node (lf 16980353237) (lf 1044951123167608870) (lf 16980353237) (lf 16980353237)) (node (lf 2056427) (lf 6936741473815424745508) (lf 2056427) (lf 2056427))) (node (node (lf 7181131819) (lf 1117002671837872200) (lf 7181131819) (lf 7181131819)) (node (lf 8486430125394151096454) (lf 9150593966940080570422) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986815079) (lf 16376291444) (lf 7986815079) (lf 7986815079)) (node (lf 3178789) (lf 103365904662576) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 13356032135) (lf 13356032135)) (node (lf 16443187379) (lf 1135012667535654942) (lf 16443187379) (lf 16443187379)) (node (lf 936862535504150670) (lf 9150593976835685220424) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1957999) (lf 129751768203276) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 136350381572126) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487979) (lf 1116998268757737512) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901717) (lf 950349690858405902) (lf 8120901717) (lf 8120901717)) (node (lf 136905641205973) (lf 828759099197292592) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 319523) (lf 1116999922186387510) (lf 319523) (lf 319523)) (node (lf 1441187619047669808) (lf 954876382243618894) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 123709823844512) (lf 950362887414054962) (lf 123709823844512) (lf 123709823844512)) (node (lf 1139548161054572732) (lf 6494019617145101828134) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 130303739125901) (lf 1135020368882270286) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035269) (lf 8265042167208377647162) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642343) (lf 738678308946083848) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227955) (lf 134152230699056) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 8560145037491505184828) (lf 1597573)) (node (lf 4228210727) (lf 112155286634526) (lf 4228210727) (lf 4228210727)) (node (lf 15772262603) (lf 9298167921729048674362) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461640) (lf 91268592222216) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10403029131) (lf 3506545) (lf 10403029131) (lf 10403029131)) (node (lf 34638307680295) (lf 1117009263874179102) (lf 34638307680295) (lf 34638307680295)) (node (lf 696403) (lf 9150539936938691559502) (lf 696403) (lf 696403)) (node (lf 1657386792662171696) (lf 101164599672846) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 100065692762246) (lf 123151745089571) (lf 100065692762246) (lf 100065692762246)) (node (lf 173731159212093) (lf 1117015860944044072) (lf 173731159212093) (lf 173731159212093)) (node (lf 679963) (lf 1098994317488193556) (lf 679963) (lf 679963)) (node (lf 2039929) (lf 855787294031331388) (lf 2039929) (lf 2039929))) (node (node (lf 126456052375714) (lf 1116999922454822970) (lf 126456052375714) (lf 126456052375714)) (node (lf 1630403) (lf 9150422830154240180278) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 116012436914236) (lf 1925283) (lf 1925283)) (node (lf 3482023) (lf 104464745218086) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 3457357) (lf 130854635290686) (lf 1409392645)) (node (lf 532529) (lf 136350985551902) (lf 532529) (lf 532529)) (node (lf 130305886871749) (lf 9298077853035035983936) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 103363220307976) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (node (lf 135802505322663) (lf 131952938975272) (lf 135802505322663) (lf 135802505322663)) (node (lf 8117540287063797563540) (lf 950336496316022792) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367919390896) (lf 6494001592850987663380) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1532059) (lf 112161730093132) (lf 1532059) (lf 1532059)) (node (lf 16980091053) (lf 900822191598796858) (lf 16980091053) (lf 16980091053)) (node (lf 1810525) (lf 1062965521542905892) (lf 1810525) (lf 1810525)) (node (lf 1121531563521802424) (lf 1099008062188847212) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 57727649128485) (lf 1116999922857476160) (lf 57727649128485) (lf 57727649128485)) (node (lf 7822338331541218279556) (lf 8265060179407863906358) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 129756533751916) (lf 15906709733) (lf 15906709733)) (node (lf 3375385) (lf 936856486041649194) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1105927) (lf 3539287) (lf 9003083094431732973676) (lf 1105927)) (node (lf 11289920815357227327522) (lf 954865381221548062) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8707854107422429315212) (lf 7822338331533634011208) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091597) (lf 792721504743063564) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3288457229) (lf 105564055535646) (lf 3288457229) (lf 3288457229)) (node (lf 8120705081) (lf 927843783054671912) (lf 8120705081) (lf 8120705081)) (node (lf 2023641) (lf 950350790235832332) (lf 2023641) (lf 2023641)) (node (lf 66528306045013) (lf 1044926383753330726) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 990895282853200020) (lf 837769597188259894) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12953575607) (lf 918844286689706056) (lf 12953575607) (lf 12953575607)) (node (lf 2072797) (lf 14161330214) (lf 2072797) (lf 2072797)) (node (lf 2072701) (lf 96768029491236) (lf 2072701) (lf 2072701))) (node (node (lf 837764100167843978) (lf 954875284275494988) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57729259986953) (lf 9298276005921082507318) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 6051171642093026263048) (lf 7449927719) (lf 7449927719)) (node (lf 3326245) (lf 936856486444302384) (lf 3326245) (lf 3326245)))) (node (node (node (lf 73733) (lf 3309923) (lf 73733) (lf 73733)) (node (lf 12685090981) (lf 1080973869248479262) (lf 12685090981) (lf 12685090981)) (node (lf 114912858317001) (lf 9298276015816687157320) (lf 114912858317001) (lf 114912858317001)) (node (lf 13503521126143666995278) (lf 792721504877281294) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 5704425477) (lf 138551552344094) (lf 5704425477) (lf 5704425477)) (node (lf 94905178124558541550600218) (lf 954873077803057192) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794713) (lf 950362884998135822) (lf 794713) (lf 794713)) (node (lf 16980549861) (lf 114361021759536) (lf 16980549861) (lf 16980549861))) (node (node (lf 1368227) (lf 864793387533336634) (lf 1368227) (lf 1368227)) (node (lf 106115691421857) (lf 1008922876307046484) (lf 106115691421857) (lf 106115691421857)) (node (lf 942181) (lf 1062965522482430002) (lf 942181) (lf 942181)) (node (lf 16846282943) (lf 8560054953404329705510) (lf 16846282943) (lf 16846282943))) (node (node (lf 130304812884133) (lf 1135023667417153620) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668971721) (lf 7600977394952135344186) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129453998121) (lf 828750301493657608) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359031) (lf 8707718984583891894322) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 107764756545596) (lf 1597575)) (node (lf 7449600043) (lf 131948911853598) (lf 7449600043) (lf 7449600043)) (node (lf 8634004080183119200394) (lf 7527172407557188288576) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 6567833598545164107784) (lf 1925227) (lf 1925227))) (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 105015777091763) (lf 1135030259721961502) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728707) (lf 9150666037728258162766) (lf 1728707) (lf 1728707)) (node (lf 132507192107217) (lf 936856484162600974) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1261038683465875464) (lf 131952334995496) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 139101174472891) (lf 1135043453861691432) (lf 139101174472891) (lf 139101174472891)) (node (lf 104576584825608356753915930) (lf 116010826072120) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13872496543863466164280) (lf 1098981673909780540) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 26940786663461) (lf 900827140743299136) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734143692805) (lf 7600923349557583544374) (lf 46734143692805) (lf 46734143692805)) (node (lf 8929278100447367282850) (lf 1098994320172548156) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244301) (lf 8707655929791062081578) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3408207) (lf 134153572876356) (lf 4630683653)) (node (lf 62126769446953) (lf 900819985864507422) (lf 62126769446953) (lf 62126769446953)) (node (lf 130306155323589) (lf 9150512907644345892928) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 9002893888271801679880) (lf 1941613) (lf 1941613))) (node (node (lf 122887) (lf 3383707) (lf 122887) (lf 122887)) (node (lf 9076626847213796245654) (lf 864791188308672552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729159) (lf 950350789967396872) (lf 729159) (lf 729159)) (node (lf 7852679219) (lf 134150351650836) (lf 7852679219) (lf 7852679219))) (node (node (lf 10805797005) (lf 123156845821987) (lf 10805797005) (lf 10805797005)) (node (lf 35738356244535) (lf 1008908582655885370) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241820749) (lf 950356289538883622) (lf 6241820749) (lf 6241820749)) (node (lf 2056315) (lf 6272640672762163413028) (lf 2056315) (lf 2056315))) (node (node (lf 31339370061833) (lf 1135014321366990912) (lf 31339370061833) (lf 31339370061833)) (node (lf 1630279) (lf 8265069186607118663734) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 1071984268823871592) (lf 16443613413) (lf 16443613413)) (node (lf 3490073) (lf 97868346441776) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9597689991) (lf 3490139) (lf 9597689991) (lf 9597689991)) (node (lf 12282388627) (lf 1135009369000722462) (lf 12282388627) (lf 12282388627)) (node (lf 12322848423038629232654) (lf 9298077857433082495048) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104127590573) (lf 936845488911941644) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1225005487863463944) (lf 112163272884254) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 16711622839) (lf 1116994970222805032) (lf 16711622839) (lf 16711622839)) (node (lf 1728663) (lf 950362884863918092) (lf 1728663) (lf 1728663)) (node (lf 136905641320661) (lf 792727003643379754) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10551960965571011592206) (lf 900827140072210486) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356260921) (lf 1080973873275338824) (lf 35738356260921) (lf 35738356260921)) (node (lf 1843297) (lf 950362887279837232) (lf 1843297) (lf 1843297)) (node (lf 14020088513050675347548) (lf 8560136017098110894116) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1053944578863022218) (lf 1117004870861127756) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99135754527523827993837576) (lf 7822284280641524072506) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257831) (lf 6567680476157833232392) (lf 15638257831) (lf 15638257831)) (node (lf 3522857) (lf 1062963873080770608) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4899282953) (lf 3342697) (lf 4899282953) (lf 4899282953)) (node (lf 16443187365) (lf 954875276826345502) (lf 16443187365) (lf 16443187365)) (node (lf 132505178595529) (lf 9298086866831360507980) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194319) (lf 855771899660582926) (lf 16175194319) (lf 16175194319))) (node (node (lf 1220741) (lf 100066497314856) (lf 1220741) (lf 1220741)) (node (lf 105015911211163) (lf 1135017065582231592) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272277) (lf 1062965520066510862) (lf 15101272277) (lf 15101272277)) (node (lf 2023543) (lf 1098975076840013872) (lf 2023543) (lf 2023543))) (node (node (lf 1315073083908046852) (lf 918836589504331834) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 106115557171361) (lf 1080987067414872160) (lf 106115557171361) (lf 106115557171361)) (node (lf 942147) (lf 950362887816708152) (lf 942147) (lf 942147)) (node (lf 16779165886) (lf 7231916401692590342182) (lf 16779165886) (lf 16779165886))) (node (node (lf 8707655931444491223180) (lf 1135030262339436640) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560262142083443769540) (lf 9150503897146556252218) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751456828358694338600) (lf 1044923083607834632) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391803) (lf 103366441533496) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155655) (lf 3375425) (lf 13960151096) (lf 155655)) (node (lf 4228259883) (lf 1135039060579942512) (lf 4228259883) (lf 4228259883)) (node (lf 8560262142083443753096) (lf 9298086856935755857978) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835915977) (lf 6493992579054663139336) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13422895238) (lf 3342701) (lf 13422895238) (lf 13422895238)) (node (lf 846777896962130068) (lf 954876376337989662) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 132506252353737) (lf 8855446073854818779212) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946281) (lf 6789149494732342476814) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 188435) (lf 105564055535656) (lf 188435) (lf 188435)) (node (lf 9224227824150619963546) (lf 1135019264605519912) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711885001) (lf 950350790772703252) (lf 16711885001) (lf 16711885001)) (node (lf 2040055) (lf 11946688562) (lf 2040055) (lf 2040055))) (node (node (lf 15369347237) (lf 927848738104918074) (lf 15369347237) (lf 15369347237)) (node (lf 869299194305052832) (lf 1135043457082949752) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1876163) (lf 1062950674377629752) (lf 1876163) (lf 1876163)) (node (lf 3252619) (lf 96768163708966) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 3424585) (lf 130854501072956) (lf 1597587)) (node (lf 7449600015) (lf 105564659515422) (lf 7449600015) (lf 7449600015)) (node (lf 12249124504285601153092) (lf 9150485886046581620800) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7181262891) (lf 8707655911099364409352) (lf 7181262891) (lf 7181262891))) (node (node (lf 1207006482449645572) (lf 3473785) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 101717107859607) (lf 102266124582952) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135043605) (lf 9298239993616737894484) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856721) (lf 129751902421006) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1261056277933621256) (lf 100067102187574) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12953559213) (lf 927841590339813430) (lf 12953559213) (lf 12953559213)) (node (lf 1728715) (lf 1310803) (lf 1728715) (lf 1728715)) (node (lf 136905775554745) (lf 129756332032108) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 26940786663433) (lf 954870336271843392) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111747322053) (lf 9298023804341949300790) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 1098994320306765886) (lf 7047258149) (lf 7047258149)) (node (lf 3440913) (lf 101166478721066) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221568645) (lf 3375445) (lf 15839395948) (lf 13221568645)) (node (lf 131954281685164) (lf 1080963973643681822) (lf 131954281685164) (lf 131954281685164)) (node (lf 130306960629957) (lf 9298113881832055013440) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091627) (lf 127552476479496) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9597698182) (lf 11544059934) (lf 9597698182) (lf 9597698182)) (node (lf 4362543159) (lf 1008906378532012072) (lf 4362543159) (lf 4362543159)) (node (lf 679959) (lf 950367282642059272) (lf 679959) (lf 679959)) (node (lf 9224480056519836713138) (lf 1044925284241702948) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14832378005) (lf 131954482970736) (lf 14832378005) (lf 14832378005)) (node (lf 4362592287) (lf 918839888643194944) (lf 4362592287) (lf 4362592287)) (node (lf 16980386013) (lf 950363986120392742) (lf 16980386013) (lf 16980386013)) (node (lf 16980599019) (lf 8560036937906308562980) (lf 16980599019) (lf 16980599019))) (node (node (lf 89464347826477860678565896) (lf 1008916280780783688) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 13490512007) (lf 9150539923744552026166) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 15839420524) (lf 15369543845) (lf 15369543845)) (node (lf 3473695) (lf 7010609521500759752752) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3440993) (lf 11208351879) (lf 11208351879)) (node (lf 12685090995) (lf 1008911876090232862) (lf 12685090995) (lf 12685090995)) (node (lf 131405666967695) (lf 8265096218100487585864) (lf 131405666967695) (lf 131405666967695)) (node (lf 8855504637150434525356) (lf 103363488743436) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3422724115) (lf 131952334995486) (lf 3422724115) (lf 3422724115)) (node (lf 34638710399027) (lf 954868679756480552) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777753) (lf 1098994316951322636) (lf 1777753) (lf 1777753)) (node (lf 139104933028069) (lf 1044928582776586282) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15101075617) (lf 1008913531129298998) (lf 15101075617) (lf 15101075617)) (node (lf 11806208975238779568176) (lf 1008918478260535372) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 123709622460577) (lf 1098994319367241776) (lf 123709622460577) (lf 123709622460577)) (node (lf 139105067245805) (lf 127554355527716) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 95119232770189) (lf 1080977173353726030) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455614601) (lf 7527172404258653405242) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 8707502788712033533960) (lf 15503777959) (lf 15503777959)) (node (lf 3457327) (lf 129754184122416) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 129754720993336) (lf 1138821)) (node (lf 7449485351) (lf 102258474024990) (lf 7449485351) (lf 7449485351)) (node (lf 5302214667) (lf 9298113878533520130106) (lf 5302214667) (lf 5302214667)) (node (lf 136905372803273) (lf 6567788562548890320904) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 2885787659) (lf 3441009) (lf 2885787659) (lf 2885787659)) (node (lf 1098981675520786580) (lf 1135020364117164062) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1080987069898670280) (lf 9298239989218691383372) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1657386792662171752) (lf 96766553096206) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3691241495) (lf 112163272884264) (lf 3691241495) (lf 3691241495)) (node (lf 173727132655674) (lf 1117009263874179112) (lf 173727132655674) (lf 173727132655674)) (node (lf 761883) (lf 1044951121959649300) (lf 761883) (lf 761883)) (node (lf 16577880247) (lf 1062950677867495480) (lf 16577880247) (lf 16577880247))) (node (node (lf 6912663591) (lf 1080966176089964602) (lf 6912663591) (lf 6912663591)) (node (lf 581699) (lf 7822257256844736544822) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 14161477688) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 8560136018197622521894) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3375437) (lf 1044949475510779966) (lf 1409359877)) (node (lf 4362477609) (lf 116559775957022) (lf 4362477609) (lf 4362477609)) (node (lf 12249124504285601103884) (lf 8265060184905422045248) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15906726059) (lf 8781478916191355863048) (lf 15906726059) (lf 15906726059))) (node (node (lf 11610988677) (lf 3375485) (lf 11610988677) (lf 11610988677)) (node (lf 135802505322675) (lf 113261241024552) (lf 135802505322675) (lf 135802505322675)) (node (lf 134704738771141) (lf 9298276029010826690656) (lf 134704738771141) (lf 134704738771141)) (node (lf 1085498367919587536) (lf 792721505279934484) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3959676955) (lf 107214867365946) (lf 3959676955) (lf 3959676955)) (node (lf 139101174472877) (lf 1116992774689718326) (lf 139101174472877) (lf 139101174472877)) (node (lf 1663131) (lf 950360687451242532) (lf 1663131) (lf 1663131)) (node (lf 136904835801273) (lf 1099005863165591656) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 57727112241161) (lf 1080969474624847936) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111478853765) (lf 8855337975369133785142) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 1062965523690389572) (lf 7852564549) (lf 7852564549)) (node (lf 3178773) (lf 8560145027595900534826) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074183301) (lf 3490133) (lf 129757942218856) (lf 11074183301)) (node (lf 131954281685164) (lf 900822184887795742) (lf 131954281685164) (lf 131954281685164)) (node (lf 8117504253868195217548) (lf 9150666030031676768320) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091621) (lf 936826797213990924) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13825597574) (lf 107214597963806) (lf 13825597574) (lf 13825597574)) (node (lf 8120639543) (lf 864793387331960872) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038938879508502) (lf 14161084424) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 68727329415253) (lf 801732003874881574) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14832279693) (lf 136352529481848) (lf 14832279693) (lf 14832279693)) (node (lf 4228309023) (lf 1080969475228827712) (lf 4228309023) (lf 4228309023)) (node (lf 1810645) (lf 1062965521677123622) (lf 1810645) (lf 1810645)) (node (lf 2056379) (lf 6936768495413189017636) (lf 2056379) (lf 2056379))) (node (node (lf 10994736881380117200906) (lf 1135017070347386952) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1646665) (lf 9298167919530025418806) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 720652915320127496) (lf 7047274567) (lf 7047274567)) (node (lf 3227941) (lf 8560145030894435418160) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7305658333200028598407) (lf 3539297) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12013838485) (lf 927851479636181022) (lf 12013838485) (lf 12013838485)) (node (lf 1071971074416656526) (lf 9298167929425630068808) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7584211051) (lf 130851279847436) (lf 7584211051) (lf 7584211051))) (node (node (lf 7748434236364146507923) (lf 136347495456798) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064422427) (lf 1135012667535654952) (lf 33539064422427) (lf 33539064422427)) (node (lf 729173) (lf 950356287928270862) (lf 729173) (lf 729173)) (node (lf 16712114405) (lf 846773497706807344) (lf 16712114405) (lf 16712114405))) (node (node (lf 352291) (lf 1135014320695902262) (lf 352291) (lf 352291)) (node (lf 1441187618913452080) (lf 1008919577772163150) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 123709823778976) (lf 950367285460631602) (lf 123709823778976) (lf 123709823778976)) (node (lf 1139548160517701820) (lf 6936741474914936373286) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 97318390243469) (lf 1008922877850550356) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455598217) (lf 8855337977568157040698) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642341) (lf 765699906710355976) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277107) (lf 101167015591986) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 8707718990081450033212) (lf 1138823)) (node (lf 2886000655) (lf 113254932480030) (lf 2886000655) (lf 2886000655)) (node (lf 13758980235) (lf 9150666026733141884986) (lf 13758980235) (lf 13758980235)) (node (lf 1117020816129425608) (lf 6494019600652427411464) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11476770955) (lf 3539313) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407855638) (lf 1135023662652096542) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942163) (lf 9298113889528636407886) (lf 942163) (lf 942163)) (node (lf 1657386792662138928) (lf 103363622961166) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 3825393685) (lf 123156241842216) (lf 3825393685) (lf 3825393685)) (node (lf 12953559227) (lf 1135030259721961512) (lf 12953559227) (lf 12953559227)) (node (lf 1007691) (lf 14161182740) (lf 1007691) (lf 1007691)) (node (lf 66528440295481) (lf 882808891795603516) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 126455045701766) (lf 1135009371618508858) (lf 126455045701766) (lf 126455045701766)) (node (lf 1663171) (lf 9297996782744185028662) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 1044951124644003900) (lf 1990851) (lf 1990851)) (node (lf 3514795) (lf 8560172046994641551398) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 3490125) (lf 134153170223166) (lf 2483134469)) (node (lf 7583834161) (lf 138550008840222) (lf 7583834161) (lf 7583834161)) (node (lf 112713566560397) (lf 7822347334334842257472) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846250155) (lf 936853185225015304) (lf 16846250155) (lf 16846250155))) (node (node (lf 2080497675) (lf 3473789) (lf 2080497675) (lf 2080497675)) (node (lf 7010591510958326464662) (lf 136350985551912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406036) (lf 950337595827666952) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367650955440) (lf 96766955749396) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12550627475) (lf 112163273670732) (lf 12550627475) (lf 12550627475)) (node (lf 2072765) (lf 918836590108311610) (lf 2072765) (lf 2072765)) (node (lf 6510321749) (lf 1071972720797663268) (lf 6510321749) (lf 6510321749)) (node (lf 9187586568371679461560) (lf 15839002732) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 31338833158153) (lf 1135012667535654947) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412634141899923931268) (lf 8855355989767643299894) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 129756331606111) (lf 16443580645) (lf 16443580645)) (node (lf 3408153) (lf 1044949474168602666) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1006706695) (lf 3359067) (lf 130857722298476) (lf 1006706695)) (node (lf 11289920813158002606098) (lf 1008908577555300382) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8707854109071898083468) (lf 8265060189303468556360) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091565) (lf 10738565132) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3288457225) (lf 107215269134366) (lf 3288457225) (lf 3288457225)) (node (lf 8120639529) (lf 954865381221548072) (lf 8120639529) (lf 8120639529)) (node (lf 1777815) (lf 950356287794053132) (lf 1777815) (lf 1777815)) (node (lf 68727329300565) (lf 1062940782262845478) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 990895282853200012) (lf 878304194132918326) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 12819325111) (lf 927851485944463432) (lf 12819325111) (lf 12819325111)) (node (lf 794719) (lf 14161362986) (lf 794719) (lf 794719)) (node (lf 68727732084797) (lf 7010564478907416199204) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1053944578930204834) (lf 1008918477656555596) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57729259970569) (lf 7379562422871689527354) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 6124958618387998687240) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 8707746005082144538672) (lf 3162407) (lf 3162407)))) (node (node (node (lf 335881) (lf 3178857) (lf 335881) (lf 335881)) (node (lf 12685090965) (lf 1117002666804314142) (lf 12685090965) (lf 12685090965)) (node (lf 123709085573325) (lf 7822347340931912024140) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194347) (lf 801728704132038670) (lf 16175194347) (lf 16175194347))) (node (node (lf 1243039678052057092) (lf 11544059944) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 94905178124557991190806554) (lf 1008916274136809512) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8120901705) (lf 950363984509779982) (lf 8120901705) (lf 8120901705)) (node (lf 16980549845) (lf 1044931881311469616) (lf 16980549845) (lf 16980549845))) (node (node (lf 1400995) (lf 878307492936286266) (lf 1400995) (lf 1400995)) (node (lf 106115691389105) (lf 1080980470345105492) (lf 106115691389105) (lf 106115691389105)) (node (lf 876647) (lf 1071972721737187378) (lf 876647) (lf 876647)) (node (lf 16577847487) (lf 6567833615037838524454) (lf 16577847487) (lf 16577847487))) (node (node (lf 130303739076749) (lf 1080987068958376032) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311039013001) (lf 7822338323837052616762) (lf 119311039013001) (lf 119311039013001)) (node (lf 66527500509225) (lf 846764700003172360) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424567) (lf 104465550524466) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204363) (lf 3293511) (lf 1044949475376562236) (lf 1204363)) (node (lf 7449436175) (lf 136347495235614) (lf 7449436175) (lf 7449436175)) (node (lf 1679437) (lf 7600959383852160712768) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 6789194527430081380360) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476885643) (lf 3375481) (lf 11476885643) (lf 11476885643)) (node (lf 101717107957927) (lf 1117024657037197342) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990867) (lf 9298239990318203011150) (lf 1990867) (lf 1990867)) (node (lf 132507192107185) (lf 107761669537806) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1261056275651919880) (lf 131954482479144) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1548475) (lf 837769597792239670) (lf 1548475) (lf 1548475)) (node (lf 1810643) (lf 116011094507580) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466033208) (lf 12617777212) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 31338833174565) (lf 918839888039215168) (lf 31338833174565) (lf 31338833174565)) (node (lf 55531042086981) (lf 7822284278442500816950) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 12617146428) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 96768432144426) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3440975) (lf 1062977069367787624) (lf 4630814725)) (node (lf 7583703081) (lf 918834384642424862) (lf 7583703081) (lf 7583703081)) (node (lf 114912724033677) (lf 9298086860234290741312) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930661) (lf 107761266884616) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 253967) (lf 107215269134371) (lf 253967) (lf 253967)) (node (lf 9076653869361651826838) (lf 900819985864507432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974937) (lf 950356287525617672) (lf 974937) (lf 974937)) (node (lf 111830139851395719213236274) (lf 747687708834709540) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10403094669) (lf 123156846370912) (lf 10403094669) (lf 10403094669)) (node (lf 4362592315) (lf 1080966176693944378) (lf 4362592315) (lf 4362592315)) (node (lf 8389369941) (lf 792724800258048038) (lf 8389369941) (lf 8389369941)) (node (lf 8389615731) (lf 6494001601647080685604) (lf 8389615731) (lf 8389615731))) (node (node (lf 57728186064937) (lf 918844288233209928) (lf 57728186064937) (lf 57728186064937)) (node (lf 5302198343) (lf 9150512902146787754038) (lf 5302198343) (lf 5302198343)) (node (lf 15906676933) (lf 1099005866588143720) (lf 15906676933) (lf 15906676933)) (node (lf 3522841) (lf 7010591507102250238000) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10134560903) (lf 3539291) (lf 10134560903) (lf 10134560903)) (node (lf 16308953267) (lf 900825483422728222) (lf 16308953267) (lf 16308953267)) (node (lf 12322920488879339945998) (lf 7822347338732888768584) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 130307497500845) (lf 96766418878476) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 149536802717708) (lf 113262784528414) (lf 149536802717708) (lf 149536802717708)) (node (lf 136902151184567) (lf 1135009369000722472) (lf 136902151184567) (lf 136902151184567)) (node (lf 2023623) (lf 950367282910494732) (lf 2023623) (lf 2023623)) (node (lf 16712114419) (lf 801734202898137130) (lf 16712114419) (lf 16712114419))) (node (node (lf 10551960982613777399830) (lf 918841538581725238) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356260913) (lf 1117002670294368328) (lf 35738356260913) (lf 35738356260913)) (node (lf 1585320401457348696) (lf 950363986791481392) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088513050675216444) (lf 103365099356196) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 97318390292645) (lf 1135019267223158860) (lf 97318390292645) (lf 97318390292645)) (node (lf 12101532535098123534344) (lf 8265006138411358617658) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16577847527) (lf 6789041405042750504968) (lf 16577847527) (lf 16577847527)) (node (lf 3162411) (lf 1071971072335527984) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9195012228) (lf 3178861) (lf 9195012228) (lf 9195012228)) (node (lf 16443187349) (lf 1008918473160097822) (lf 16443187349) (lf 16443187349)) (node (lf 132506252353743) (lf 8265096220299510841420) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040943823) (lf 114359947870222) (lf 16040943823) (lf 16040943823))) (node (node (lf 14295408773) (lf 100060054863912) (lf 14295408773) (lf 14295408773)) (node (lf 138001528610987) (lf 954875276826345512) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368585) (lf 1071972719321268238) (lf 14564368585) (lf 14564368585)) (node (lf 8121147507) (lf 11812470832) (lf 8121147507) (lf 8121147507))) (node (node (lf 1315106069458231330) (lf 918841538850160698) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 106115288670369) (lf 1117015864433901664) (lf 106115288670369) (lf 106115288670369)) (node (lf 106994141370981130044981282) (lf 950363987328352312) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16510730430) (lf 936845490656772134) (lf 16510730430) (lf 16510730430))) (node (node (lf 8707709976289488486540) (lf 1135030264486920288) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7969930299079227113608) (lf 9298077849736501100602) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751488355205487591464) (lf 1062937482117349384) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3178813) (lf 104465953177656) (lf 3178813) (lf 3178813)))))) (node (node (node (node (node (lf 155659) (lf 3408193) (lf 8707908139066776682552) (lf 155659)) (node (lf 3288686607) (lf 1135043458626453624) (lf 3288686607) (lf 3288686607)) (node (lf 1663051) (lf 8265096210403906191418) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 8560027915313891016712) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13422895236) (lf 3162479) (lf 13422895236) (lf 13422895236)) (node (lf 1098981675520901284) (lf 1008919572671741982) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1008921229322191048) (lf 9150593979034708475980) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856946225) (lf 7010510423617259749390) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 253975) (lf 107215269134376) (lf 253975) (lf 253975)) (node (lf 9224218816401005428890) (lf 1135020364117164072) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1117015867454554312) (lf 950356288330924052) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 16712130791) (lf 846777895753318456) (lf 16712130791) (lf 16712130791))) (node (node (lf 1026915284114751620) (lf 954870335869190202) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 869298094524989600) (lf 7084387493895012302902) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1925351) (lf 1062965522885083192) (lf 1925351) (lf 1925351)) (node (lf 3260675) (lf 8560090982201348735014) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7158066364012550996100) (lf 3457353) (lf 134153036005436) (lf 7158066364012550996100)) (node (lf 11142328842870677880846) (lf 109962706092062) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 12249052438445024641036) (lf 9298059838636526469184) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040960235) (lf 96766150443016) (lf 16040960235) (lf 16040960235))) (node (node (lf 11610988683) (lf 3506553) (lf 11610988683) (lf 11610988683)) (node (lf 135802102669479) (lf 105564659515432) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632900) (lf 9298276022413756923988) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856689) (lf 130851414065166) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269787) (lf 100067101401142) (lf 1269787) (lf 1269787)) (node (lf 1581245) (lf 954863188104085558) (lf 1581245) (lf 1581245)) (node (lf 2056403) (lf 1728672) (lf 2056403) (lf 2056403)) (node (lf 136905775456441) (lf 1704096) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 57727649128487) (lf 1008911880586788928) (lf 57727649128487) (lf 57727649128487)) (node (lf 125907840344261) (lf 7600959378354602573878) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852630117) (lf 14161526846) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 8560136020396645777450) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000375941) (lf 3391829) (lf 15973613678) (lf 10000375941)) (node (lf 16107577516) (lf 1116992771199516702) (lf 16107577516) (lf 16107577516)) (node (lf 130305886822541) (lf 8855446067257749012544) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873069) (lf 129751499767816) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 113259295359110) (lf 11543273502) (lf 113259295359110) (lf 113259295359110)) (node (lf 66524816023607) (lf 1080963973643681832) (lf 66524816023607) (lf 66524816023607)) (node (lf 974919) (lf 1044951121154342920) (lf 974919) (lf 974919)) (node (lf 2007157) (lf 11007164452) (lf 2007157) (lf 2007157))) (node (node (lf 12684894349) (lf 136350985551907) (lf 12684894349) (lf 12684894349)) (node (lf 4228341815) (lf 927847087897952320) (lf 4228341815) (lf 4228341815)) (node (lf 1843421) (lf 950367284655325222) (lf 1843421) (lf 1843421)) (node (lf 16980598971) (lf 91270471270436) (lf 16980598971) (lf 16980598971))) (node (node (lf 1400875) (lf 1080973874818842696) (lf 1400875) (lf 1400875)) (node (lf 15503843527) (lf 9298113876334496874550) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 1099009165123027054) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 936852088397725744) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3473761) (lf 13355835527) (lf 13355835527)) (node (lf 12416606373) (lf 1080969471201902622) (lf 12416606373) (lf 12416606373)) (node (lf 131405532717199) (lf 8855392028460266979400) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298240007368015970476) (lf 104463000387596) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3422740499) (lf 131954482479134) (lf 3422740499) (lf 3422740499)) (node (lf 34638710399019) (lf 1008911876090232872) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288981) (lf 14161117196) (lf 6510288981) (lf 6510288981)) (node (lf 139104933028053) (lf 11409817642) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 15033958561) (lf 1080963977066709046) (lf 15033958561) (lf 15033958561)) (node (lf 1441187619047702584) (lf 1080976072298594380) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123709823844560) (lf 14161412144) (lf 123709823844560) (lf 123709823844560)) (node (lf 1139548161054703836) (lf 129753378816036) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 130303739125925) (lf 1117005970372755534) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147913) (lf 7600959380553625829434) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 78074452492296) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522863) (lf 9003083061446384140336) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 130854232637496) (lf 1204357)) (node (lf 4228259855) (lf 105557411561502) (lf 4228259855) (lf 4228259855)) (node (lf 99740291179273090748661770) (lf 8855446063959214129210) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9150666052579048063176) (lf 6789149491433807593480) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2885804043) (lf 3457393) (lf 2885804043) (lf 2885804043)) (node (lf 1499191) (lf 1008922871206674462) (lf 1499191) (lf 1499191)) (node (lf 1080987069898653896) (lf 9298276018015710412876) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 13577312605488510992432) (lf 7010591488410552565774) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12282159251) (lf 113262784528424) (lf 12282159251) (lf 12282159251)) (node (lf 1423205656265465914) (lf 1135023662652096552) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 778315) (lf 1062965520469164052) (lf 778315) (lf 778315)) (node (lf 2023655) (lf 1098979474886524984) (lf 2023655) (lf 2023655))) (node (node (lf 88859811120682653817520134) (lf 1080971125435793466) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 614467) (lf 8264979114614571089974) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 950363987596787772) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 103365233573926) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483101701) (lf 3391821) (lf 127556100358206) (lf 2483101701)) (node (lf 401449) (lf 123156845821982) (lf 401449) (lf 401449)) (node (lf 114912724082885) (lf 8855355995265201438784) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846282987) (lf 101164197019656) (lf 16846282987) (lf 16846282987))) (node (node (lf 13758734477) (lf 3391869) (lf 13758734477) (lf 13758734477)) (node (lf 135801968418983) (lf 116559775957032) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470204565) (lf 9298276037806919712880) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367919587504) (lf 1044923084413141012) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1269907) (lf 105564660326464) (lf 1269907) (lf 1269907)) (node (lf 16980123837) (lf 1135007173199233078) (lf 16980123837) (lf 16980123837)) (node (lf 2056347) (lf 950367284521107492) (lf 2056347) (lf 2056347)) (node (lf 1121531563521933528) (lf 15570567272) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 31339370061861) (lf 1080971125838446656) (lf 31339370061861) (lf 31339370061861)) (node (lf 125908377247941) (lf 9150485880549023481910) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564517) (lf 1098994320709419076) (lf 7852564517) (lf 7852564517)) (node (lf 3227925) (lf 8707718980185845383210) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 130857453863016) (lf 13221666949)) (node (lf 1466419) (lf 918836583665713182) (lf 1466419) (lf 1466419)) (node (lf 8707800064226900869260) (lf 9298239982621621616704) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057823949) (lf 78074720927756) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 113259295359110) (lf 102265520603166) (lf 113259295359110) (lf 113259295359110)) (node (lf 4362543145) (lf 900822184887795752) (lf 4362543145) (lf 4362543145)) (node (lf 1777875) (lf 9127583752) (lf 1777875) (lf 1777875)) (node (lf 68727597867109) (lf 828753601639153702) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 846764701211852940) (lf 138550008840227) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 106115691405495) (lf 1116998272247857216) (lf 106115691405495) (lf 106115691405495)) (node (lf 16980353229) (lf 1071972720931880998) (lf 16980353229) (lf 16980353229)) (node (lf 16846315707) (lf 7010555471708161441828) (lf 16846315707) (lf 16846315707))) (node (node (lf 102815948431499) (lf 927853686511222860) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729259987013) (lf 9150666024534118629430) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 76974940848136) (lf 7047274535) (lf 7047274535)) (node (lf 3260709) (lf 8707718983484380266544) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1122313) (lf 3162467) (lf 1122313) (lf 1122313)) (node (lf 16443138213) (lf 954873077803057182) (lf 16443138213) (lf 16443138213)) (node (lf 1071971074416623758) (lf 9150666034429723279432) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7584211047) (lf 738678309348737038) (lf 7584211047) (lf 7584211047))) (node (node (lf 1220629) (lf 136352529055774) (lf 1220629) (lf 1220629)) (node (lf 67624059232299) (lf 918844280247222312) (lf 67624059232299) (lf 67624059232299)) (node (lf 6510288969) (lf 950357387439915022) (lf 6510288969) (lf 6510288969)) (node (lf 16712114389) (lf 855780696961564720) (lf 16712114389) (lf 16712114389))) (node (node (lf 417827) (lf 864793387331960867) (lf 417827) (lf 417827)) (node (lf 106115691421881) (lf 1117005968829251662) (lf 106115691421881) (lf 106115691421881)) (node (lf 843877) (lf 116012436832306) (lf 843877) (lf 843877)) (node (lf 9335178535360133824700) (lf 7010528451209908797478) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 130304007577765) (lf 1080980471888609364) (lf 130304007577765) (lf 130304007577765)) (node (lf 119310502109321) (lf 9150485882748046737466) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642313) (lf 792721504474628104) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309875) (lf 8707709977384637136946) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 104466221613116) (lf 1204359)) (node (lf 7449436199) (lf 116553870016542) (lf 7449436199) (lf 7449436199)) (node (lf 15772278987) (lf 9298239979323086733370) (lf 15772278987) (lf 15772278987)) (node (lf 1117024664621465800) (lf 6789167505832317108232) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 13624254603) (lf 3424627) (lf 13624254603) (lf 13624254603)) (node (lf 93696104703966975552176150) (lf 1080987063388209182) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 679955) (lf 9150593980134220103758) (lf 679955) (lf 679955)) (node (lf 1657386792527921200) (lf 9002866869972572291086) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 3825393673) (lf 123151745310760) (lf 3825393673) (lf 3825393673)) (node (lf 106115557187757) (lf 1117024657037197352) (lf 106115557187757) (lf 106115557187757)) (node (lf 614427) (lf 116009618112550) (lf 614427) (lf 614427)) (node (lf 66528306077753) (lf 114361827065916) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1035927981061849222) (lf 1135014320964337722) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 7379562420672666271798) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 1062965523153518652) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 127554489745446) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3539277) (lf 13960249412) (lf 4630618117)) (node (lf 925745) (lf 837769590141796382) (lf 925745) (lf 925745)) (node (lf 130305886871693) (lf 8265069192104676802624) (lf 130305886871693) (lf 130305886871693)) (node (lf 15772246187) (lf 104462731952136) (lf 15772246187) (lf 15772246187))) (node (node (lf 122891) (lf 3506557) (lf 122891) (lf 122891)) (node (lf 9076653869361651925158) (lf 138550008840232) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9002984002601856041108) (lf 950340894362599432) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085497268139327664) (lf 103364025614356) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12550627467) (lf 116559776604244) (lf 12550627467) (lf 12550627467)) (node (lf 16980091053) (lf 927843789363068986) (lf 16980091053) (lf 16980091053)) (node (lf 6510321741) (lf 1098994318561935396) (lf 6510321741) (lf 6510321741)) (node (lf 1121531562716496056) (lf 15973220462) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 57728185999397) (lf 1135012670153392192) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670170696942895236) (lf 9150503894947532996662) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 134154378182751) (lf 15638241477) (lf 15638241477)) (node (lf 3424537) (lf 127554758180906) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617319431) (lf 3391835) (lf 134156257230956) (lf 2617319431)) (node (lf 11289920815357025861650) (lf 1080966172666970142) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1695823) (lf 8855355999663247949896) (lf 1695823) (lf 1695823)) (node (lf 132507057627309) (lf 90169349013516) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3288440841) (lf 109964249595934) (lf 3288440841) (lf 3288440841)) (node (lf 11511308769138242404392) (lf 1008908577555300392) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1728711) (lf 950357387305697292) (lf 1728711) (lf 1728711)) (node (lf 13724936103172250681444) (lf 1098969579281874982) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 990895282450497676) (lf 864791194952532022) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 105565935583414) (lf 954873083708735560) (lf 105565935583414) (lf 105565935583414)) (node (lf 778319) (lf 950357389721616432) (lf 778319) (lf 778319)) (node (lf 68727329366077) (lf 7010591500505180471332) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1053936882281627786) (lf 1008918479804039244) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12101532535098123534404) (lf 7527136375461634375738) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16577798375) (lf 6272532570977943535624) (lf 16577798375) (lf 16577798375)) (node (lf 3424553) (lf 107763951239216) (lf 3424553) (lf 3424553)))) (node (node (node (lf 598025) (lf 3228009) (lf 598025) (lf 598025)) (node (lf 16443220153) (lf 1135017065582231582) (lf 16443220153) (lf 16443220153)) (node (lf 132505178595533) (lf 8855365009061525962828) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194343) (lf 828750301896310798) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220755) (lf 13087637544) (lf 1220755) (lf 1220755)) (node (lf 105016045559987) (lf 1080973869248479272) (lf 105016045559987) (lf 105016045559987)) (node (lf 729161) (lf 950367283044712462) (lf 729161) (lf 729161)) (node (lf 16443547861) (lf 1062946279820984368) (lf 16443547861) (lf 16443547861))) (node (node (lf 1466531) (lf 900822190994817082) (lf 1466531) (lf 1466531)) (node (lf 106115691389089) (lf 1117009267364134996) (lf 106115691389089) (lf 106115691389089)) (node (lf 942187) (lf 1098994319501459506) (lf 942187) (lf 942187)) (node (lf 16779231470) (lf 6936768496512700645414) (lf 16779231470) (lf 16779231470))) (node (node (lf 6936768500368374268044) (lf 1117015863829921888) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035209) (lf 8265060181606887161914) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205487820840) (lf 882793497022201864) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3506487) (lf 129754318340146) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335435) (lf 3342663) (lf 13960183868) (lf 1335435)) (node (lf 4228177935) (lf 138546786926622) (lf 4228177935) (lf 4228177935)) (node (lf 59928551710789) (lf 7822320312737077985344) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742795) (lf 7231916385199915925512) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624500363) (lf 3408249) (lf 13624500363) (lf 13624500363)) (node (lf 105015777091751) (lf 1135039055815114782) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728659) (lf 9298276019115222040654) (lf 1728659) (lf 1728659)) (node (lf 132507192074449) (lf 1062963870799069198) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1261056277933637652) (lf 136352529055784) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 16980091067) (lf 864791195556511798) (lf 16980091067) (lf 16980091067)) (node (lf 1810635) (lf 14161674400) (lf 1810635) (lf 1810635)) (node (lf 113643491687329514818043960) (lf 1062953976402378814) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 22542605918217) (lf 918841539252813888) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681079912863791333380) (lf 8265006136212335362102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 14161510460) (lf 7315726437) (lf 7315726437)) (node (lf 3326221) (lf 8560090984400371990570) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9463472261) (lf 3457359) (lf 1071984268622545000) (lf 9463472261)) (node (lf 7583834161) (lf 927841584031383582) (lf 7583834161) (lf 7583834161)) (node (lf 130306960662733) (lf 8265096213702441074752) (lf 130306960662733) (lf 130306960662733)) (node (lf 68727060930637) (lf 1044949471886901256) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5301854223) (lf 10939072542) (lf 5301854223) (lf 5301854223)) (node (lf 9076653868811560468630) (lf 918834384642424872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729111) (lf 950357387037261832) (lf 729111) (lf 729111)) (node (lf 16443662515) (lf 792723705108496420) (lf 16443662515) (lf 16443662515))) (node (node (lf 12684845205) (lf 123156845822019) (lf 12684845205) (lf 12684845205)) (node (lf 35738356244511) (lf 1116994973712973882) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389369933) (lf 950357389050527782) (lf 8389369933) (lf 8389369933)) (node (lf 8389615675) (lf 6567788577942053109796) (lf 8389615675) (lf 8389615675))) (node (node (lf 57727649128457) (lf 927851487487967304) (lf 57727649128457) (lf 57727649128457)) (node (lf 98531217785703672605851654) (lf 9298086854736732602422) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676901) (lf 15570985064) (lf 15906676901) (lf 15906676901)) (node (lf 3359007) (lf 936849889374437424) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 11208302727) (lf 11208302727)) (node (lf 12550824083) (lf 918839882200645662) (lf 12550824083) (lf 12550824083)) (node (lf 12322920488879339913230) (lf 8265069196502723313736) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104127393965) (lf 936849886958518284) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 149536802717704) (lf 116561319460894) (lf 149536802717704) (lf 149536802717704)) (node (lf 16711688377) (lf 900825483422728232) (lf 16711688377) (lf 16711688377)) (node (lf 1630359) (lf 116012436520972) (lf 1630359) (lf 1630359)) (node (lf 139104664576213) (lf 828755800662409258) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10551960982613777399822) (lf 927848737836482614) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356228145) (lf 1135017068803883080) (lf 35738356228145) (lf 35738356228145)) (node (lf 1585320401457348696) (lf 950367285326413872) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088513050138345532) (lf 8560145024297365651492) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 97318390292621) (lf 1135019269370642508) (lf 97318390292621) (lf 97318390292621)) (node (lf 12101532535098123517960) (lf 8855301948771138011194) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16040911047) (lf 7231763262812585050120) (lf 16040911047) (lf 16040911047)) (node (lf 3244331) (lf 13960085552) (lf 3244331) (lf 3244331)))) (node (node (node (lf 109960357789828) (lf 3244397) (lf 109960357789828) (lf 109960357789828)) (node (lf 12684927125) (lf 1080976068271767582) (lf 12684927125) (lf 12684927125)) (node (lf 123709085556937) (lf 8855392030659290234956) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040911055) (lf 1098966279539032078) (lf 16040911055) (lf 16040911055))) (node (node (lf 1745045) (lf 107214597963816) (lf 1745045) (lf 1745045)) (node (lf 7010609527555859234970) (lf 1008918473160097832) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16711885013) (lf 1098994317085540366) (lf 16711885013) (lf 16711885013)) (node (lf 8121147495) (lf 846774597218435122) (lf 8121147495) (lf 8121147495))) (node (node (lf 10773348921001831055364) (lf 927843783054671907) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7121298999747529801888) (lf 1135030262943416416) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1892581) (lf 950367285863284792) (lf 1892581) (lf 1892581)) (node (lf 137455464202430) (lf 8560081975002093977638) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 8707709974640019669132) (lf 1117024659922944112) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560226109437932765320) (lf 7822347331036307374138) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205353373736) (lf 1098966279136378888) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3244349) (lf 8707746009480191049784) (lf 3244349) (lf 3244349)))))))
set_option maxRecDepth 524288 in
private def p39955 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45d4899877d0eee1cdc3a6884785b60d5a0a5c4ed0dd22adc29e84930dca2ac42819189154e1c140a586c711ee2acc42384ab01de151c2b3824d047e3f2c6b3830b154a1d3409987770a6242340ab809708c210c420d48478dd22adc423884d116221ac40388b723151b9637285350a7245b2372c4f30aaa1584430886310d222ec458886b0f7e22bc40686e52292462e5599189154e1c14363918b22fe2a948c6877f0d8e4624553918b156645fc552918d029646448c78133060609641a08aa2a3271b74376859aa32323d41628aa304b20c0c17f81372165463e5599189155a2a9a8c6c33906aa2a8c1628aad846a0daa372c55523122a9c38286c711ea23dc3728ab723161de43bb83390cf62ab48bf8aa506aa2a8c504810d018605828c5c73b0e9a1d741858aa48dcb1c1436c86e50e8245da8c4ca09227a2a948b18ab1230f041c8c191858f7e22ec430905ea30704b42ac834b02b9460612c82fea2ff1cfc185875ca2fb154c3b6517b86aa45e612c8302a2ef1ddc8bac6750cee166a8b9c10702b945c645d8860a2df1efc0ae516d955e1b9c55b516b817a05828a0c4ed092645028b4c86922cf21ac40651658a0a183439b51638a0645628b0c74722bf153c329876ca2bb03bc0a9515b80fa10028acc165229d052e0a591578dde2aba0a5c14b0d8e2aac55891558a8e425a0a5c14b1411452e1e08402955714d41848335063a452a3b0c8b1115d052e2ac814b028e0c9c553849306121b1c2768107063a2a9409691530f7e1f0445d88b1108a22b442b8335156e14f439f84a70ec2146c1cb863b080e107c2298aaaa2a7156419f812d02b945464319064a29f151c2b5514d908e208e4588822a2972adc552873f0eba421c83251498dd22ada8a3c8a31091451624984e70956450e8449064a28312ac08f913f908e22c43da513d8e9a1c1489dc3510ef144e62819128a26f17543bb51358eba1584843d087115d44ce38286010b361d2c33a8776a263096415c512f817e037a375c4990dd642342cd512d8db21b942cd512b90d61f1a894c5450ad5449e03780dea24b21a443588a6a2471efc45d8804a2431c1437784ff0e6505fe01e817ea23f13f42a684b2a23b15241d284b2a1030b4c27c812288331064840511b812a42ca88cc5e50bc6138a88bc74d222b1c443bc419782e617940cb51138b26161c02f8194a223229c887c86b0f7544363f487caa21716cc30851098b66199286fc62d012a07ac0ec409d813a14c23e6d0df0f99441e28284e2a20b18b40ea51038bb642da880c06502ee0aa40c8488980c6138a3cac4d109a61e52400c889100143fe3a0876aa1fb05dc1548192a1f702640eb48178aa61daa1d1c38b08460e8a3eac85f102d11263ea87ca830305a40c04437886e112429850f98b9e17ea87bc375049543d60ef81d8a1e70e2c25283a0a1e305a42d7817ca1df1f3444d87ff061943b63418660a1d713f427150e98d32184a873c03521cb05a42d28180832f01ac0cb508f809e423a398c73109a61ce243bc89b10ed04d609b8135004d1e063c08008a1c704d418150e182d60a4412950df91361ffa86ec6350a610ee61c88447077111161c585ad094a0e8a219c445086614c23f4c8ab0fd11ef609187978f2e1ef286dc52b08a11da63b485210ee143661c883b8a1af1d2436250d58baa184a442c191032600542c381da8f231e4444247d591561f5243ec08d084621f40e650d38cc21156314862b0a61061e0b890d3030e15fc2c08454a1a7002c00681950b0e075a868c7fd0619433e31681d68fdb039412847898f121fb2866c1330605432e0b88186a1930e4402885c507691ec61c880510b8a0eda3c6c78d0f611f7645587dc88ab065400a81d6889f115428f844ea18f422c0ab479d90be1e72862c4fd2187153425a50c18f36205644d8814a17f023405250bd82e201442e28186a17721fc85cc89b0f9942de0328194a16b16ac01c818090e31e6405247858f0a21c42be50b38c66075a43ec6430fba22ac43e46698a8213ec2b446678cce160433450b1873238e2857c7a1019b22ec3df40cb8196005406650ad953a02fc64d50aba09e1c5c80750a996322c5c3688b0aa14f133c852c1312147027c29850a18d7e16d437c509f813218b40ed509d86d6228445188088f2b15943bb852b08d1186630c8a1114ea17c45394793914a229c3c98795104e1eec1ee84c90241426e44888268c33186450e85ef143518662f985f51539185e30c857f0c2d426624c84fb09c5381e0d3819b1c0d425e281856aa12b11d4208846aa12718cc34050918c6a075a202c7510e9e166a1ffc40509a20ffa847c391095e17041dc508d8c6218bc298508b825e04c4013508990c617fe45888468bfb17fc2b785fca10f22c443150858812109a420c7951081420e1e0841108e611aa237c479078211ba840c3c108f211aa83fc74d0ef541f623f907b8a86159a83cc7470edd41de31981daa0eb154c19b8158a0e7156427c810705a60584838c12320df1efc45d87b28603074c0eb81330c6a18dc29842ff860214bc17f506d8b6a183a32cc6590b3541ae324865b0b3541a627c82cd0e39419e1a19062a0cb155427385350ac1418e086815ca0c314dc213505f8aaa13cc2b1505d8a6e416e2aa855d89e61572049c093012e14c282cc16902fd) (ReplayFast.packedGroup 6 0x46d45528a09020e04b48e3521f81de04728dacaaf222e0c6a080c101236948762a5876e955f052c55a8ab109e215545538aaf06120cd455b85390ac221a4435880d243e4874552521f863a2aba90cc4110a612abe0a58ab515622a9c2788555155e4864552921f156e14e4185856110d221ac40682d306ce0cfc504521fa41e0c6a90ec2d322f5486e146829d0515486618d8aaf22f31d340999178a3e31d1c8bc4aaf82962ad45588aa70aaa0c6c19c835514122a940968aaf156e14e418588f705a60d9a557c7410aa6041c8a987bf117621848328aaf0dea1daa554caa9064e2aa418d91f1242f0b641c15215823e444438e5117869e445a15bc8b1113d0ad615a84e1056d484e2f79211a3a61c62907c71123d147c65548353063545ae29085230605457624986d109552aae37a84b49553052c55a8aa714120b4c0838aab154a0cfc8a987bf117620145548ab7226b0c2c1b34aa982962ad427c8a09020e2a9c1698aab154a454c3df88bb0f66048c89a91f10a0201dc5544aab954e28241a28aab154e04cc504810702962ad416984f90ab245ac8ae520d86aa445a8f8d129226b2aac553814b156a2ac42aa84f123e22adc29c856110c221a443288bb10d6228c3df880d0f6e0b4c504810722a6047c55280ef0266054c1849134a3e3052c55a8aa709e215545048107241a2a948f89152a41b28240838aa702962ad416984f10aaa2aac099832302a603bc08f87b30f6e22ec45187bf10ca158428691c6a4130574902d12306d547ae23280caa2f70cf41b34aab954e0c6c0a58ab50a42148c29985470a9a154c5588aaf156e41943688863116222bc8bf8aa5155645ea8e3c0bd02b544d61a28366954717fc44f431ba38e0c9c18d48f58aaa13c429c913486370c6c55b91c702962ad455187011412156408688f502ca2ac42788539059a48142b0886910ca21ac45188a70f6e1c7409186c70da201dc5578aa9218b126486248f59546282408691eb1562151c90281530a52482478e88f51e714816551814b156a0b3427c870101de481408f911120d147ae504855906362adc0a58ab515461c0427885390ac2218443488bb10d61efc453920d241e15645518127026647aa906caa306362adc504814b156a13c42ac85390ac221a443588a72419483e0a9920520d14836380854d155e1b4483447fb91621fea905c4930732129a904c54706362adc0a58ab50d8e1b449028aaf09f612d23f9c8bb0fe5481e44f871ca40b0c6c55b814b156a1b4407f8aae8637471c0a58ab515461c042a9832f0636059455884f10e821dac363906923bf155445088a310ca158a18dd1c702962ad4551870106362ac489484e50a0234a46928a09155204341668f1124062a941a4812d20c61efc3e188bb114622743d988510e42477c091431ba38e0cbc2a98aa302962ad43a08f1d1a4e1dac3b685bb141223d40aa81530a6210dc077862b059a469c332831b154923d647a8133026204bc55281d31dce0bac78286bf04c5480e1978553026646ac13e8152a40304cc8f6484f9176213c26651ff8e161c3c2cd431b86a20c6c34e907ea3fb093c14a51fba0be47e68b4836aa38f2a8c0a582e1156a471c55350c38932430a8fbc6c70e3947d624291f38a02159a8f8c7bf117621842b1480f9022203a8aec8050f660d9c08f830922b947be119836aa3db154c19a8152907f224441f51eb954a0d2483151e98e821de28f3c0770245479637a854b0ed5478e03b8e2ea38f0b1c8e38aa6a3c31044234431b86a20c6c1c251df87a613328eec4f523b717bc39051d9814603728ebc49d0a6147562ed8612a2d722ec3df916aa3a7131c1ee51d18e121cca8e7c5430906159a8d5c31b23554736264811ca39701dc08e455f89de157a8e4c54b096923de402880d117621ac3df886911ee05723e4c8110f91471e12182331f854716297876aa3871f0c14a87f591461fd28e0c11f237f21948dec8a30f6d46ee31f9056a3731c1c381859aa36f151c8d051b581f2009a8d9c5530e8e0c8c3b551ab8e8e1daa8d4c805101a22ec43587bf10d20574286856091331b5c3ff8363913622620a5c14b0e0a0d8c553913d154a46a439984ff0a062abc55885352355460e0839182a35715548d58a09025a46c6083815d22e215728d7c411235b19ec23451ab869628228d3c10b0692469a8b7c555025a157c43088bb020e0d2c8b751a986c60b7c5535171a2e21efa8d3c4f30aaa04b48c4815ca2cf1d2c3a4859aa1af127486b47c78f8e459c1b451a58932152425a51a3863a055a8d0c4990969467e1d284b0a2572034895815ea33b3c241b08eeea337126425851998aa6462a8cbc86b10d146562a98766a3230b6c399518f8a9e189c34c9108a31b1d048c5c3350ed54626837811ea2db041c8a9436386c62822043c3c509c50216042800b010d0d8e08383630e9a1d045528ab706160cfc8a987bf117620148abc23306d144ce303913286c70d8c55b81070e0a1de419c823315661efc45d880506d20c2c552835515464526162836a86c7041c2ac870502961de43bb833915661efc45d880510c208cc8a487670ed60c241b182c10e661cc428290e98baa16cc87451498a6615142ae8ab0956715648b548f7897e1582372c2c10e6d052e8ab86e51562140c8c4870511ea23dc0a586dd0dda)) (q (ReplayFast.packedGroup 6 0xef420480bf08b620e445d88210f421ecc1ee80df037a048a424cb4d0a06151c0a5824d00ea08f491585671c4e11e45128b47017e3a34412c05b00fa1ce600680c68ac314143068734848b4a74122814b00ea2d2c27985610e7212d45a4853520ca21944518825163e2d0c04288491c820e645a28477168e0ef41ee81bd048648aa58fc2c9163e1ede38491648f57028c0704739829601d45a58b4d20be08f443688110f56037c05e8a248ac3052c03a8b4b09e6155470e8e2f010a141430687370e721c2458f810b0f7a048c5a487b70dce228c5a888650a72158270ec14b00ea13cc5a6824d20be08f443290cf1f7e38746ac88a30a0a0f943db81230206042c2718709163d12d627f84b4a54f04b4952c33922e512d62a6849901fe12d2951c39907b14a8631f8e46a53b2d2c12288690aaa13cc5a885390ac20b6c58f810b0582219445187b72533048c948c0750295495631f9254a31b056c28b845a896b1bbc25a4b3182162a96279855d8aaa157409147bd89e61ef4832493188221142497c555023615763db88a310ca15723dec7bd10d921a62a986e923191eee2a986e9066a2a943b5877124e509165a5814b169e09144348b510a721eec95084fd25462d22434c2e1169e2d2c0a5892f1262154c19a8869168617d425885350a6e2d245a2849901fe2aac37a84b909a642f41d7828b0536096412e87410efe2cc43b791750876185c512834b205921a694e8aab16922d2c19a855305c2052c5a782d509e64194434886b114e4a443889298a53b2d2c5a7814b09a613f45a483350aa60b54279906510d221ac453929925232d342f887230d8e43fa800c03f00f909160a58b4f16964a7426982451686141c8008b510a7212c2800c54d02962d0c5a785f505aa4a4449789310e821ddc37887670d321a6c800424582962d3c5a584fd16924a94269814b05aa4a645a6824504623f0a952d2a316a14a8629c92a316921264952814b05aa13cc2aa856110d2219443588a3114e1edc95052a389e64194434886510d6228c45387b725454a765a58b4f253a4a9c5a852ab8b6a1be4954c5890c214a9e0a582d51b1a14e427985550ac221a4432886b1146229c3db92a316921534952871d0e46132c08f812301de06e425990bd1eb14a962a686c701fe12d2951c2d50da24a8638e84cb246d4a765a7929d15562d2294fc10b053144de38791368de31bc436f9174a53b052c2a982d509e64a745a685f120ca21a443588a70e461b1c8c6529da53224bc49887410aa60cd494dc77125261db294cc92f12624a5e3a087770e82154c19a87710ed64a56370917487b717d41ed4aab8a9a126407f8aaaa52719148ff47718c9a1bcc3b85291969e052c5a185f5251f185c8044f89834a3e22946c7fb0f810f9e1f384e2a517150c23f8568a51308f434a5227a44e2092943c8b7106b21ac41a484d909a22da424c4e90926209442483df094e17a4363873090470ef484283d9104620ba942c5b90c2549fe0c58f8e904f1ccc39b86dd22651eee5a184b18aaa1574434886510d6228c45387b724a10f6e24c807b09f20b5493f84cb098e048c3dc87bb112221ac41388a707b61c8c1cb86c709614a0e44884c7104e0f72928c4f905aa01ec2fa9250a50315542b0527f893213e416a85f524fa1c8426488a5114e224443588270f760f6c08d839701de12ca93ec4f905aa01ec2fa927b8246444439052798a8611d422551738ab245ca93bd1bd024549d607791a0a4e71d143a1859aa4e314bc3b7526f91462092936c54523e9494692881228fd7226c3f5526ba24a1c828c8c7090dd24642934c66b08e1499e3888356a4cb0b2c931c7010e414986184863b0ed9497e117925d83163b2a92dc5e90e3d49662fa807907320f7a92bd225104112a624984a8a4ab10242155253896244741d58664a4131564904525189961c82927c62723fd493641288a30f49492e91287a0a4931a5c923c8a1244f228c4464ab58ab247d423e8483156a2d0c5a38b45104202fc1de84091176489a55ad1f508fa2d0c55a8b46915f13fc457518fa31e1da2922c2c304760daa921c7050e6549063e1923f8fea0a623c5c00910be1e2a8d8c559236148f617f8137216705d4859523b8b66166a91cc107023d48de03a8122a46b07047045233892603bc25550638ab20d348315231878246b2917d09b0f712136435884ca45b20443d5522b8296021403a8e26a45346f43d252279072116a912c8bb1071488e3a3831f0dd21daa910c04100f9433e0a5808500ea3872092c175219d046e09284bf023547263f98804a33f46f440448af893222ba891c4bf097a0a6288ec499233d2ade24c911c956b17d427a8079155f0ef41ee4aa9901e0db2447c891111d2a9e26a84e10e652a9638386010e5d28263828778915f1b9c8e447e790221f9a3f2c18b05311efe44887e48637042c14b81ad0245052e5548aaf02ca0c6c184814b156a2a9c50482d3020e1efc552833f22451efe18e831a856f0adc457431b955e2aa40b2814b156a2a9c18d8aa514120cfc08382d322a62adc3df5215867e041c891c3672246454a895c559046602f48958368a38f1d84403431b86360d548bc51b589f2485255bc8bb100a47ba558caa30e392abe5588aaf02962ad4278855506360d4c9078ab70a72158443088bb0f7e) (q (ReplayFast.packedGroup 6 0x10aa9b2c82f24de435a98dc63f263610929b1c8b7232e416a9b0c67b0eed4a4e3269292a6bf102440147038e061b129aec04b07654d6e2968450a6b314d4273839925694d5e1db85bd08a14d560328198a3db47b419a9270a6a71d043b35351a116054a44dc3bd113548460a580790bea4842413c705104d4d3e3a0934d8e0a1dda963d26f105e4b1a9a5c41108e14d262e290d8a68f20fc43353458992116a9a1c349025a41a29a0c45f08ba132499fc51702b54cf61e0848aa67717a434b9339847a052a99bc39910454cd61cb86c723354cce26e8470a5c301dc9705331956212aa997c339163d4cb602583b4909b21343ad532b820e02fc08e9329a37a4bb2993c4cb15494c962a38154a5b711ec96d5323890a151c2808568a6430ef405f931f25d9440e88184aaa63f49bc1ee51cd87be0f7425291cca63b10ac98dc5150eb54c6613e827702a54c5e186878790021e1a98ad27725d94b9e27b86c709720e5c1ef92e707b14c4e2648122a62318ec357530f808a01fa986c39700de10028fbd1f723414c2e39d9300a5fb04cc191874725f94c2602d807ea60f041c44dc0bf11354c163a68778a607030474652b782661d3495b53018ef21ddc19c866b02c2117497fc83f0f89021e0318086a5fb1db43b585310b7618ac33252338d8e48ca97dc4cb0e391c362f4840084bb1c3412e86c4a5f3024c05852f789f62aaa450c4fb11414bd6966911124c54bce3a68530a5e3056c28c875aa29b0f7c12dd14d094d043e087825aa59f02a496752ef813242ca976c7c3107a226a975d2cd22223872974c63d0eb54b9e264871702454b968ff8776a5c713241ec52e189e617bc1ef83dd0992131c08e84a50e314b7e31d8692a4eb1b1c93a4467a11a119c20d5263859a498a96ec2c105794b6e1e0846aa5b313f455552d78cd61dfa96ac3350edd4b4e1cc92bea5a31c1439b52cf882a1132966c10b059a048a965c3bd08b54b2602283b2a58f1b44909482d822220b2962d2bb10894b0e2818566a58303344309280a57f14d43689089a0ca422425352bd90c24aee066815aa57320cc42552b78eee118429852b5895217fc43192809083210444952b38c7e1a4a958c5e90e69096e12d80eca55f17041da52ad8f261c8294ecaa3094d4a2e1de845ea40f13b4368853d095645042ff84cb240d0f4638084ed09261b4429e8e1d113a227c42785ff07a2129a92cc40908b5494e28b845aa463169482c522b8a6a1b449409089095546a62f08198a31b12e4864828ca28b1d043bd511f8f16215288ed10d04a9446e1e9884ea20b16dc1da5103a27e047286bd0d70e31427e417909f219e0e5c36384b88f5b1e043d650fb8da2387287ac12321bf46f485b50d7898e0f5a867c5ef0e4542de4328562a16b03344308562a13f49bc41785ef07ae131c39050918e821dda378c6f10eed11662048458a0fb18ec22850778b6e0ec2703c3c107f52cc61648b3091ef1b1c3ad48bb8082011425948b1822222ae03084e291470ebc8cd48a18a82159a416c10f004d1bae2128459244a20b218dc2c906351b6e36d86ea9137155c8c648978932494a43ec5a910f922462aa91a8910f155447b479389ee1e4a180c17506012216274925890f713cc8b748738a6a4512437c47b246105fe2d8817e90d705d4442485f82ea441242ec17521e90e8e2d483a290b7069470347ed82de1fb2408c1692169057e2ac815e8ac715542b1425582de0952129c16f04a5095e0b7825684a305bc12841cd82da07321cfc38b073d0e861c583a082fb05a40be445b8aae116a255c4930955129e24984a682c715640b1415b8ab2056a0b0c55902c1117e2ab845e88b3155c22c445d8aae11720bdc16902f51f6e40887da90a321ac42847a990d61ea2414c86b10511e0e44d87828f5f226c3d74833912220ca3d3c8910f4d1f6644887d88d7b228c35e481b9146206a3ebc8a30fad20be45188a0903f22c440f482b916220ba401c8bb10551f8e45d87e28f1f200c3c74859900621ea40cc8031031207642f881c8afb22ac2be43bf91560efa3c0c8ab0f01215e45588868d7b225c35e457d90de15f242ac8730af9146e42e851a90a7216428d485190b6146a415c8550a35207e42b851a899b214c266481b90a21332207c82b081d0efe40d83be903b20741df478f903e0efa004c78f00111e1e3c380088f071e0c004418f82d6063a2afc5550abd41a6086815d8ab20572833c4fd0a92447270ec70120d1333e2ac906696a3126488f4445807611125a7c17521f52d360b990b6969705d488d4b4982ea427a5a3c17521212d160ba907687630e441d843b787220eda362c49d0d8903b624f80ec833305cc0cc41d382ea074a0cac1730329064e0b98192832305cc0c844b9893212e2259c499096512de24c84b688370e5420d43b387220eca1dac39107690f2e1c983ca83b705d40ed41d582ea07520ecc17503b1075e0ba81d684c705dc1314b438a024a2a58fc74114112ad61a9920e944b1c2c86b484982ea437a41cc1732205061e0ee81869043140483e4245848a052c4108b4f1072212404280750a8e289455a8e409093151c8fa483990422d3c2a3814b169a17c41268075047a48ac7138fe30a020fdc2b348218a8e052c2818849239e47d42b38b451686021423e8a2500ea13dc6678b47020e) (ReplayFast.packedGroup 6 0xf349c882452532089c49f8b7316fe2df43688a2f102e2ca41a982bd057206241278237017a0bd43f18b3a85eb041c2ac853d09261cfc096834b02b61f043e287fb0bfe1d8440f87bf05ea12ac253875b0452072431080f30c7e18f43389005073d205e36883cd1c3a227444f9393019a418a113c24527224a6411380b48fc71354269834f2261089e122850509aa134c40b8353057a0ae40c4892316f228b429c905f10c21f8c43d80bd046e2ce418c81330e9a0c143bf81c70cd6089a491d06510ca20bc4919291278a28d2948d06510c621840668535079a041c12c93b50da24eea491c535274628ca40bc81716f22c9c29c93a4902f141440b906510ca20bc43080cd124e248c51a90fb1441248e8328865105e2184066892321f64d0c5a0492794662cb49a18b3e902f09142828817124e248c5104927a5224192491c10720ca218c3b0882b10c2033429a83cd165e248c49386d1257e48ac9c9803b01e2056c9d393a91645205e3a684d306a21dfc335831902660c148328867111e2e1440b855116d218fc853c2370d25205e31990a703ad02d605a8817048947c609991f08f1f1e3c0044817902e2ad499d8941127a2ca49eb93d306f208dc7e182cd0dd22df299dd3d5156a4cec49c8937164e28b49eb905f06a2218459c80cd26854cee19787410aa61db431d8ab520ca21844328867019a20bc447933b27ba288470e8a32a7bb2ad408393d91c3a249449493d727b70ce455953d9956a25344a48b2d27ae0ce41a89069025a2cfa9ebd3d3065e1d042a9876d0b7647a4927877aa6774cec96853d58d8e4f4e3a08553065e1daa9e8c26b06054e8616093a0902f0dec1bb874123d21dec387870b102e250449e85530eda1dac9e7c5bb279b189c2cd481786ee1d0458f8ab506f6205c3639387164e2ddc82f93ada24a38729c3c2c10a6a4e8205ac24527224a6405a8a2d020e2dcc82f88630ec221840668b790a724e449d69387279a483459c53cd8e7e04b43ad815b0c7e02cc05f8b6321062daa9c3d38702954eb61938a2d16e6417c433888f16f214e49d68b7725222c9c9e5d20d10f62ce29e4c07505aa2a9205ac0b516fe28d429a93c7274a2cba9e3d20d276b21ec5a0529190ca20bc93185f10295401640a840e817321543ea839e816b09149c89299252202d41938a2f01720d4c1c09005020e08ac1e680bd01be1e843d180cd276940161a98a2f020e14f405e9005023212ac42280cd02c20d2c9068b3aa00b28bc8028ffd1d260d2c065846520fe2cea4a5c00d12954f0e12c93bd8e9a0c0a9d9c075277e0b5445391d1a21e048a4a5c5510152431a05cc6c70da247445be40b5a52214f4122939125324194431886510da219c2ff882f245a223c05a84a7095600ec05c894b278628ca4a5d06510c6218406683cd128f041c9dd40b9879a1c2439b933b029618fc31e93bd21820e7a05ad39125321b1c36880b523a228ca05ad06510ce223c436922d10ca46f49c89299064e4eb436889471296041c3638683029608f403a80df023a02cc05a80bf017203bc07980f1094a1e0c5b7828d0f36420c85e93bd0cce4eca9e2c6d127874efc0a553c1a0ca2194417871d09961ef29dfc2d50be21c8a9dec23d00ea037c070808b01494eee9c980bd02b54ee60518156a76f1e04438533f817e4cfc22e53a384b24e7643d8b3ea52314f4122939125320f349ce893b127e2ca40858a2f276e4a449d18b7ca523052c1649005252238bc1fb92d0a76f1b1c368924316f94e7629e939d276328849d2d3af27414e7683288630ec217fc4158861019a14f4122939125320f34083832727624e9425384ab071600ec078939d12464e9c59193a9276b056c9c9c519025a4e4a9cec53d20ca218c2ff84ab01e2129c01d838b020e219441787611056218406683cd21f64e729d2c6d1165a4ebc9d253b38c7e40e29d8c10720ca219c44788630ec217fc4158861019a14f412293ad094e12ac1c5803b01e24e849d78923274e44f45918b1d275204b40ad53af8592052a9d6c6c70e624cec0a5875700ea407c1fb8e32a7470b3497591411c3a01cc078889d113e0334415876127464e9c05980bf16ca420c5b653ab81b2056c051812702ad4ea605980bf21062c929cec947274e2da49ce93a3a74605829d3c63f0ec61d6c28c85150e7e056c215830d011602e43c353a58a7a4e869d0814aa7470d240ad851927254e8603a8aa51662041c510539f8a2e10aa9cec0b3017e420c5b7539b817e03629ccc0bf02b54e5e2a88530a72b0d4c8b38778a7271d842ff853d094e12ac3ae875b00760c3431f863d0ffe20541cf539189da13cc5b9529985824e445b9905f10ca28b48de810725314e469c982c105b24e540a588a72722465c3689065165201d4975539585820b640a585f10e4649943688b2ea7270b0416f8b7d16ee28cc08392910f794e465978b7f02164e3e03a87bca71b01d4598538b83024e2640c87d2a70f2de45938b73270b01d429c8b30a70719fc33e859aa70316f41da53798eee1de4335833926f2117a9bfc39920714df605f92caa573129c95c842ca6f714ec84292b9094d4de642187c902bd4d169a2815aa6ef17041d853758f9222a29b9d19725014dc6417871ca6df1d343bf536da65a055a8d7c477235d4dae26e8402a6d30f0423453678a2a)))) (q (q (ReplayFast.packedGroup 6 0x1da29c3c23701bd4b1e31f842aa52b15f4409523785ca0c3a493c2cd240d02d6122816501690f3e97f845e816b02d412283cf156a249a8a0c2d5246d4006363882f1c393a5e04a81d69d1f11dc2364e8980be4002493d3d3065e154c3a0876d0b76249c4a08b7b127a4a4c94a8776924f1eac3a0832f124e28b45ba8b3922be2d8c4a1c53710f5249e9c893d3065e154c3a0876d0b761b844938339128623144648a3116af4a4c8bb4943a78a24fe0838ab2924f0cbc2a987410eda1dec49393870d3a0e0249dc04521b1249e4a1894527ad1eae9e9832f0aa61d043b685bb02660d4483f830523d2189c0ba84d923fe1c7e1ca8530881b01d490f43cf8f5609149c880b5079e1c441228353081a2dec517920d0efa2cec33d8b6d019602fc1a58e98881b10345bc8a2d0a724f2a206c71106a6103451a8a3314621b4490687790efa288c39d874b0cf623d40ea8a2b0196030474482e71d31103629a93c70a6a48349ce86d1029601d416a93c0879f0f3c5178a2d146a28cc9ec8a20879f4e442ac8107081a249c5b98b7f16522d645be84930a7a0b3438080770da2048c3d987b5221e213c2ff88a7094e0f3c38f4927881a041c9c8892716f22ddc5ab8b270a7224fa493d3dd1276249a49fc077059a2a9249dc107063204cc1a8874d20fe1de418286750cf613640eb8015001a027c03f85310aa2121c9d18e4110c201dc066900516411036083855927220f34963893b127e2dec5b98b7f16522df4249853d059a1c04368914101e603c47478b3b025a1cfc9a187c10f8617fc40f882f237a206c25384070e3e048c02c886f0b46173403a8b6d0bf2103442c80089d1f0c9c09983510e9a41fc181867b019602f41a68e8f04d63a5a963d3df16f22c9c5ba853927424b1c59c53df8a6a4f749d089278a6a041c9d18861019a249c9e4814aa7430c6409983510e9a41fc3bc83050cea134c26e870b02ea075c00a800d004245d430493a107021a8c03e8402a7bb2e0c5958b8127b343ec8929064a7ab01e406f53c5819a21849d153b5810a08bc713492390da48b406f4817884603623d5c245272202d4382881705ba0d4c3be866b12461eac5178a2d144e28c429a855f0cf621845159225077a030422f47aba27a1eac5bc8b7316724ea629c887a8f571c143bc87490efa44f49d487ab27454ea64a08b7b127a45d489992778dda1cc23d5c1070efa2184432886d019a46f49169277025a056c05f93a900ee047407787aaa7532d6c33d8b54a4ef48940668b33167a226c33d8b3692471c1416e850522ca250c4a292e0902f09149c880b5102e248c5178a2d1442289c29a80771662052a491c245227a49dc5bc8b7316ae2c9c59c853912464d0a93bc245227a49dc594929916394e8e29a9280a4ef091489e810724ee4d0c3e180cd237a21848328b5900ee4ebc091527796822cec29e906510c203349d44923819a21842af48178e0a4e4493b8817145e28c429a8922a4ef1c145bc8b7316ea14e4491d3a122c9205e382881701762caa40bc107227a1c1416f9165167a4d0c0a587c300ea0b2493b47e3a2e2419205dc2df22c902d61228165048a4e4405a80bb0fc62d644918077102e4e8c5be47e3817602d41228ab52722205c9e986c70fc62ddc5ab8b2700ee4baa3f1d06510c21f8c06693d914654b1e9609342902f1ba49e940bb817609149c88b7316fe02d45ac8a2f276a2ca45178b7f020e01dc5b9853d2722205c5be86d10bde4b1c8a691030f861e941cc80ef16ca154419380bd2755205e3888b7f06a62dcc29e893d12820b7489e877916761cec97084d523061f043e187c50ec249bc8de888f102d4b8616e92e0a76b01dc12293bb276a2df29ddc6d125d54ed689e8b3b26864ec63e287a7274f08dc463c0bd01bd205e1a987790efa0af43a5866b0bc2464c39885e90d2a052c115807b07024734184875c8177091405a88170a0e02ec16e868306a60c9c461c247070102ee12280b5102e141c05d8a2d164e417c43080cd268644f459c40bb848a02d440b850709a64e4405d4871861a1d7a05dd06510da48b443291bd10c2033429a913d27424e9c03b93a91442042c08e80ef01e603c405d87ab864e1eaa05dc8c711861a0c1bc823701be03847ef80b70176123c3c0841d10e11eae3bc83810a4214bc11587ab02ad4ea6083900510f62c729d3ca2716424d0c59952e18e12490c1a987370ef21df437689478baa459a40bc817016a251c5bc8b570a7212c40a54947a72202d48328865105e49bc8de92e116be289c8328865105e49bc8de92e110c6218436880cd128d4e9603b93a38bde4bd240bc0b5102d4e4e16e933b8ef21df492187370e961d248bcc5d50b6a166a40bc245102e0d4c99d8b8516ee28cc29e832722f24e7299dc3530e221a0c16e87370e661df42ea85b50c254a6629a887a902f091440b8a33165a4a4682f9131820e21840669005869a2aca40bd13d20be21840668817145a2c9c9a18b38902f14d49d8887b227a4e9458e47bfa2ce1dda113c349025a21840669068816b091405a82270f7e14145be84d3102e248e55a8b28902f0b348f4837706f21fee11b8fc28f7f14143df905f156a1f8e432882f10c203349e986c71c3a4f7451047bf9466417c43080cd27b118f6298830505eb18dc04f81d6844f02d428284d509a6) (q (ReplayFast.packedGroup 6 0xc3a32cc24f065e1d043bd80012056189c8f28fb11ee20bfc34e91e90e1e1c2c37d8b1f0cb22cfc59a8b39167a199429d86f30b7e1dac143854505822ceca42814a9ca313c4a01430f9f163dbc1728f6c85271d04197917d23d21c3c3a0877b163e1a648f480010e821dec313830f0526093c1978b1f156a3dc417f8e511f4e2c72728c293292e394455c4f4d8342069c7a64e5192a625545c992930be22e42187ce51061e40aa34cc69922150c3e3a0877b0c4e0cbc8f28001049e1d4c1ac8fb11ee2456c9c885bf0b7a0c3c7d6515ba3d21d043bd8627049e0cbc17f80010e1e1c2c58f869d0cca19648858fa68cb324ac4968658a0570cbc809c74122f93ec61ac80b50709394619787411ca245f27cac2eb167939463a0877b1ca21a7400082469ee727e42f789c49ee35184a454f3b8032006c8ff4e51a3d2000419783590e820e14728877b0c4e3cec2df948321953cee7a5814a9ca31db42a580b48f9b010c001c5bf2195000619791e90e1e1c2c37d84dd09a61d043bd8b1f156a1d4c1ac85530eda1dac313865b0cbe195437a948321b25274885800102ea0784835838507020b040018e5105261f3479d8f4b8342069c7a74f3b8036247448f85ef22b6242a3e6cfcd1ebe404c815819b0b621f32728c96112ba14eca4c816512c9000e55a91e90e161c3c19787410aa61db4a518b1f0caa442c3b5949d0cb6197c37a877b0c4e520c86c875306b2000c7c88f951f1a3d1401e85b1293e48da001c741065e154c3b5876d000207841c0827d23d21c3c38581eb156a528ca4e875306b23d1c00187cf10020c4c7c740038b4a06040be8039006a06cc7284001956a47a4385870f065e1d042a9876d29462c7c32a910b0ed6527432d865f0dea1dec313948321b21d4c1ac800100063dcc7b78f6d1e7652847b84003849e0bfc3b680031f620a4ca5282e51e96068447d88ff20d5000e12782ff1f5a3e9ca534001849e0cbc17f8ab523d21c2c38787410aa61db4a518b1f0caa442c3b5949d0cb6197c37a877b0c4e520c86c875306b2000ca548001061f0c3c7af40018ea652ac175800129125292a55d4a9202d000ea5580029f170bac1788f8aa9573e3c7a380018b4a0002001cf951f1a000c7a2430fa02640ac001c5b100030bac18780030ffe1ff485c87dd030200040e654a985e2529e14994a592a6255483554a382e6066400d906a800715dc2b882eb061e1ffc85c87eb0302000c12b54a185ca0c3c2d2803d293f1ffc85c8180a93b07bc13d8380a9370bac7d8549991fe25a4a42896aa92f0bc41728faa9f4f525c17882e51f4d525e80982eb1f595256916886ca92711d42b354918bde4082a47d3910c2152364a9895522e9522e31981d4a9133d841498f46a90f06b479e548589e217c49359280a907004400991fea90317849aa547f8a8213ec2b5547d89e24a02378c6f10ed951ee22e94798a124a02a3bc537250151d606a8e80a8e713cc03b8563237e4b32a38c86520b951be43c85f8a8db1adc23286aea8d7162c2c88680a8d3160434052758a9a466a3d6c02d22e60584289812b0252015440d80f5071a1eb28edc82f237a49d28dac4f123be476a55bc4fd20ce2adc36380ef2369519e0b5816f052d51964478692a817502c43154638a9a5072a30c2ff060604dc0eb545f8a724a02288c7c5107e1f0c2ac8510a8bb13e42f78077024648bc1ef4511817e0ef440d851108b5516e8de83bd28b302fc976545789f2047aa2ac4f92749514e0998154a4eb13e470e9275023d46d638091b4a8a314842918304a3ef1c0427c9343025a1f0c8c4882f01de47daa27c3771df9513688c8198a89713f455b40ed81da009aa24c047009612ca378c74125261bc20acd1ff0ef9053e0a7852302b1511e39f875ca88b0244064544388f619ec35a440b8a221024205884f10aa016440e513b8e9a44eaa20c5f9287f21643e9543d9dd23bb41758edaa8771f8c8345439a7120e7aa1bc71d056e1d8a32cc6270cb150d62a794338cbe1db2a18c65f08a550be232848aa85b102422e542ba0d602d2a14c6550ed94dc69b887c2a84f14ac3bd53fb82164fea558c6d115614fc62a193f0a84b17bc79754238c7e1cfc3af542187321b4481d541f87323c8a558cab1094d0f3e1e78162a83b04cc18c8152a57314ec1cc92b890a3214445b4e7f81aa39fa8c4c10d231241a2995c3bd2655506e38093f2a8331d2c3bf5417a1721e6a5a4c1f716920802a0ac107231245caa09c07715494cae03b932aa82317642eb84e2a81f14d4255540d89e63282a05c82b08554e462da9390a81311cc22647cd82fa1f3418951c1a3824172a03c10b023d4cc629d9330a80b0e6425454038e3a449494054018da24cc29ffc4f9105e46f439084cb023d2d1e1818b4705fd4ff600681d6a7f7041c52353f987324dea9fbc47d0ad94fd60f58124a7e713ac368853d266146d608591b4a7e3120c2b653ef8a0215aa9f6c3d51e45392e7258dd101ae39ca9f5c343021a22441b353e982664ef29d6d3ad250103f61d680fd16a14f9e49d83faa7cb032c1a680bd1d311ede16e87b6a7c710249f0c0c326014f7e16a807502354f762a7865308954f2e368871ca78f141430683faa78b41bc9a153c18ec21f029d1c23706963f42004c81900114e862108802a73b01d406f53918b66) (ReplayFast.packedGroup 6 0x223c4054fafa6ba3ebc1d95553825a0c2c895555186164852420c6712a962104349554fa7ea077c7f2554d8ce2552c42092b2aa9719c4a165549a38e0da2aa3c00b001a0312a8bc63f0a7e223445992b32a2e1d6aaa2c50108f2452a902c0bd068a48140b055438472052aaa0c409017e056ca9fd2ff08b549269248720aa7b0dac8e48294a6cf04b419f92088a17142c9b35505867e041ca62906f210149ee2a384fb2a09405627c82d30e413c2627c927a9dbf3c2478382e71dbd3fce15b875a9fdf02b41988faf81f6053a7d4c131014e05527d0cfa11f5e3fcc17590149f433fbc7d482e51f413fbe17882e71fdd54ee1c9849b09c54a76275929caa733f8c3528fe4aa6f05dc0b982baaa6b16dc86c553380b654c601f8080aa5f04bc0bb82630b2a422aa96ccf109c554ae249853b103d54a6a1688410d29549e27a853f07321b4412dc25b07ad1c6e38d84bd0e454a7694e8722909b13ac4265525851a0a1435f8262aa47232c4668026aa4323c447980268ec71d8441586d1245603bc3b1551f8a9a04cc18e951d81fe054aa8dc50108f215a2a8cc53f07322ac2a8bc73b25ad508e2a384fb01fe4682a06c53f2845450627c9140a5d713e497552d389de4b4a9dfc4f9277d4bd627c92f4a19f13bc867512b868a44aa9e1c4f9281940160869004a57f139c95f52cd86aa4f0a931c4f924c547c627c92cc8d7b0cd48f84495892a1af2207c38f081d0efe1c683be903b0e3440e44af8b8212ba34cc5d50d31524e2a19492a1c3154c87055158132074a967c551259d05fe281924282d305a40bf43a3806e0e8a95ac4e70a6a4ad2a74c4fb29d1544e2a292c2863f1d1c18f91e4aa231f1c0af550f8abe219ca86c88f0d2d1c2e387870b22ce45d43bd50eb893243aa233c5310136119a375c4090dd5542e14682850d7e1be29c3c077270d54261c895078a9a541607f84b2a597102496555038616508a8ced19d06b60d7477555018dd21da2825c5f1209553fe2a981548ec714fc3ad87630a2a0c2421589458146053a49ac9350c7e25129dec31902660d449de54fd8c7e1b4482b54fb8ec21d6a93cc391072a49e2a10c4fb0a82466a8f6c5850b2a1be41c88a0113b2271c502942113dd40fe27484f513e12136368884ca07b154c07f86f523d93dce81e8fd90d0e40fa7a8c0c508e13d16297876c9c2314dc728485b9ee627d2187c30f1ea2216c7a281b11c2153e603a8aa485f70bec29854f79eaa07e2a7ac553072a126ca05c1330e8e14c29eec391072a4f727bfc5370812502c8324f51861e388c7a8819f1efd4f1e1c88393278d53ce2a684b28fc71f8c0ae54f186a6098aa77c99f0732269242ec09510b953b61699456a44f2abc9138696a9d73ec433086290eed213629e884d0955381e23d8e06a9d3150425944af895e0eda317c5d50c5e166a99dc5030e0a4cea915c4f1245547de1a482cd23ed539e85a8160a9cb02fc0b054e38a1614648d840eb81d60a1a1dcc04b0b7a0ee2a70caeb15ca1b4457654df80161ce2a6ec26d0605536e0608a8ca9b305dc0ba8306a7eb02549fa54d78d8a166a31cc6390b3553568868256a9a722441b540038092000aa68c5812195533e2dc94cd8092432aa65c5db0325532635d8256a98f176c14f8192a98b04b48b954c38b72530602190caa97f0fdc04054bd8ffe1fac12954bb8bb652e602f8198a23b1aec072911d030152de02f807ca4f7041c93d54b58bc2064aa59c065032152c630e8642a95f0a140f28156a95b017c0ca54ab80be0642a54c05f0bb60652a53c0c1017a2852a52c58103b5528e02f818f8bc2065202bc057031d5286344949d8b9217e2a4cc05f004d525e3418fb0a91f192c2cd548981322d12a43c0bf1581520e2f08b4ca8c300d40bd5441869604b48ad5403850e12bc14253d7805e41629b2c62d03c22d3a95cc5ab246e42ec32152698b921694a209237806a41628bec3ed219115be2b785750c85456e05f90b502bd43861919452a05719c422e4fb18c4e198233cc4ff0a961b9c8cd43c78cf20f1c2344fad877649a27d3c3f10b6e01141db4f8b89d24ae27c3c5b30b761cba7bec21104463df27b8c4ef0ac53dbe2a880af02ad3db627a85ef26c93d560ea81db012a08027a4c6bb21c13cc631685bf03ce1992795c5f10bde2bd2702cf311df21a2c79540018e820cbc000917c8527098c145400180021d0414993d723d21c3c26e84d3163e38147148f551e921dea7aac32f0e821dec34e86551f613d261c88013072a1644010801b0d3201f434080c50802123c2354f3f83b607da714c741065e4792000c29327ae1644010865f03ae197c0004e0b89e2382c2b14e0d911e219a000c29327ae47a4012870b156a00043d582629c175194433400185264f5c000832f05fe24b47d18ff105ce3fd2702c16522510a4e0ba8171065e47a438787410ef62c7c1498699291e1db4350854b03f23ec2701c3cd0c1d0a4e000817502ee05c40b98e0305263d247aa82131e7d380e0ba832f02ee0bfc55a88fb12020d1c0bb80011fe90a4e008817302ee006403e82928cb316f42e08768861f0c3c0d981a7037e380a187c30f03720684705430fa90e3812149c2930372068470642939f0e067c71440eb81d6098a000c7410ef640ac3138293065e000412791e90e1e2ad47b886590326))) (q (ReplayFast.packedGroup 6 0x52be1a98380a5a714dc51d84b114152ea640b8b51218a1b8c37b92d909fa54242a68499064e4b4c36385371196292482e88630ec228841208ba9146e1cfc3ad863b22ea1acc1f586aea91b259c40b94af291a0d4c82e8865237a041c8a095932b3f09040a55593864e0b641c0548dab2613c429b928110ca46f443080cd0a9a0c9c20e84f1020e4504acf918d0dee1b8c47d88ff2b2e1c2ca46559f8582048caccc0771579564e2a68499064e1074099958d86a21d3483f957b0a6219d433d841aa95f205c19384fd218a2d44a8486f70dc64b4ca57410f825e043a969c2d906a64b4aa57c81716a2431437186f709fa54242a684990a6e13c49408865105e218406686c7064e2ea4a5782c10e3a1beca46d5970efa460ca4654afab2e4b4e1c08241217a0a140bb91750e161df25d4c32702660d449f4826b06a21d34ac7957b20fe0c1412090b2902f2ea440b95a91481205e40b8ba92b5213c429b8a3b21121b445ab4ba9902e4b4ca5783270a6e56945d454af864e14dca578ba9975212c45615571ab1a2fc2969c8172b2655c416c92d2aae3205cac983272ae256549695571ab265684969c53709e24a0443291bd10c24894066959f25a655c45c45593ab260b64acc55ad8a420d443bd838528a209045a5559989e214dc9408865105e218491280cd0582566489d86d10df61c72ac9c3272b2656ae1a88382ab1b01dcac64817902e56a616c83272b4f5684aca55a585b256561a98382a95f0b64aca434f85b20c9c1a794af05b20c9c1a795a4a95f04cc12c916b295e0bfa9cfd39f22e55696099825922d60bfc1428157012a568e02480b0ab430b64193959586a60e0412080b4902f568c2788537250221948de95952b4213c429b928110ca46f44178861244a0334193959f1e4e1b4423d871d05820e0c19c8351102d5656aca95a389961becad1559fab32567aad1c53709e24a0443291bd2282218491280cd2276568cacb8a0aab471df4335867b14164cfc560529b8cf61d0494d8776ab2b14dc278928110ca46f4aca95a19482566e08391411585565619395952b3614dc278928110ca46f443080cd2b3f2d5c08391412b3a565e19c94c52b2d2d5e19388cb119a29243b8c55327a61d043b886e116ae1db2acec0011595566e19395950a6e13c49408861244a0334accc3510f5641fc524866b0cf6041c99f8bbeab2b14dc278928110ca20bc368871d0e3217a405a959504820b04a2183810672205e95f922b0da214dc278928110da48b4431876110c20334acb95710e7e28fc3ad81190182205aacbc93f146d565629b84f12502219441786d10e3a0b04ac9c0b52b230904ac7c3510701557e19a955eab1b13c429b928110ca46f49379089073247341ec871709922a92ac5c0ef09e25626166810b2381561e8cb905ca67b100499e83fe93570334802496792ce311c53389ab1742417443080cd2b0d26ae4b389ab189e299c623905d10ca46f443080cd09e20b349a1923917be03bc0b392009357259c5338c4720ba219443080cd13562e84ac3d20d23062f7a4d5d1bd105e041c278855513561c0416691f127b238749a192390f5a31043638bdf01de0ce4861958589a64c12ac1c8a7232e51daac0c399206d557602f8080a0c31d842ff853f09d61b4425390612a5542261cc908892cf259cac08a45152e557416c832709f214fc20e928110ca20bc8de8a1b05aa13e48a080750996046c38e80ef0d8e1b44548854d12d1560654b955d0a7e042c16684f90e264a049ec8865152220bc2a6926323b6470e27e861892cf259cac091c29e3f0d2c78f5581a41a303c0838b1122821eccabfc0cd230555f623684710782123aa0ccfb1283219828e1cbc9059a1c0408391c3181e4d0c1a487c3105e46f43fa926323e20a640d68b10a3870c9c5e4813306a21d34181824f059a1c040839005069a470aabdc74d21460c12abcc07725cd55de1cb84b8aaeb01dc57b496792ce55d4aae55718a7e13c49408493257e1b44ab855758a7e13c49408861019a460c90681070a7e13c49408865237a55ca4b4c969234155ce8a08ad8aae3218c3b088610ab214fc096873f1006418620f875a92cf557429f84f1250221948de896701de03fc9158bc3059a48e24b3c53f09e24a0443291bd105e218c4158861019a259c160956b0e024d0c38e86d1271a2c2c56c891b123a4182ab5cac7020e45024b3c53f2ad6153419384f125022194417841d020e259c1668e1d23b61b1c4b4c4fd2319259e278928110c620ac4b4896720c255be43d8b90a0c3153424c8327083a04cc3a6835127d2055c182853104c2028c04a84070c6e106c8308397097212cc37b84d32adb4e0c9b7556b8a7e13c49408861019a55ac8028bc2aad714fc278928110ca46f408393d92ad34504563555daaba2a7c655905d10c203343f9956917a248348c18c16aad3041c38082cd2686305cab3c31906a24fa4127834d0529559686484b8aac705c4142555daaba2a5c29b9563156a2912ab1c4f925024004432555d956a1eacaae5561820e03bc08c93aa912f13f444b555daaba303c5e493430f86400680093d2aabb41749e980010d8e0ce4aae555f8aa603fc37a918caabb218443280cd105e531470e8b90aab748e4aacd1bf20b5555e31d86c70edd4d467f7833126a1555615b871aa6bb) (q (ReplayFast.packedGroup 6 0xce41a995bd0e7e1d6cadfc8ad019a5312adec2cd171d56ee3a98fb10cc2161c31495bb06f21deaaddc7130702442c80783530c11403e7e1900f0d124022adcc1f10ccd56de1728b8f15ae01d497555b585aa2b5aad9d3c10eb556c620d91ff2ad956a611e8ad6ab4f08f40bd559d89f2041c7f9873f27662b5aacbc5bb0b7a12e2a78c5830b1e198278fc32706b21b2431f854d16ae1d4c20e946302a625a43719597029e04bca78959d06a63c3416a8f1f15ad56767868609859a1822a78c1f103ea0dfca788284ab2f15340a98131029e199c05880fd2b13123c7924b5786b21a0c1e981650a8e4c8c2b6856b09a60c9c0a9852f16ae0214acb810d0e020594a3f82d90a8e0c9c0a981310a5e15ac26a84d309a215b4a0e93f7264656241208777168a1a6ca5a80cb03f201b40b8827b26a23ce436889c124fa2442ac4c16505b2151c1938153026214bcac4814eab2f0d6434183d3064e05942a3941d029e054c2978131264615b42b584d316ae565c120808505b2135426893f7020e1ddc5a2869b296a032c0fc806d02e24d449f1895eab2f0d6434183d30a8e0594991808505b2562620e856b09a615b405880490ef21ddc1ba869f296a4cc6187814a96af0e1c35187768de304b440e43d392ce0f4c36486f1266213c4077958916ad562e060942c96af03fcac58ab516ad562ead48a48a663562c998558d80ea285a998c0ef01fe56a49158a408de3563407784f90e020b34acb8a9b065e238c47093d30de21b1c9988a8eab2f0b3438080ef27e603fc547558d94860c9c16c8ba9145d205e06681628d931b2440b83d2a5cb41bca2b4817821a03bc166945713561eca364c3d312ce205c3644ff39fe61c728e9c0950161205e27880ef20ba21948de923905aa205c8e9920d06a256720e7c1cf0609205e27880ef20ba21948de923910c203348e988172b2e0b54ace51d389e203bc82e8865237a48e416a88630bfe14dc8ae881701fe2b0a40bd05d09e203bc43291bd24720b0419380ff2b4d1b261e98967083a1b2418c8133291a44ec33d84d90196563405e81451d011dc60668ab28d93041c36483270ee225944b18bcd0aa6474a3b8c2d925c91b2619380ff102e2e3c261c73f025a15645e0834b20c21f04a6243d392ce0f4c26186c90ee20c64ad88a9b0aa61d1c3b68655145d56c63b8813306320b3420e8351291a44ec9f4867b09b22a1c065958d018215347498a8f04d61fde3688ea88ee329541a38a1902160b34380818b05321fdc88791408d93130c1e989670d920d443b8948cab5f1534ab2d0c52ac956868a08b08ab3f26ac44e53e58b761be23b8c67b27c91b2636483272b06304c4c589890ee1560e1a482cd09f2043438093430f8620bc8de87f524c6387409182990d8e06b49e98b14aacf0b34380882f0fea387414a86c7049e0a2220bc67b082d510e3e191bd22811b26ab382cd09f204343808b3b2b060ce4a219005061a1f0c3ff882f237a1fd43f58e1d24720a5436480e504ad560e1208ad7045e0d347e8557180ea2b5aab3c73f025a0d2416684f9064e04342ac8701083a51bc9a187c10f86418441791bd0fea498c70e8123052a0a64363824f035a0a2c5848183030a153486283b50971510e1939442a8df04b41a4810d017a058c3e191bd2282052a9e2d3c52281510e7fd93e186ee3c72378c5530de24f4a7fec7410ed9130e1e98967083a130c521834f064e0b647fe53ad8a9a14c27fecffd05aa286294ec353070920761de954089870f4c4b384c310394a6e2fa853b07324a728e9c74125361db45dd929327c5207640e8327083a0d3c40bc2d91ffa0b6419382d5102d20765d5810709f201dc30481230f72426c56285f523a649f2261c3d312ce130c40e82d9064e10741a792e59ffa0b5455a8b14903b2f342a98327020e258c4b2874125364eb43b68bbb25264f82261c32707a6259c20e881d09861b1c36890c517820b641a78ffc89874b94261832705b23ff61a98711295e3ff43be8ffb0482522c7d282e71675130e29f810709f215645c7812d0e7e4eb456291410f661e5c40188a909861c729d6c407081221bc5dd52e5820e13e420e834f158a45043cb88a90e3a484637d913a903b0b54160832707a6259c3048817ab3e52ba304c2d5158901662e68059103a51ba1e9c8170c120f4c82e8865237a47c4a39807514211eb62a684b887a74174432882f1c3a1b1c9e984f10e020c9c1669263021a46f40918861019a4d0c3f985550f5a124c368957110360d449f483d3049e0c6c57d47ad8f5a4172304c81712ce48449d6441790de510c29584170c124b92a46c35120fd47f63fa91fca75b042c166832709e214dc9d6958324c638742f486c7218a52342a9876b0ed214bc31d815701460ee4940886310ca20ac8de91f128ae01bc1ff847b085a10ac25284091509523608585372792287a9d6c4f10a6e4eb408585370d8e1b4486293c9142d484682e8865105e38743638865237a218406693430fe604343d686d124224f4c969d14115b948461668701021a559a3d6c4f1059a21948de923923e21c0408688610fe6519c0668555069a1eb28c6c0c11d411bc63a086f097530904a57481792ce52345d488170a9a0c9c20e92d305b24634363853709e24a04432926f105e56841209211144d5686193959385b2) (ReplayFast.packedGroup 6 0x21769f78383201a41341a985ef0be20b3455e437b89d64572181d03505260f4c31f80ef0a7e0dec0a181391f421cec39f8aa310ba0ddc134830290bb14fc077863f1f421cfc551873b0272050c3a9841d10ba4044906860890bb1a0c38993e504e20c0c1bc95c886f70a4c1e9863f06f63ccc29f829301de0f4c81a863f1f421cfc551885d0d061d4c20e866706560d4413493e8954713e46038ad722ba2a8c9df4fa1909a1d6c58488b3105e4efa42ec37b206a13e414983d30c7e03bc29f885d20161824a28920d22ba21342ff873f113e4efc56b485d86f621741a986092021217614983d30d060dec20e87530cce0cac81a80ef06fe08ac42e4f0f82661d34182485d89f214fc78786090e2251448ae91472a2d0dee81a829307a618fc3418753083a1c4c9f2827d06f60d4c304900c86f714fc14983d30c7e1c4c20e8753206a1a0c9f292ab064e09f4138900f211e03bc2ac837f27d2401c096873f1f4221343ad885d161222b416a837aa00f2b5c2f882d5200d428605e823701b918ae2de862b0cc140d607f82928c7b1d3431e4fa589ea484a7cac03d0b620e843ea87d120b1398631686609b0b161c33043d381de1d4c1ac871307a605942a380ff1b0a0b047ca84f91cc21b4485482d917861c049f78fa518cd3ffe31681da9fdb3804a3a8efc9f4b17d403d92ac9f2b0d641e98165264603fc0428e610da23804792c07700ea2bca730c35907a605947308f389b0b03fc730835907a6151c0b287530e2636141958ea927de0e0c1a98f390da242a45e18c67020e1c0493e4ea984820e1a6c2c0ff1cc20d641e981651b0a0c9c1c1835316563aa43688b749d530b348084d859cc20d641e9854702ca4fdc2b68327070e1aa43558d851d521c5c8108f1f8eae4132754c0cb017a3aa2730c35907a6151c0b28753083a1c4c84780ff201e0c9c138827d27de0e0c1a983511cc23c7c7d481db255602147828ee71e463c747978e0105d60f545f64f1f83aa3c7c1668b2a9e3f3fec7f68f951f4939860b2838306a6151c2b584e509a615b41c393ef0a7e4fdc35187771b0a14bc0aa80a3059a0b5455e8ac3158201dc99b4d85819602f47494b57817e116a1bdcfff1b0a4e8473042938ea610745ab837b02ca151ca0e8f251e3e18fc193814f02a604bc81a82d921423cd4a7881f5052542860b287530cce3cd27b4c05b00f93c7e792837b02ca151ca0e8f1f16ae1d4c20e871321420c9c0a781530a5e0b642b6856b27de47b426884d309aa185c3bc877706ea52d47b48fef09120214232806d26a254bc0b8828a9ed304c43a9841d0cce568c7b450ab86a64452850cf2506f640d62a38165064e054c098814f083a0a340248ebb03da02c27dcc1f50ccd3c961bd81650a8e507478f8b570ea6107438993e5064e054c29781311e4a0b6413d92ab1f71403e2c0858f0df13ee62a381650ad64fbc26987771ed20dd43bc4f69968a52d40fc808526613c961bd81651e3e0c9c0a78ebb1e4a3d9e2e181ed29993c962a381650e261d4c1938153025e5074a8582850b06098c786c35302ca0c9c1c14ebb82ca3ae6193838689870aa4131437b9e3e2d5c29f875306b21074364863f09863ae478682c106f60ddc1be8f2520ae3fac81a866729e20b6475d81e7040a3ee275dd0271d763da414580391ece0b8cad34f6784c6005c007807d1c9206c456287012b393c3675c83590d9218fc78f8b570a7e1d4c20e83271ece0a347868ff783de199a7b3c32707020a347b38f0da0ae3c348064f678ea61c4c33381e70b7e19847d885872216403c304834f2b821c5c8558fe304123eda786c6d128a13ae626183590d9218fc78f8b570ea6107438993e5064e3ae41bb82d904d6408c81893e91fed3ae63898f1f0ea60c9c20e8b5727ca130c1ac86c90c7e3ae481195c906f23c3417193e904de4284a858f67209a167401c85f121de4162786c713083a1d4c9f2863f201a5714ada44c386b21b2431f8f1f16ae10742618f0d1e723c963688b0905b217c403a92f517813c363a9871327ca3cd2261c41d16ae3c7c1ac86c90c7e130c7928f330da23c34a28c2d516113c963a986670656053c0fa828c89871c4c3a98b5706b21b2431f8f1f083a0c9c0a793e52b96130ca0e835127d251441bf90a103be02548e990b3007e4dbc269933d2b11130e20e87130ea64f9431f95891e1a0b3475881191bfa00fc79283f52b9e130cade55cf9a421c44458807cab9b077c8e95589883a5622ae5c5c1009643629f2d4f127c956ee2f8904c9e3f3c7cadbc16528fd4a1e0839398855b14fc21692870eb50aae15682ab09c53c7e2a68b5706b21074364863f064e3c7cadd8eb9204656dc171941d06fa3f94ae38f670072569e18687ff2172569aadbc3590d9218fc193841d16ae3c7cadd90230e263cd41bb903105b23fdc8628f2b0c2e41327fbc6c704d656dc7fb55bb8ea61534acb86610c5218b431585871f62199c24c8713221614c4ae395bb06fa04ec0fb55bb829e56e4add55c78a9a09ecab255bb9e6e3bf43448f2e9e3f0c9c1ac86c90c7e153424c8b57083a25a436386f71e3e56ecae381332b920de4a46874d27d24c14846853102ee0e548ff55c9846e3f92ae3c63f201a14fc20e95c12b8a262c4c495bd0e2241149ca877d0cfe122aae2c34b2061570e388877cab83))))) (q (q (q (ReplayFast.packedGroup 6 0x10749968bd502ae01dc29792eb2b0a2e1caded3832b5f1c443bb55a7a84649ec12283970d8e13ec29f810709f2151c2ac812d0e7e569c31f95af23ea568c61c95bb881202fcaa0815b098256d640f87c0ab5f0cc493d839128461b8c37b80ff09f6151c20e92af265a00440ab852f2b5e308c1ed8ae8ab5f45d43bb92670ef5569e29f81070eb622b445b80cd221e056c09180d10559568e2a394faab3b151c27d94fb88f2159a95dc53f020e13e405f94fb098e3fcc38e851925762272a7dc0bf081214fcaa0845b0a3253ec41d558989f201dc2f7812322221c6aac2c10717aa2f6403b80bf077a4c52851d0a30601560e38082c70e39545e2d9860eaa1b08d45bd550b866a154c3b69297a5264a5aa3ac0ff28e94d462909350a93f0a342dd950aa6db1b443ae5189a3124b9616991fd820e51428c4d18901d60b545735189a31247f408380eb241a2e7c0b39201200a03bc97251d98e1e1dfa8c4c4f923fa4db40758bdd025a0cd4083871323b22e7c9a191890f8603bc1709566a3b303ac27c91fd26da2f744d489a7020e53143e187c50e2246f43d39297023e259c077824502ce41d405e823723b14d262968156a3fb03ac6259349173e47f45ee949f187e53c636894cdab3e3872a4fc1672a3d51d637b90c2a3fb03ac12283490e02041c075841d06624d0c80787c323fa51d29a4d20d269151d636386d1187e03fcad7828aa69303ac5ee8107269253143e191bd22822b9aa28c233240950ae3a09428a83f0e5c5a853d18186552a9d1c0c302c64bfcaa546df8eda1dac36f906aa7432d1480881310a614dd636390c4a48f1c6c923868ca6db03ac9a453518a5e055a9a4c34506962f7242ec82d10b94cde1699550a42716142c586109b0b15fc6c24af38b0a162c307490983da533a378c559025a1cfc830434f83c2199a181c05b018903ae0758303069e1bc4341854702ca107438984f924260cbc89484d30a0215b42449337010a185c55a93d30e821b1c37086f304f61db43bb827d0c76189c0a7866501462424a5a81f1061d24265798f8b121624249c153378d06059489485010e26185c79785ef0be23c441668ab51579484e2a3816527de484a442c05126911bc63788165110a0cbc8948501010a4cdc91495751c014cde2a3856d0d523ff2442c1070de208ac2a38165266e329458c807522821ee484d87a7110a31c4a8d912f19394cde0b29323242702149149212a6633ebca0f4ebb8d361dda378c54702ca10743898ebb0de20cbc89484d30a0215b40428ab527a61d04370827b0de61db43bb869b0c4e52d434c84890cca0c3c33f891d123641aa914c0751c01484e57d91ed80ee3802378c54702ca1c4c9f780850de22c6430b91ed18e11bc62a381650ad6134c89d93ef27ee1bc4901c22f1df947b62fa807b1c891bc60838add15f61bc458351ab810a380275cc659076118260b2832f070d0d3e1a782c106b21b2427c80eb0c123ae409983190aa61d1c901837727a246aa304c34f058213e41ac86c901d63ae42a9832f0c1247b49e980010d8e09f41bb93bf02a62274066812722e547b656b8ab52b062b1275cc107162a08f403a80bd024648a406f4609867200021a7c34f1d722ad43044eb99d720d3c788837900013ae61a7855306060d6436483270d06107475c8ab527a61d043b680bd046e3a347e18fdf285e0b343bb86e112c62594387942aa21701d4784481787ee185a216c12f04c50d3e07583590d920d3c6098b15241a17c403a92f517990d3e083812d162a450405e834b102e1eca181c3030d8e508c18186c70a9a0c9c216910b20f210b407583590d920c0c363841d09f203fc1a790c5179a4e94636510b885a04cc19383030d8e1074998442da4260c0c363841d085a0df4882442d864e0c0c363842d0ed203ac1ac86c924260c0c60991ed06ee4e8a216c0eb064e0c0c363854d083a442c216876b0a5e4cc607f92ad8a9a12e4862959726d910b660982d9085949f62a684b9218a053cacb932ca4270d64364868306061b1c20e8f27222a123a8f6c6c7083a441288ac0ff2189442e20e83030d8e44162a6832701fe25a2181d5b7060543be0c8819300d24462875c4fb236e4abca7450a981fe053a81ac3ed11760ed209ec13d0a610c0e07f8302a023027c0ed485d878a43aa18fc17102ea07da181c3590d9203ac181831f10b90c0e075830305b238a4609842dab062f32214c4290a1210b2181c3590d921534075841d0605403e70e937526850c0e193830310bb041c27c93b316291d462f7904086071bd44b4429389a6135415d40eb85260c0c81a875102ca151c07583d386a256142b540eb8a8e059436883d30c7e1a0c38980eb10ba0b642b593ef09ca185cadd8af290bb18fc0b283270a8e1a0c389885d27de185a075c54702ca1b441e986830ea6107438980eb04f20b642b593ef09a6139430b808529d615fc57985f11eca39140cf81931f2d2bce57993a51585402e03a85f125e903ae1e98683083a1d4c333832b29e20594363838707063fdc1a980eaa00f543445a4751a06a0c0c368829307a618fc58485f1020e56843dc823d2a1918ae31585bd0a621d443304aa387d64412181c293206a0c0c5518f329f430c3401e85b1293d3cce0b28f389547151c0b283d30c7e1a0c3a9841d0e264f94955832704fa) (q (ReplayFast.packedGroup 6 0x1d04a8551b7a36e14c2a2cce5d1c4e034474652f9817e102497c5405821a5392a00c1e523a54f9e1988244a7a31c441aa936ea74b154c9d250d789ea435a9dccb4b0609471e19b942a86cb471c1b253a582660c8c0ab51a38a7e45fa8c4c133234503ae075800f23114df6363909ca6f71bcc370859aa66b0cd43b6531d8a0253ea97cd53f02c1435e253884b0bfe426c44f90d6a52f17c438d509da13a1c728dbc74d2af60c1489fc6370835449e11f836ca1d708cc06e500d84660b1c0869204898b02fc204853f0ab204b419f873f02be56743e084c5103d3fce2a391769d7319ac9b74c35872e49ea5cdc0b3224d2136204937c906f04cc18e90ea904713643bb400fa5ca003a378c4fb236d109e28083c108f20ff2007c00f0a8e3ae437885010e9a47d4213920d23661db42b386c70c7611e441184f9020e4ecc57180bd0e45208ea668ba0884f109c0078eb90de2151c8fa8133241a208c41b82cd174a2e74368863f0a7e041c05e8237109a03bc08c815701be028c3d1884190561d8498e48378a8e47d49068823026613e441b8107200a02f411b87c30f8a46f43d3811f01ba03bc9dc4837820e13e45d28b9d0da24ecc55d48239882313ca788ba0884f4bdc0078eb90de214042a391f501fa10744118b9b02661d3424c8531080e508c93d80ff072e18ac0ab80a325f221041668ba50a7e02f411b842701ba48b441b4841820e21045d2863f046e4034aa7826b060d2e6e083854717420b34420d1db0f864012411c54702661d3424c85310a021c441aa95a30efe55ec182863308351c8e11b88408de3003c90686f105aa0b3455d46f18de2003c75c920d083a04cc87584f90a8e1c8c60f8b970e02208c61391b30d8e44fa411c53b0c7e1b44a00871d1fe603bc44f81571056028c2854723820e1c8c27c93a517391bc600781331d721d34a6c920d083a43ac08384f90a8e30d441182cd12b22e845ce8ba507322e6c29d86d10de130d63a6920d29ea542c8d98c2317421b1c03b92ea9047151c27c841d001e04cc75c90eb241a30d40838823184e25643688701227f567c38e48238a7604cc27c85471046028c0ab80ef280a44fca2b4823873214ec27c92970e025464627917700ee208c61e529787322e845d28b9b0da24dea61ac1071882307c03b91770246516c61a50eb81fe43aa5cdd177241a2e6a875c54702ae429e27d944921d53ae618e800e92b348345cb46dfa4e61b7a40ec6c7201d003e972881d001e0b54566495788f20f0428093e72a89003e40e897112ea003c08384f90a8e0cd497b8bdb12ae2f7c3918bd50a021d042b391990eda11e437093d117b1255e5ed841d24da2f5475c83992b0a11f481b481d801e041c2a3812d266a0b3419a92f70e821dac3b686e10c76207494b85010ace11e48538b9b12ae25649e8c409017e4c04387906b04894a5e3a0876d0c761dac36382cd09f2429c5cb8b9d0bde01dc1cc853b2299429e3a0871123d21ddc19c866b298a1f1444790a6903b151c19a87410ed61b84379876d27a2516420480bf103a4c0494b871124da2e82a2cc741187226844d1950aa7a345dc5d089af135a56f299ac12d001e041c27c85470e824664363933527a214042b3847927662b8c05f954102b6131c9b853d189f256249d98adea66b1d048cc86c70a8e0cd43b6810709f24cd4091914100ee4a5c9368ae8a66b13e43d98797019a22a4a62871d06721bec8f452979336266494b8c22a58b02f43d393868e470e64a2e43d7905e49bc391933507ad4aee11f8b18801f4b9400747b590120daa378c3bd094e451ca2c446f814e20b21edc0bf1bcd003e0838547001e2f8c09683db188a1ed461391f5189e1bc45f1810707b6151c0968c450f6a309c8fa8c4f15da45042f8823d0f661ee4066888f02b61a54059866b08dd4a0e85780dc8f6b041c2a3881d073230f48bb8c4f28ba0b5457643db820e04b42a384fb07b647d4ad18c4f0de330f405f815b0f8a20fc9e843db89f6309c1ed8aec801f041c27c8547001e1ed48fa86f117b62f7c36893b315992136426837b0a324b12378c6f1020e460c3e191bd22822b923dac53f020e13e42a387b517b62f5436880770732129c8a688450bde03349128bdf113645dc5ec47b58a8e1ed416a86f115c91ed608384f90f6a45dc95d86d1183e3104784c0770bde048c78492830f714aee08392bb0de31bc496bc7c123054aee60f958918811ed6083853f0e7e04b4ace84f9186a307437880770f6a048a8bbc67b08fa4fdc3ca85669f4b01dc7d2400fa5760b540078acc855b4e0c3bb400fa84649ec37b86e325760b54166824506620b041cb83910d8e03fc27d853f020e151c096873f001e47d4ace917712ae2e845cd863f270611e4156936901464d228bbc1070a7e04b439f959d25ae18fc8bb559d8ab256ea96bc7110e7e04b429f81070a8e1d6c45688b5019a223ca62815b067202fc8bb82ad0146034c0ab92b30a5e4b5a8bbc54723ea568c61c400f8e7e0cc493d839128461b8c37b86c701fe14fc2a3841d21924abc9969403001a0044007815704c614bc38891772b3a0ce4a6287c10ec22ba4ad3c63f0eb55676a0c877f168a07fa753c0bf0ce23a9a95dd27b28461b8c37b86c701fe151c12283312b4e57048fa8bdf0c7e4aecace8bd8ab8325c41c884f90a8e) (ReplayFast.packedGroup 6 0x1c6408c8f310d12231a798d46709e21e3ca2f8865105e0e341a88107237a45049788e1d15824dbc37d871906324fa490681330e9a0c143d583590e2602d4acd8f3104de5852798c28d1fce3cc4345905295830c641a893e904c24834278945f10c2489406681330e9a53643d583590e2619ac99f80b52b362b04a4f82009583061456088ff2705566e1ac855b0146583455f5467a5e213c43c7945f10ca46f4083914106b2156ca3386c91601519e1c6878f2af21b1c97884f128be21948de810722824834a33854d220a03fc16090c5213e2af2abcc4f12ae744c4a2f54678da213c4a2f8865237a566a978c38d02661d341a88319060a154488ac77b0ef21364387921921252fce05f93408f1f0e343c7810720be21948de9141230a1eac8028aca9307419465248f5a2822b2a438c54d2c891e3e906838c8d9f0b54a42438da30e0e32087c0f7021d0e362ad88f50d9e260c82f838d10c2219406691bd017a041c0b0833900024b4a367c35917e50e3622b80bd020e13c4a2f8865237a4504436922d10c61d844158861019a14e42ac815b0a2614640958129071a1b3c3ad863f15a11b3e1ac86c70da21b3c11b938701be01cc3c785170c7e21c421287ff102a0e823c7cb8b20fa2fd21c6c865237a20bc43087f309e251cc3809263059a47c442785eb28ce01c4039838d0f1d21c628c863f10e1260e47a9655130541f616c910493070d642ad898317e71b245fc498389e2158c43080cd244a041c5f9898300022ffe19c893e97e714e4278856310c61d844309225019a041c5ff965d17e618fc05e92f097ff13c42b18865237a49bc4309225019a1b1c368907d2cba2ffa83ec10722821b44af7854d2af12ffe88a8bfe91eb58bcab9965511e925fe20884732c9a114433592de91eb13c42b1886d245a25fc83e88f5276e2fc247ac0bd09e2158c43291bd020e4504436922d24de20bc43080cd0aa2056c28c965b11ea0c24567810709e201dc8679561aac20472b2dd1410aa21b44abc4b89a00a2e2283ec41109e2158c433888f10da48b42a8847321065934059866b046e037434980a320f94ede05e93869307596c602497f820e13c42b1886d245a218491280cd083a59744c1897f046e02f406e80df02b600ac038812b02524edab2ec1072cb719c499f5579959e55e456a56598aa202bc32e82010b8a114aabcc0ff2af1595e1a591b0aae713c42b18865237a55ccb2ac4f10ac6594eabf8860aca30614100564f80f20f72b26c41108e64da2b25d183200a2e42b17c4f100020ce42b1947990c24a4e066893e8c9b10442a9865f015e1db43b4845108e619327a8c07701bd24ce3e280cd107e2184a3c845a8c9b14bc295962f02ad1916000833909e25314066886128ee0004a15874122be1db4322936116c11916322864d285613743ba8f3b12664a4c01083951ea2273a8ebc7770ef219ac19c86b502be143428b9281268e1172202c59b080a475ab24c71106a61df2b23c67b082e21bc1bc9426878f46bc26e83c726c11ad63e280cd107e2184a3d43c788ee0f1a359cc0d0a6a53e456e43c78a5619ec1e3886f0efa0de435986b50c9e1852b22c0ff231159062a89640ac870cd48f25641894e12ac1cb80ef26934d24226563f959617c45e852658be24992b1ec74122bd1c2e3858778ac7716f486c563982665362b1bcec703363b62b1ac02f2c6716ac82c5631a26e545c8368766ac5f114c257c04f095d48f6388923cac5b221c1b4562ba82a48e4286955891030c444008880a55f12cc95791a0ac5303ac57f5373a6e62032b13ce0d0d29589689484d323d1588e077941481fb1c4407e435b86b60d7c77656218be208ec34a561fa33a3c4ab0ec17702ea0bfab0dd20d1761487637a921cac330d14556527d81fe1bd419a927d2079585e1de83d88fcb04341a687e4a33716f42dd919aa48304341a6906303164902b0ad3e50401584e42187c902b548f61aa92cd04b248f49b75067a89609f4833561186962f8ab07c3492361583629c84f10d9218fc940884110c5582e29681549113041c838815a80cf019c444555b8dc609728d8c53923614a3629c955a85e74a34179560980b6009a9e5c4eb2795581e36890d6a63714fc98d551989ea54629abd3570899581685a9342a9a3012404a81e529a2075ab01c50d22e558060869450abff42bc06f5283a506057aafec33f2bf713c4afcd0b5298957de29e95f58da245faaf9c23301bd0ebe37b83af097157c60578331029d4ffe07793feaae7041cab955ef97ea2ffc4268be8abdb203c1b455eb847e0da2af4c63f165515ce12b85730301579e05f95e581963a02af1c309029d57862d88180abbf467c1b655dd8cd64f42aedc31d0266054aaecc0930835575e03280c48f8f1f1c0ae55d589e2517a1bdc53d06f5574e0d9836cab770c84add55d1874a512c96780fcab9f14f48bf55c985a65052ae2c2d324295526185873f2a921d72a88c23f017e544242ec4750ad103f607e885d020157062869280ab7b1544addc0af02a9568e32b80af08a12aa655488a8ab3f489499f52fb897e4beaac2c55b01d5553e083815a87af17bc27a882f07ae131c8ee553f825a0cfc8ad54fb85a208e41b5540586865012a78c67b27a153961cc945ca1af14ec1cc85ef21ad533611c92baa8bb13ac29d84a6a8b7))) (q (ReplayFast.packedGroup 6 0x2bc461498d931a4edc4bb4b078582504ca7c8ace9407263c9db89788a2b1c148d785150cf64d84268839307921df43a480c506ee007c899873692674cfc2ad816709e6041c6348c050f8603348de88611266280c63183532ac62c1caf78bbe98c71414382877d0ef21d2c340860505be1cda501c505019a218438280bf0d6a475c940866b0a721df41bb87370c1618143388a03140a459a499cc05019a21843e287a718d213cc49992810a7232749db8c629267033443080bf12661ad494085390ce231c2602cc69267e156c0b3864f2ac214148c187052756301429c905b10c24f6c19c9292a7b726144c0870509e6156c3be87790a5614bc3a48b3706564f6c7b7862f01de1cdc160928caac34cfc382855b2ac2059a634c4f30ab6059c99f80bb2b3e033443092810a7212d4634559f8ab6059c99f80bb0e0a558632785512306558205dc7050175558627993ab180a2f9c29c80770abe02f4ab0832b166d4eae08380bf02b60584286833920b61df4430866b2b3d4cfe8c384f30ab6059c327855111ea306429c93ab2c8e4b0499f564793262644b2380bd182a417c4368867046e48b4447966ea67f13cc0838c03017e0584940833910c2489499f866b0efa1c445c9938d15b54eae083855b02ce193c2a888f517de59fc2af886110ca21b406691bd245a5a0407780bd27560cac59f5333a6661df2634c0cd10c231a44999065192931a68328c68926702fc4995685a6a24662b41c075159d5a06b3f810709e60472b3fc07717dd59f6160836aacdf0374051897e96af02fcb3785630a1a142425d815f25fe2d5ab3dc4bf08b9584e286905a88bb02fcb09845c84530d1411980bd045159e605f966f20b60ce4430877f019a48949a0c66b268159de3bc8339017e475c25f84bb2602145c1e755edabda21b2499c3bd126559d632b8452acdf59bc82d56738cae1204228432182660c847b75671a0ca59be9298860acdb030c8eb516186464582b35c5f32a1d59a6802917120b5599e05f80cb1d2959963028736acc746fc08e5661872a0e442294e4d9c9a035c745565f80ee2be2b2ec74d0e3e114422685bd0809596e161836aaca31ba48d954878186521ab22d19728bd58be27982c527d5580e3d991bd019a2194b0154d9a68e116a898d13120c9445606186710d6a0582327c55b02ce0c641a881330e9a0c142a8911502660c643a68351060a53642a8871f0e1644ec3bd864f09b2456cabd830104825942b0ac5390a6a329aaf7c0752bdd580eb01905aac1b13cc94653398aa2047407781571ede028c99c80e0966301ec59855ef8592048aab0c10710da48b443291bd10c20334ab08122ab63006c0108393018a11aa929d225019a02fc0b0815f0992494aacdc10702c1558e279945eaaaf45a42b1545da8ba555c21250eb817a43aaa57c04928014e7e066882b273d527e0688e36a90f0d140b0536f86962e1a851c74d02660c148518b4b09b24dba8b7c53722dd4b3618e92cca8cf08bc06f4495849e12527f3c6c71fcd510e163834306d54ffe20a80a0a7b71544057865d08a2114c1d3848c8e3f126c38f53b9820e0b4c9b3534b8a721d7a28ac67b0a294d1632b8450a5e30b4494b464d866e1932346c5ef0d194b4e229844f08221232329c6530902112a938c8c702ad456e0998147015e4ee286fc13302ad3cc60bb95629d1f197c3b74c7b86621bd47984b618a6a129a595c4a5178d25ee11f8b2a91eb156c1c681668d93550c1b546458612055a28ac4111d1d0f1e05f9225019a146428a9344871b156c1ac838d0d061b2419383c70aa61d043d5963d0c8a25f44bd950a8c8b000419c84f1025a456c32243c796c2156c1ac838d0d061b241e3810709e223d4a2f886110ca03348de9141200a2afa47ac10717722c14a219004878f0e342ad83590d061b245b088f5020e13c41e3945f10c2219406691bd22824f6c2a8832724e2316e8028ab8878f0e342ad83590d061b245b08713078e032c47a810718b60d441bb8b95017a0b347494c5b8aa20c9c9388c7a91eb04b447a965709e22ee4a398c5a98f713c486f92d298b704b44ef89dd1772316c1a4964722b631ea47ac12d020e13c438983c711ea517c8d8886110ca0d2406691bd02b64504a4348f589e2158c083886110ca03348de934311e949c6099874d22764fa418284d92146195c12080af1ede09b41004b61871a0d4c388877d0cf619dc3bc920d0ab60d6434186c909e20c9c16c94af04821a743519271166a51045b052718a5614842258451072242f40a0828d050a17040bb9166a2bb19ac1dd934aa1eb01dc87a5105810a185c187505389e217bc2b1886527fe427a7f3c3972635231e2a888c69e63154432f92711edd2b063358692918f14b409d84528f1f03bc95a4719846e02f4745438d89e21e3ca2f8865105e0e341ac855b25e2519c70e87190d9248345da471989e20e343a683510f1e517c432882f28ce231c978813306320c149f494d904c21c6424c854d220a14c4abd86f7072a18dcad84719871a0d4490684f128ce1e3ca2f8865105e1d344638e1d25e246f4083914110ce223c560871915852b06115877b0cd64acc55f48c785821c7437d87788e331e3c29c84f128be218c2ff915d01de519c432882f1c3a4bc48de8107228221b4916838d06a22b049b786fb0e3a) (q (ReplayFast.packedGroup 6 0x2f2452247b5a37a1ed25e4cb911742041c9024bc3859e0db25dac107059e41c25d6c12d23612e465228107176a0ce41a88b91175a2f240968bd1179e12d43f18bc2855b0b7c282870524861cdc37686dd16ae0ab25e8ca45176a0ce41a88b91298a55ac3e14bad948a2ed419c8351172253143e287a70f8646f405e810722c6151c0b28bcf27de13e45d68077023a036407780a3064e053a5daca452ade2ed42a88bd1179205941e98b912ad30d2c7904bd180022f44522810709e6517c4308865019a46f4b5c9569179d5ae6522913d23062e42ab5d1bd2ad55ace0b28327070955be52296b300022f4429f8a4506b2156c4b38bcf227a55bab5bc5050e6d5ad62db872ead672f248b180eb179d50c62a79430ab771544add560b8aa2582c22951cd82ee05cc15a4fb38b4647326f0cde107aa3a6a70ccfb307aa38628ecc193296a4762b58c8f501d55abe2d98660ac4b40947d5961f842e3e3aaf1c30b2c3d488e19c8a2f25ee488c51086bd14460cf405a92170489488e19c88c9118a578c19d92231445578e97b8339016a5892a1bd437014614ec31f93cb0da2210444f54378a7613ac31f86d127e650dc07795e2ab7704ccadd56ad929a4b9446456ab985e299cb54c0eb18995a9e11e8c2ead4b550c12256a39ca603446f756a1868a0d0419e8a36a1830cfc1a18ab89ef343040524f4b9e963de2b4fc5ef1fb1442e2f882d522155a763749395866a4e52883c6130c221c24883569b8d4259ba838c07509da41c4a624f1f9e3e41420e7c03d27160e7a09ac027026a073a602c39918090f3e1de80bf079d112634f966e80af00bc02b844920b15a662d59236955f13d493791bd155e1c548f3485d8a862172b22d645116d4d4e1018298a49f19549a9517b861645ea911d3950a8a1d1c3b685bb23d2493c83f427f8a8a488a0fdc1fd04fe07eab4bc06b032959be899874926994dce29c84f326e659bab0fc235067a0da28c8c5032321175e3b587310e66175c939559782160b3408f47bb8a061eea957c8bb255d467637685b30e6102e61c580b886b7587c8ce835b1e0d5356382877ca65b15c42bb94d503014686acb84b92342111c27e932c8c73126c24e85250a4e18e2b4ac5b7076d5a4e1f583b0ad1f1354152968e9dc33b8c78982e505e23b822b9c7df21721fac2b94ee385ca0bac77156918c4207321fcc3f907cd5a3e0cb819900d2138ab46cefd1d02034c72a568b802a003403e56898d0e52c2b43c2a729755a061fc8084acff1cb41f9861684ab1aec12a567b8b5e00e482c566f858a44d2a03c2c5280d479e27b91e6ac9701dc8d55647883a12841cc8faf1bed584e07d80ad02ad57060cf81b11f09568eab0933d091d567e71983d5203555862828503091d54be344868b20a9540e50f8a1b0c7e284aa80c5f115a952563b0940ca7574174a4a80dc9d834eac76054e79fbe1a2482044778aa2104423b95a2a9bb02640ed51b78e9a46da25fc4bf09920f72a07c27f29b9045e27b84c9022e0f729edc4f10ac54f5627c82d30e394e4e1a9871109fe4e4a9ddc67b269d11b628185470acd0f26234846d079203129d9c1b3246d3b0675f8ec1037a3b129d5d3ab036606bc78553ab9dea06dc77553958e8215143b546358c6a07529b0c55326bf1d1c191876ca6a70ccca8053418aae14dc9af533f8a964d4a99cc35526754bf61a08aaca5834b0480242cb8e020b2c3f252cf8e221dfa962d20d0e22076c31a87768a13230c43096130a114a4e92986b510c224ca93bc74d0eed476e14f8190a3af00ac2cf8423239b0f541cf517185f22d1289ac33b2269457e3168b4e992345c4aea4b4782220ae2054c133015202bc5a3415f825a0cfc0af4bf38aa2197c19b876e97130d5c58f4b578c1618148b3493382c2057c25f95c0918748940668bf2914708e49ea46b58f8a1ad441f84bb08bd142682d85630a1259ea36dc0bf019a4894929833926821df228ad25310c22d5a1d3c55b0aa2041c0b391cd0e0a0e9c3a08b1f065e1dac8af934d0eda0ce41bb83790dce19ac31396770a2a19fc36d8411210611ccad8912d0e33006400f80c48db713cc85a8107239a1c142ad8167074e2ad4197874122be4d3458f833906ee0de42a8876b0dce1db4313866b2cee14542799173298a143446192808a2b156c06586810baa1cdc282848d1566033443090650e3232421d3d1cd0e0a041c279893308221454841964d08e61414059867f2b620e9c3bc833929cd0e9e2938087018a007c96783a722cd145627985632ca6156c0b391cd1266145408384f30c9e1b6c19c835306e62e2445192809713041c286853902ba305c5f88995a58a1f12461c55b02ce473428a810709e6193c451c86110ca21b406691bd245a45cc5c4964b024e01dc99c46db8ab6059c8e689330a2a1c1432785510ef21df429787490e9619fc46185390a6a26544cb8c0d0db6459c27f88a2a39b4cfc2ad8167020e000419c80bd230a0582808c1332a5d2d86273940e8c6f139c5b0450f8c6e4042205c50f0815453616691daa20713dc8e6509f89ea427a64ec4f9276531a62a992fc87a3042c1e84ab7859a2ada631c4eb27753016274914c960f1c449ca4a0389da440a43ec16d10f9263629f95029187416c436922d020e193c2a8855b14062c1c4c6859b24ee16cc2db92d3028e) (ReplayFast.packedGroup 6 0x23740968ab52cae27aa18ac3530629495e281953aa47b48f489e8984a47b23748b189e3244712d494c89e0a42f0e3446e519f8a4e138a85dc61d0b56190485d93d69e8b148c7a25187820e5c028bbc5450acd43ce2d083d521e54586281872ea2730774a60511b8aa2055288bc0d31d2941b6280914c9b9b034c6e64ea984f61cba6f8c5470ad92e166f68df105d637d25bfc32b1d51116e1de83990812585c92b845a9683042c1669457237e51f24a4c2c525f91eee0858b408f2f4d7434944cd899a05943cb89490f760622590c6e70ed51eee1228b7f0f762d7c1224925858a51423ddc55b12522494522926d164201dc5c287bb16592e1607595051646458458e4b7f848a156c5bf80eb170a2c8c784882116412e16806824496ff2d7c4348b2c96f30dac5b3d19f23cd2d7e16291fc968301dc27b82c50f6b1ed40914797899a25240c48a210f2e05941228077021613dc1628123237a20245a08a31047e51541b5932f14652d0646488c528b51e5e26681892dfa289c3cb8a332a2611e40b28a2b0d06091411f80cb04924c0a3cbc4cd129206240b28a21059a13e438096fd0ab6091411f8741066a488c9be9198899b06244a48513079a44e42a284f700ee2d045198a21021647c497a87010f2e5bfc9fb8d291a4a13345154995932a40125a0c5450ad6134c2b6909123d602f4740494d8e8258c24a4c1890e8256bc55a8245241a25242a2894d22ee2d0434e93349683032c5978a2b04664c0a597c0bd04663a324a6c245049225349728a30929b151411a894d165e14042b391eb08f25ba47464b2f944e4ee4599494d8e821c4c1e685ef1fc644dca8b906d232925262a28ab50e82483412295af0cd646444a6894914662cfc8c187c5111e542c19a8b810eda28d611a92de914b01dc2f791dd114a229c84d910f097d253e9948b6e8fcf2e040758b668ee30e647eb418983122dfc3b88b2f146a1f9c122816506a6445cab48b408fcf06245bf87e725ca2e1218ac165064e485a0c4c189062a2d7c1224189862a13cc3b88b2f129e2d040c4886d0ac5253e5c28315048a0cf416984f30466555c1b54315929e2d0418a913d170925461a9871105ba38b43bc494fa30e28d23c3c4f32bf11dc651a810b12a2253c3b88b7f09e6446c5c2923d2c0612d45bc9065287621840968129025603345a08161227a0914162962f280e048c18880f30f0d48f688d8b85146a0d241a18b41227a091288dc77116fe13cc51a83152c0a2d023b8ca3502161f9c5c282cd062a2d049a183490f861dc48de91e69707042c3809263223647c25a9c06f26790f4e2a383d2862b4e6418a8b5317050c569cc8245062a28d45bf88f52a3e2de48328861019a48f48028b2ea7334b9451a4b838a262dc61e6964a96bf1f9c5bf870516e22d7c83284b516f12dc619c9305067a2d025afc86d101e4b74364478780aa1e1a3f3c5030a8e28d408387e7170647d49618b5f08fa13dc03b8b7126524c8416085e925a11f9e51a810722c6091405e834502c21f143d393870ee3041c3b8880510c21f9c82f8b7e8fcf2d7c2898b530fce4b76167814a96a7059412247e786d608fc2a391f5170508a627f90c283131f9c40787c9048a08cc388835527a219ac51a80bd068a08a40b0836b0312040c96e485190a25032289cb550a2645545ae451396aa144c5ad93f116a6156c0758a268a27144c122823f0d06092477e4b558a8e4fba289c513103714048ac4513944e156c8b18b5d01d62d4c2a3856d08ea579c5aa45118a22206c2899398a39713dc8e55329817e0ef4083932923cd058e08380bd2de6058ab80c4f700ee4c82b7fca31146617bc51356fd946249b451356fb8b8224ea12dc4e907320ef412d56f980ee3012b7bc70909c55bd61fb848eade742bc9c356f18a6e4b02b77d3a309924de27d9c0311f652c1e1a995c30cee2c1ab76c01b004a044ca9d56eb86a60af222fc077077a030406f924b08bd38b6382850516ae1cda70bce2d1c2e08746ee49478e0a53544a38778add302f40608a2aadcf03bc50156e5a96a43bc293934c9d7b3af40d98ed29e8706cc7a14f7583163dac7bb82eb1ee95b8e0969414adc30a7ca5a56df809e0ecab6ec4f32db7042caf756d9832652d43879090adaf11ec9b456d586ee0002602c53b18095b4e03a812d111151ee2798075045e030406f87a10f4e4894433947aada346fca0344cd877a1332b67c6270d3a1992551c43d1545513627182a728995b360b6808f00aa1e02b65c8570ce55b2642c85f8a1e700ec87954c980ba01f2884c0e529911a9e3539108ad8f3ce479787171e215b161e6807e8127199c33285530e8a024ab2dc2392cb53c2608384f905a63c22b61c07705a617bc1b5880924de46f425fc4bf23cd4536085914cad8313f404256bf80ca0322a14c32d28515af69d380bd0f421e94066926f097e0582b5dc12d06161f1a8e3c553238d5ae61639134aadf35646ab82911a7555ae6ad87571ac94e062a58499115e1b9c33c8767009e10cc9c054ed8e0a4c12a13c4ff0dde0b7c92153f985a64beca765333a84e4cca973c23901bd045e97380ef0236047438b8116a40b13d436893f897a350443094bcf80ee03825e4c7412c852e863a09198972303fc8614ac7905e4f2a522ca45158d106e318841a948b2e445d08239059e)))) (q (q (ReplayFast.packedGroup 6 0x236c29b8ddb251b471c46452238e765ab26edc8f32bea376c46f4653920e0cf41ed896d0ca639ee1ed8e7b09fa27b448388e3176a246273dc90708960b4c18a802100361c44a9d88e302ce031c19f80bf1cee0a8473d465388960f6c483922312da259416984f907220e5494689fd0aa6194c97a528d8e020e44b5c8809105e560c9e586c7251a27b2911c44b120e004c0128021003613c4911856310c203348b69522a51b13f493a5223a44620348cb93daa4470b1c19d836b2d7208e4aa191c7124125b61c880130726006c280848524451c36037870c92530e441ca896d12ba50c4494444b84b6241c22589f907b6376c4f89065251a2182225c90704b60f6c225926d14020c5441089db11de0cfc09681072745112e483825b07b60c546ed89f1140e14f422588ad251b03348b688ee8897151c503830b0e7e0e441ca875f0c764a3423f844aa5eb238c07589d6897303fc2a583910dea12e28bdc5f512393786169917a90a31cfc2ab840910a113be16291e687b713bc483825b07b6272c4e388d713cb08fc9dc43db89de006c12d83150042031c009801b00fe2bcc4f2807707b5279647788e700ee17bc72244ef920e096c18a8021003613bc4f280c71bc240fe3a991c7099937862ca858511fe1be481f8013003601fc1c892f511de38fc03b8107017e120c6f09320a5eb004c00d807f05a64bd499b88df00ee1b4472452f5a65223ca946c9db140e13144774e3f877a276c16e88ee93cb13bc483825b1396156c46b80eb137a279499b89cc89df241c12d831509de272c4e288d709e254fa277ce3f251a0c54277947710c24b7e91292d781824b2a946c3150042006c946848711b6031c05f8ea0a51b38fc39d831509de510446447ad81fe1eb271fce3f2513275c39d89409c7f096c20e848713f2004c2c585850036185448c80810bea01e471f522380fa0ff2483c90704b626cc18a88d5242f02fc6eec4f905aa5b4a6edc4fd2a11375e36889a491ff13eca84473b8aa20e441ca80af2ce90b7609681072a81096e12d92170e760b744dd8539062a416c436922d120e01d426ac0c128cd0b76171873b24460b743828013003601fc18a80212516032416f858b003606542c8802103b6165401296eb04c603046eb8ddd1baa376c148821728f623fa16ec0130036488c03f87050b16161426a928905ba1cdc309869f1c824a2e03b807512150b7600d802505ba044a911c7050a0a54ec9119289804a006cb248112a4471c14282953b251251aa39dc73b04b60c5491189a8a51314141c8801307261834a648400a4471c14471812d017e041c0ad87c3237a488c335964912ca5bb427295ef1231488e4718107025a02fc0ad87c5111e20fc91182dd2516271428287b70e6e27d448c85e92511488e4718107025a2594b7683492445485e382873b04b60c5458f934f067219ac90b89a9156a259447196ed021604b4911c505079e271290bc25b062a488c90b523daa464e344605223a69e19ac82e8861244a562a90bc315269e19ac3a08705242e59dc46a5217862a1d049a78705156a51acb7684e5211259b446d5089865e58f2789c4e721113c0603b89cc9dc73c4c7718f00a42b12d44f65211825a4a1a8f2d46b269d412e1c88013004a008400d88df0cf2548239dc25b0e76458c46a473b84b60c5482591e522c60e4433c89a50a76041c204812d2136117439d866b269947968b189bb0aae04b420492d70e7e0e44a95927b1349426e083959ca097096c18a80130042006c05f80c72136458c410807f2095426e8b1899ea097266c721c0771bcd333e84d961693d712149e349e7896a27ba4afc503239d0f4e9f68f2e84b70f4caa9870507a6257c18a89e311c6140c38284b505b6237c0bf87370a7a1b1c2f495cf1172203caf188e722ca473c46b825b11b5278e27989e1a8be268e436880f130b0cf4185915692bf004c01280210036044c92b895f2a464dcc471495f86160cfc096921523620b144b248dd825a50ea1e9c86911e60cfc25a89f3176a248218ac3d312be279c28187051c86261492b8103062a268c1c888dd2dda454c43487c113d61d8493d82db13c2490c36395ce939f1d342a381330e3d26fe384925687a70f4c4f3895f862a268c97288dc87a7278c825898507a6237482589850e9a1c1418a89a309e614e4a2f886110c6033441581330e3e15342a889e1139e48344af96ed058a333c9f585050a2e26fc84483990eae1092825d22311b9390e90696ec93cb120c9ee490fa7961b4444f87612b9d0f4ea7a89ea862b0c541e987ab13d50f4e91e89e7062a390c16091e513c20f4c077921127e50f4e72182c123ca243c91e89e713c21b443a985950b0a1be41e989e3242e0c5418c81330b22162c0a781530aa2273cad689e50cc2184431f904aa3cb0f4c4f1923d13ce485c278831528c603bc94688dc9c870f4c4f1923d13ce485c18a83192b550f4e18a832982ca0f4a18ac8dd062a0ca44f5895f130a0d240968e432362278a721c32913d648f44f3839124f6278436885950b0a1be42a381650026162c00d93ef137e243c30a80830bea01ec7214329a47a279c18a895f130a0ca44f18545059a042c00088dd067253140b287c327de46f48f389be86530ca418a895f130a00043a088dd06724794096943b13c10c5618a89e3130a) (q (ReplayFast.packedGroup 6 0x20e0418533071a06640678315131625d4075897d05a6208499489788a67033c0cc88f50fed0e360cc80cf01060e34299896d0332020c18a80210036031c4bc80bf0026006c03f8e42871b0e344c545338a66020c067898b03320e361c687f783320c54010801b0fed14ce041898f019e1c4c8ac81650a0225e4579942487e753a413e942086ab1c04085884e84b7241c4e041998332033c04188d111c653d4479853909e24a04432882f00260094010801b0266096c46f90fb259a548a12dc133072a126c2a692f28333020c4e788d0819f033c04188d106aa096c0cc89eb11ae257c46d83910026006c03f80771c7a0e6441b88de819f0d544e780cf04b60d54041916312e9033e1aa825b01060c5406789bf02060fcc299898f13d625e448183bd09ee030c167807b262914ce38480bf047e1b6c3d080df00ea240a1f9d20d019f0d5404180cf139e25520ccc25b0b22162c382868124ed033e00d858b03320084067834306b2020c18a80c307e60d5c743818b12050fce4e7835587e6096c0418315131614cc1aa88e312ca0434061874d0e0a0f6c4eb870d88124c02299c3f30106262ca76825a87e71c3412d8083062a0fcc06085330cd6374428488d09ba319ac18a8705260a0ce494988db11e650b49a395628a6714cc4cb88d08a6714cc4cbc70524ed14ce38286db10c214ca1f9c99700360084063855b01060c541c883931c76121c282860d080201bc06083f31ba138fe436922d01b10fce1c8867929ea261c832886110da230c916866b01be08ac1f9892c9c770e4433c93c71ba202fc74d94f512fa261c1cc89789ba353d44684997a3ca156c245801b0042031c18a80830b22161433089970e0a1d340608e9f1ba2239c4ec85372cf137466e885150a120ce475c4dd191b618fc47949978b0a1644330897d132e23444c780bf0c7e3a7a4f2c505080125ae119890b86824522386c3db01060c54386898f11a219c4284470d81061cec49645338722558c83289970cf2261a1edc74d072a126c099939684b7096c04189cf13250dc603a92e684b723bc18a8083132627e4099874d0e3e14cc82d88611186494caee834d12d5020e12d808311de096c04183db14020c542c880210b16006c340837087b7020c12d83db12162794197870d13f258f44a189da93cb020c12d88ee9217020c12d88ef0106096c48589f92752281a485c3db02ca020c12d83150026008400d870d12162d0c4e588ef00fe031c03b80bf1ba1242e12d808307b623fc4f881650a8e281c2c8858513b61984500863f07224fbc9bf89ca8e1b0f6c0b285470106096c18a91f527e238fc4e5444b8da227b21b8c0cf1d4d020e1ed825b062a112c041870d13ca151c0b2856b09a615b49f88013004238ec48582410d460dc405887770a5e0552485c01b0b1605941718e3b06a60664012859504c6161447f86f912da13e49f88327070e185473d8279029e028c90b890a9223041c838490b921624444869205124139ee009801b00fe0a2c18780ef2656242a71dc54702ca15ac269856d0efa1a8cb5949e59cf6112c04180eb25111c3673d808308960f6c075870d2112275a386c013003625b40b293f100fe47b44de43f38caa1aba041c08308960f6c18a870d08960c54010801b07e623d43fbc0c7017e3a021f9c08313ca112c12d89fd062a1654010858b0b0a006c06380bf1d463a8430783f32a121be43fb89ec93cb020c225831513ca38ec2f889191cf70c5422593db10c203349084e3b825a27d450291b10a720d2482d8a4510c21c4436d49e58106112c1ed83150e1b1c3490887c327a62ad441786c71c3a2592386c12d27b6218406692a50001194e32985ef22f5194e4e385f11215020e1ed825b11fe16542c2870d0df2020c329492993de1b44502408391fe05942a383910026006c79193ef15e63cbc0418e011e4a0f54483c6d113991c361ed81650b22162c89484d32505194e79983da8897112c1ed825b0ca64a3447946539192004c01280210036090439d832b11b614fc32988e32b2648f2329c7530722004c2ca8585003625b447f88d700fe237c37c839900ee1b4471d444b91ce096c1ed844b02ca151c18a80130042006c9f788d715e617bc063807f00ee03046f1444b87b6238c47388c127b60b542f884f100260094010801b10ca20bc93287212a46132c55a88f30a7253e21edd2230ca6112c1ed8907062a1c34494833f1cf602fc0af87c9025a0cfc2ab8391072614044f2871109f2541408395c900de03bc1fe94e908fe27bc4ec84930a761024985851a92530f6c494870d0ca6112c12d87110b22162c410925b25071a04848525b91b6239c2c885950b0a23fc47986f90cc253f446f4929a446238a386d2230ca6112c1ed8907062a1c341c88393017e057c3e180cd105e20144948a4513ea1c0416396b90a0228143a084f92a0a466403786c724b61002494c0bf02be0334402812d067e5444075823f06164a0ca2180a312511c3600980250042006ca91865311ce241c1ed844b24460cec1638aad101220bc8de83910726238c28092630e1a47c2990c23f26070b1c1b55223889613c4483856310c20334169916d0ca6239c22584f1120e47be2b1886d101e0cf45564ddb867a47ba329c9070896194cafe8653120e112c12d83db09e2158c43187612446) (ReplayFast.packedGroup 6 0x9ec66181bb1af517de3ab8dbc8b5f149424c851d110a1ec41f584508af305d424e849b0c5a16fc2cd4573814614a428e85db0ae606ec0df93971b0515ce2ed80a30a5214742b98cc7037a19142b845738afe05446aa80a30a52147402190cb03c6055a261c2f702a235540ba849b093e344426185790bb634340df8cb70086017c01380990ae515e617b8d11295a32dc0df8d0d107215ce1088ce88987340c0d98d0d10724f321b9c62d24750bde0a88d550146147417b918929110dbe0cd857285ef034c6804191893a126c8bc415182a24e6410182051b4e06446a942b9a1ca06042d78dbc82a305446bc4191893a127c17b84c282f7028c294851d0c89054605185290a3a191468a820902a206440bd82b905e20b8c12784d909b60dbc6bd8d7d1a360aec2bc436f86e6367c13b836f040635421b7d4610f961fa40728255051e369c1b7835686e7039401a819b1a82350c6a282771aa216bc0c087cb0fd20954147861a857305440728191006a05ec17882b91afa363c13b8da50b5e06043e587e904aa0a3c0698cea857305440bd82b92dc235ec1b98d1a85730b8c6c48d99053e1f820f9c0d319f905460bd82e305e206440bc824f05820a140f9820909b2136c1038151057233aa0a8c0a30a5214742fb81508f13127424d93ce8bef06440bc824f05820a141b9c37306625a920f9c2c1049e136426d82bb04061e220c8cd39032208243c5817b05e20b8c1038cc1273207cc67e85e119d252b408c8cb483e70a0412784d909b60b0415c828f290634446e380e504aa1fc442c8d2306e65a940f98b4d1b82171c2ed85a71b7606f438b868b0bed33066758cc11b3252046794ceb99ea52046d14cc19a0252043f0c5791a451e2e0c882c102f60bc4171824f09b2136c15d82031a861e266a2861b9a2e15e61b98356832315e469c820902f60bc40c882731b1e5b846cc41919b12520c0c8457b81a633aa2b9c1a71a6106460698cf082f705ec0c885730af315e42bd82031a8115ee13982031a8515e61018d2a8ae705ec0468179006a15cc07285791a1106460bd808d032215ec6848d2d006603942b9457b832202342bc803301ca15cc1038ceb2906082469a4573a65a15cc0e64579811a342c6818277006a344c2d781810f964f1c1048d10832305ec0c88d0904e6342a0c8c17b011a05b401980e50af61fbc3c487e1039a15e4102878b00a6064430d8273053e363a30dc2091e9236222bdc0e5006602340b682570fda15ec2bb81cd0fbe1e0c1478053032115c66608273198505ee046816d0ae24f1c3e5817b0c3600cc0728f492212095c3f6857b0aee0a3c14881cd0fbe1e0c02991a927593d260b687ef0f121f840e6857904061e2c029818f1aa5186e0468571278e1f2c0bd849d0936342c681817105023d243c487e12d220734687861b040616fc68285e10b353d2668986bb1e92094c682828f29024f360698ce8a78f1f743f481cd040e15dc101825304ae0a3c0728ce9290234122b8c209011a34446cc80e50ae234d40bd87cb0fba1fa40e6857704ad15c6046849d093605c41408dc722121fc43c488590fc25a440e68d231b82186c2b88575040608142df81f30b36353c6d185db06e636ec12281bd0e2e08d42fb417b806a06bc0bd53ad9a8635441408d2a997b32f46ac4b63814614741cb852508a612642528b630232108c6c3532f814614741cb852508a61264664932f196d4e963ab8cc29aeb08246c44879841235d22b7c7d5110621e42b785f89f731a0c7dc53a183460a4455d5151aa5645429ccc0a326294e5e1398156a6ff0114b1d45cf8b4a06842e785f8a6fb0fdc042535d879a02129a3c69f285d4bce2ea92f2a66b16dc1fe532f894a108c5b1532b853e52aa98ac5290a3a055a985c33503114bce24e849b0b664f32973c03f00be52fa954c6270d014a96341824aa5271a84125528d89b2149c3bc5289807e126c24f80912c114a0e6858119198532f66838119197949e62678530a4b7108c6d4525189324eb291ec01b00420312905c4e9241547e68fc9562a4470a84151919ea42f15449ab51e5905e46f492851b3819646cc7f991e4a40b56bc1ab51e586f2059a8e0c017003a03128d9c3790495015e2e98056a2f746cc84793a485fb150c2a28fb085f70bf417d516187624ddcb5a5149a7064d3a89fc0210036031433d8470a1f7020c23e846ca1eb1b44a7250a7846608dc4d7508981221194b5f50718d4650ba799c4e12d1d3c9627b90f4956308dc55844eb8a7a13aa299c03d0a653c8e27c95969e2702641814eb982ca2dfa753c4f726553a8629b938c9d3f4b64aaf4e9b8a6e3c4a4a5c02112953a1e382916095e70e54579400383ea000a04fc09f227d39ee93c8082969f2d342c38b4e881714eca2e438f871e102a721c10b2acd38ee31993a09c0b13cc8e04ab181825532275c4eb15613746279962a8e4703043914c7b826e55ea4a5c01f129521f6310887c95e756c404149eb81fe31ea4dfc4f3247125d62a090a692db03fcae349558d2a38348324907825a14e4185962c8fef15442a690d88a6716c4a1c81688897381422586870d123ca2225cef70d0a3bd21edca8f15361b4454c438d94d6298c3688a688333160c95440cf889627f2041c53301060664067838d01d60f6c4eb438d939e020a18ac4d32121))) (q (ReplayFast.packedGroup 6 0x1b9463f8345046a241c5fa8b5f2c351ad69a793bb0cd631d406186b48dcb0f3c63e84f317920334430945f0dca320a5e4d2e51902041c8b68bf5132e19eca438c748dcb0f3c63e92e51902041c9a793bb0cd631d406186b5290d0f3e4e989d1079e31fc9728c810a061c1423684490dca2f221e7cb5f176248345fa833f079e320c083920d17ea08fcb5d4bc99fe631d49948c53090a11b21e7c107241e1d0490683392b5e2fd4335812d179231fc7f9926d18ea0f3c6294bc9846a4ee48c88c80968f15142b64b0f813e0bea4cac5432431245e0b293f0922738cc7ae81b920411f8e29183068eb30e4c1ca846901051b0612f90e28d7f4ff486546b98a76482a347c1070f79163e2dc85bf28d91626b1b8efc85e704b417993428a3708ac06a8e4c881f07241bf431586a23c82131c1330609087e38296b683970c5489441c98482087c19287e307060d445878d251e223c7469483530456265448a8ac51226245c48c8a1915ae401405e812d0f8a1f24740888f019652cc8e084571db20a440c68f0504c6160c2c4858f0d721d2436086bf29ba2d8c3bb8f391dce2c5433587550eae1d640e481cb25661a3c28d840f0b421e124cad1630a8e348c4ca4b0f96222d5468b47e3864a087c1c1835106a60ce4120855b0fc6291450d8ad9025a50ec5858bc922422d1c58b47e3843e0c942ad838306a20d4c19c8d11161e0334430956327b634bc3f14b0fa306316a3f1cacb15ba57ec086812d16361f8c8908b0e9a23090410f83251e223c741c18351045628346888a1f2ac61cfc433888f1a621b1c3ab86970bd21c5c3988a1c9a63287cab188630ec214e43ad95032be203bc07f8873142d344610f83251fde0e0c1a8835327a634442a9927d0d8e3ff450b887303de03bc00b4d2f90d2344493e85731592287457cd6f1160526569f79097143a2be44ca8ac8992301dc50849239246417a5a3cb1116322b6450d8c9123050ad615a85e1168d34b63358e0a9a57259c5804d2396aa021430b95ab2b2a5b1c3638e0100ee2af4508900f159d345eb258af6802f0a14a928153002e4042688d5bd0a5e148ca194d0d82661d1ca7f81df060934262a78e8e968f064c0ca8711168d130e7718ee109860b9c76e457184d2053a10fc3751e42090416c8d0905be087c50580bd06963a0455c80cb291a1194793421f868e0d3445f8a1d11822834a2a948d22762844a5a84d309ba1c3c76c8213043e3b9c74086330132424c8f591ff060615c48a54d09948a3c841a68a1a9a071c0480a4cfd8a561dcc23846c584c21b1267ac53926c62632678ce3f20c933ae82e81072579331e11982f5868254f20ebd1bd1c8607560778f22826f075c17a81d5026e14c2660d6a119820d1c1a68a4a99834dbc51c4cb9859e204265ac2d3058a2cb25b1d37b24e646625a7d5df02450f6627b926f237a4c4c1ec481780b6119440b48558d0a52c2411c5a9006e0e7a40bc099019120464088abb059a2baa408c2c505a62b223f0c5a5037241623e6c79b217243923c5c54f08a1191627f83b68c3705d48b894d68c23152490c457b8542138a031c063018915e62dc86108ae713b49e14571a66a185a261cee11dfd0dce80b83731fe105663a4874b22ea05621d1c0bd1bb90dce1788faa86df0e4c89f808285ef04b4b0742b9a10e1d6a140d4811f1d09ce1a2833d14b5099631f90071319095611f8a3083e7496c6d941e98b6e5a4a0f1c527104507661f692c882a305449cc8331029505be0b78db882f7343c6e184a51b5905be6e187171b0d05460a88d55014614a428e816f034606940bd81e303ce19140ec41e382de066c69c417b82de06940cd81a305ee028c29484990a3a078c681836f1a5a34d465c8d331f4e34bc2d4842302f621fc40a844503e634da0f1c0a30a521474322816f034e06940d1816b05ee05446aa80a30ae2078c6858d7b1b2e36646ca826704f618742e985af1ad6366c6c886bb0b4e12941c588550faa0e8a0f1c1e304e6530c6c141d98f9a15c20b7c1e902de028c29284990a3a076412a88850f6216bc2288d4b07da06fc65d425582de07646a681e902f2341417b8d4f014614a428e8d470b52108c0bd887f102a111432293ac83b307a40a88d550146147431681e70b7e432c006918903b107a60b78d0500660bdc6a781511aaa149c24c851d1a5606bc0d981b11a82352c65d8fa71a8e16c40c087d30f2205ec6a6862d0b66095420e8d490d4a205cb5786650e5207a43b542559a56341401985b103021f443ea80a30a5214742228d5103e709dc0ab417b8d0e1874211864282df0bdc0a88d550932130c019816f273205ec41c85db04aa0a040d781b1057252ec7d3828f04ca0dcc0f942659b0e36b413282770b6235cc88e8dc286e712647d385ab10221a1c30e87d30f22190c211937d1b510ae60698cb4850320e42bd425582ea127424d837282f705bc9cc84c302a23554198817b169e15ea0bdc033035e06cc6c1826504ee35c415c8dbd01ca1f2c3f4825501a60a3ca598cf882df15cca56817b02a235542b98579050205bc6618ccb03c642f49978cc482df05ec14081511aaa15cc2bc84c3037606fc0b781e304e642f46c58b631afd05be01980a31b2e366c6bd8d9504ce20e42d78d6b19e636440b780e5011601541c584a50f02204c1d142818502) (q (ReplayFast.packedGroup 6 0x27ec63a920f2b5e3eac3359115153a08cc1698fcb1ff646cc14f914b9d2a44ae10a8f8ea22b0ce42a287410eda28d6af5880b111e28d24a6c5450e821db431d8a6714be253498e872314c125365338a69129a524452e50e397ee03ac6084fa7a9463e3a4ead11d13a90a06101820704120a0263ac62d0a1e027604e81da93ab108463a886927a61b1c0008339156a27545fb8c87201e2eca4eac0eb13f227545be4c75a7a6154c7fe85bb0d8e2ad43a080011b3e238c4708a43145e181c71d8fab18ea21a454c4c7582160ce41668e1d0e023fec44e83750fe64d4c7e549fb99823e9a4eac7410aa61db432485bb01d632a460889f7179604b4303810d2746325c33f937a915b08ac456442188423c72456c6970be20722210c8ad0842059454d8a55152e29f488a90e3116a408c44782371f962f24959834f04363eaa456c4211e3a059445689fb13fa32240758cad203e123cab08951179a2c54b72927e915b22b4607834b20b22f22456c8ad17ee03ac31f8c1118ea408a456c9d5281a55fc4564c758e0a53ac7c39561203d27564db89d5190e31d4428c851176531d61a9834b202d27564eb89d512a22ecc57f8349047a2f224dbc48f203d21461a482cd2055200e36895548ebb26349e0916c88433c74210823304963f2a2b2c12d2255117605e8e94884342d42a38d9d1b421174533912314be29ac52590230a7e1cfca06901f115a15943ae8127027621444018e6514c2108423c901b14ba16f41da8077008a38ca3aeca672246408c6cf845521a6368cb5785bb204e3a1c1c6445da16a452c075845d17be313c6268107025a1cfc29f846d0a06426c61c8479184613dc03b91830f821f0c3b091bd0eba048c36382c12485117622e9611067218fc81189b706962f824dbc5030e0a3e1ca0c445d8a8e11744db8c2717c604b40b149b78c7e408c8ba8be10e0a140c63a445da02e140498e808322f226dc6288be3187a1c14083812d081202fc980845d1d2a2d5c8d990210d123f2a8bcc63f204645d463e8be0a2eb56fca06514b97ae0d2c0968c2f216a151c8a581631835452e98e9667185144fe06b8e32a24b5a9c570512394be18fc535511d82ca3c7288aca9b281a29f2872c12d2b69437628790dca1c72a5c31f8a7ca16b059c78e500780ee13dc93791bd200d421e5ed8be10da22f8a834c1a51e8d416611b822f162140ae7fd93e1202d405603b807515bd404645284cb2b11401e97191ca850340941408e94841f18ec10742c7858e2aba7d3c357202d3d261a08f3f8e020b1c84e42d184760b42554c5b120b10b461688aa925e13a3e74787c4920f0cfc4834f33a9ea516a782c3312c2521562cf885499730d6465c482389b63cca3f0c02f0fc11d3e21188228d8b1d3c3624eff80ca476a771c5a52765252e00a894a9547012c5514ee18cee19d433d80830b352e0e27c8b82822f13d408b4093814e024a76ec3cd2c8d0d5627c83549c9708fcb614bb5867e2ed26e6ce4b2d4603546e64e8f907e4b2a740c0d31bcd390e05e80c1151509d613a82770de138fe639944b191d27461c9839513a11f1e19f87c687c70f8c0404bd185422f4217ec7050a063e1c17e4e0780ea37ca6e3c0851c6536f603a82cf024536ee1198db3867a55226d4c6a3203d369e33d934c9b4b1c2416d87349b4712648cd90d29b1f472489144b788d6020a1d5c3ab096d35f63258f3e88b713a422d4d238a86348a142c285050d0af66a582bc9af318342828e069ad7352c15d4285a4660a126a7c47523c1352e27191192d2d351695886968fe31de419c87f086670ccca1a4d378cd6519269ac65d291d34ce1a0965a9a63150c23a89308c0f424432491fe8c033b2c77a81ad1bdd0dbe1ca836e84bb0b6c39886010c0e44cc8b3825c9a5f459c9a64d29a706032a692d1370a4e5042663c0c120551fc606196ee8ecf15149a787410dd23a1c8748766853308cc27c82d30682042c38087bb06d6331c84e880510121fcc41791bd05324054a0396db031a16843f891089a47120c9a24995899e26523f8d6c90fe1345e16392fc9a2317c48a084cb2029320e263931e990308c47f14c7fa016285a2c9c58d0b261a0263ec70518eb3e1ca754c5baa023022112d1bd2db5083e10782250d2530ae05f83bd26f12fd62ea87368e1746f4ad0415982b21c2a5e4cfcb06f2405a5d8c0b507052abe2788aae95fb2f2482d432584820c922a7c54f065a197c7fe4a7ba16a4012192c3250701274e8929582901b0d040c582c32cb6201440687f3232e448c94049d188e2020a3bfc0851c5d1b968a084cb0d9d1ad6382877e879f10f410042cb879e31f453d86e518560b2c5fa913d190223d453d86e518560b2c5fa831514f60b2c5fa920d069a2ec2165ca7b079e31f416593a919050b2e53d812d0dca30ac55a8bb100020ce483487c30fea1ad41658c808d6b0f3c63e84f314f604b43728c2b156a2ec4000833920d204344e989d10d6a4d3c63f911518ea19fc33e912d27a50b2e1658afc98a713c48f74aaf8ac645a455643cf94f62bf45578c7f079e30ac8b18c8102ca01d42f891591c025a047974aaf955e3fcc63a4aaf879e30ac557881b18a52abe05f81070ab213dc03b83bd25da316c6408aaf0a21316e1e7916318552f2611f95ec8dcb1b9464192e510d23202372c3cf18fa) (ReplayFast.packedGroup 6 0x1e7c3e587d31546012c42b8859204257347d58457079a0f8440990250d4641c42458e9508c2086480b8f1d029204ec67e853088af188480f855b091e121c34186a308ae40942e48672869f3d747198d9f1226067c0da86ab1f1e3fec245848f0bb659fc41183c1069e138a3cfc79f015a052a409c68529391e7e80d901f0ab638cc2d581690fa621643cf848f079a3e543e5838b005e57347d5906510da48b411580a301ba5b3407891148f3f1a0c35586a3204240941ea949c869f0a9c877430190260d3c80d879f1cca38cc1808ff71cca4604719517981a23a52180c34f2036204c180879f87da407a210c1a10b9e50fcb4c4301a04639947198ff7069e406c73288130f3e171402887f7110a05c471983910176156c6cf901f08423a54838902506023eac10b8f8f00ca03fc863430183ba0264180479f9c663fdc7ae8e33079a02ec2ad901f07d6408448980d11d2a41c4812868524d10d3e409879f069e45e47328fcb1b8e408c80f80bb0ab646447d580d31d2a44648cbc209204946462df8043216b079c8654dc7879a371c2d4874f0faa0e7c0698883203e023474a90b51f5545e61a7879f22f2408c2df81ef298145e63cf8813079a39946e3901f07ee40843a787d5110616a405d855b073e2154045902520e23a521a7c79f1cca204c1e680bb0ab63d742d8917920460d3c7e5901f07ee408477181b30fa6216406994a11d2a409488cc69b285d0d3e73288130f3e45e481180bb0ab6367c80f86a907ea0d3c7d58c69204a46446cf82171f1e086c5a694b3202e0ac488c5191a04a452e10e8e9498d341c4a51914a869f0784634834e873f00dc1cf51799eba16c401b83cd27161d3a85ac3f7102e408442a90248f3f3994719879f1fef035c7e54819969a3a523cfce331b3e45e43cf81ef0b7e407c3548ff70cca42d42a9862908aa1dac09c827b1d6e04647fd479fa2f238cc732803710260f3481184230e9e20643cf80bb0ab603440528e95011a407c78e8fab20e246cc0c39025202e08847c751799c66399440983cd22f2408c8c0d181203d31a6634885ea30302ec2ad80d11d2a41c49b28f1d204a3eac8d9821b202d45e67ae8e33084614cc489819f1ef33e3c06889b790723a52409ce6510263f2c7bc89b720360114069911da6123a524dbc9b7223a39947bc88131f96407c34d902501a63a54104913f9e263eaa0c0cf5d0b6200dc0c0511d9cca3de4409911d1f96445c0219308a23b26dc732881301763d7481184231f961a0c80f855b090e034c74a8465204a187411792b8a1c717549424f7990263f2c89f8e64873f3de41cf4813810a39944db90e30d0602ec2ad901f0d561a8c812881308ae121a409c61d204217247198813203643247ae89132c6a5b2c3e548138c3a17248eb96cb102542d60a78ff70506154c8e294fe936f02ec2ad89b69b8f108c80f883787da406a23ece331eba244c0cf85b323aa3e3a140c1a12041090e81288171d2902ee14085470176371c8fa80851c6611f41218fcb106e052a121d11d048520de6cf81b1034a06ec0df8f5d1f1e3fec81094cb0bb616e415282a70c2a140c6a5447d81760a046e388371f96151c8fa80851c66407c23e80cb10fb035474a4837a16a151c8fa80850d060b8c811883722f23eac43e8e331eba244c0cf81b51f1e3feca6594c7230145e60ee9179122520de811854723ea0214719868305c620dc7d5919110fb07b48648e6510fa406a8c8d0231f56151c8fa80851c660b8c7ae81ff2c6a029c3e587dd2d22023c74a919127ee032a8c8d1b32bae405c1098f8e906f408c2a391f5026607740ef8f5d1cca055cb1a87d10faa45e481091d7203620dcb6f51798d56407a88aceb702823c726e3cdc7048e3f2c88e96a49b8f44547e582331b8e02147199179037e06940dd90211f1e3fec30b82db299545e61198f1d046e05945744dc78a8e206c98e8dc6a2eb035c73251158a8e092c8b1881b02ca0724042861728a607b448950e3a04642d6354901ea05708dc5334dc78196275474a4c91973e062c573494d879a121a210c0d11cc90a0605d90b5241a0a0421083511922405a210cfcb045e2862140c94d1e3a0a048d9920d1d2a02f42104bc98cf6265a4a6c22b1e3a2f24906894d19230d3489e845c96cf46cc78e44219432367c521818b1f1e52d487784d324ed0a0680b8421068a53b4140442194ca0d049068a4285e701d417940bb884202ec85a89fb8a8e47d47f980cb1d2a02f44fd4a3580ea32424fdc0cb1d2a030453680771b8d275605e80c114c10d9e08582c516ce0d9a428d629162511765d980eb17950a0661680eb189102ee140916308420a0478e80bb08ba121c80f445d8cf6535419c8bc92056021471981bb05e701dc57a4281a23a108414082f3238e2df40758b6485e7471c517428188422754871845d1e3a21446568bcb0e7e0d24179828117911176b24867b01961172428c0eb10a127564a696490cf62a1c06589d4929b286403a8e331432290ca55927e88431084434894c93ab030474a47c7825a1f1a4a6c42113aa42d44a691151e3a27ec51a8565182928d6ae296b117f127ee2a287410eda27ec90795af067219ac51a51158842275485a894d1e3a45d44fd9115241d45d6b548c2ea22b02f411b8fcb23663a524a6c94d1e3a15143a0876d1b3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2247d580811f1e06840498e6503ca505c91b4081a04a06040a581b71ff6087474a821b010252ca044cf5d0062060404b8f5d2042002420e93f5024a399404480350f9a02920c3d0b92bc1060604b9025005e002420e81f103c2195c7328fab03ca1e6c85c821d2c4a086c74a9017107240842d29237036e43dc7fd40a98aa2486204bd025204600bc004841d0152408442a887f102a060404b8e33030e3e3cb12913903ba170c2e2814b204e406c0d584451ff609e475b41878086061c7d5821d1ed23a5204bc181204a002420e885511061e7443f8815005e367c7d9901b03a63e3c111901f2c4a088474a842f0872077404b901683a700bc004841d030e42f47d581ed1cca023401580a483034094004841d10aa220c3ce887f21723d743f08e3303023eac10e8e9503ca074c73241e5806a42fa0e9c05b288a5934a9941818012107442a887f21723d743f08e3310ee1a140c08f8f0342173c1118169079a3a5480d805b261d06067ae87e11c6600bc889816b21ce39920b5c1df1d2d02a68119025005e00c42dc80a91c6644e47d594a92c3d02a601790250012107405485b90c3a061c0ee8f8f2196052c85e816b0ba601340d4901b1d6e3fec1c585a904f6099c8138ff1088a1aec94a4031806238cc9be901e80633d7481280311cca3de4017822304423a545b390168063409401880a99f56589441c914a806300bc0ef80311f1e067c0a54031812a00bc0ef80090296074ca6581b51ff60a7c14e80a8805f407c0188181005e010c00484431cca10ec80d8fcb083a079481280472042168c1218fab011a0e7c1e694a31f1e082c88e4243805e079481280310012110c73283011f95079601881810b7e00bc0218fcb041242d47d54181806200242218e650876406c01b802f1f9610740c087d10f3a034c0528e95011a44fa018d01f1f9600c401781e51cca090c81294a31f1e080c7d58301902e445a121d023005e00c40f28e6506023f2c12180432ab90c060178fcb1b8e20da0f2c3011f96528c7c782031f5607945a543019f96409405d8243841a3e3a05dc043296d011e1fb80468063407c8118fcb1eba002420e80311cca080401a80bb1f1e090c810868b03663b8c95c87d10c3a18843ce90251f56029404490b2817700d47e585ab005e002420e819b2c661f4c3c882030175090ea54802e8177034cb4482431f5500c68118fcb1eba16ac0178009083a00fc21e901b007a02ec810868b036658cc29987d3079a1e4442a8643204a18847d588171d2a082c01840bb9eba00f48118fcb0b564b9c7c7819b2c661f4c3c89689204a02ec0fc814a8177205c1058e94805f00bc7198fcb0176407a08ad0830d0102ee004844322e900be7198fcb005e45d204bc2fb2a2900be80f9023005e38cc7e58009083a10f480d85a9012e408434581bf2b3e15bc7d940979f96408c04b902502e216e42ea8431087a11046cf80d51e3a3a542328083118e459c2984097887a406c2d4841d2d1221fc40a820d1f663e3c81085db299e07947d58207103100be7198fcb001200bc8ba80938886407a017ce331f9645d480f8009083a3f2c8118f5d0b5638cc01781b12c661f4c3c89689204a024c04b8e95040e2d2c7d540979f964bbc8448fab04063e3a049c0af001101561f590c8808f1a7c871400981760c04004901f00aa07c4023803f0162024474a80972b9a3eac2ad86a9091655f4a51912a80ab011c80f8fcb007e01548e980b11f56024408a40558ab607ac7d58209204a1a6ca178114808f367c02a8047009216fc80f81f10d52024c0584047a03e3d7402a81f10ab61aa41a7848b2b72154c02396cf0b7643fa0d7ce0d28ed011e71995b90aa60f9481081f1035e16ec32c90270ed6406c295957d012202c40238eb72cf64e2487941afab72154c0f88d9f035e19921f2c1f11b3e1a9c0d7c45502763c7202ac055203d020614f901680ab38cc7e5855b01aa3a5488c902504124fd47d54009860202ec004803f00aa02040f6968b016102067ae80810ab63d7480f81af204206847448f8e854f0a9c2714081a046156c80f803f2b9a3eac2d581af204202041e683ed203631a40b490250fa621644094081807e57347d5953301023a5402f912a835f1aacb7a4055860200240d780548433532404083e507ea51320d7d01f1f9600fca008fab08ae04561038e9480ab3f2c00483011b3e3d7402a81af0366066c7fd90211f1e017ca5d9687054a0fe4a984055a0463f2c7ae80090176021480f83cd0b5636746d083ed07ee406c81081691f2a1a2c3e984e720ca1e4442c886110ca17e42fe882f0aea172c2e68641109e48ac08a93ca806355747c74009860238cc10c80490ce607b448490210f3e06b40e08f67217a432c7c78ffb204e406c2bf818704ce09e41c58031169a3eac7f88eb71d2a05b404780e521e60154004479f83da052a339c3010432407c7e58e3310fa115e7e58049012202c40f28fab04063e3c8449196843338cc811830101763d742d582191f9606c4b1a87d310b219cc1e680d51d2a115c810868b2942173c8128f8f2112407a22bd01f01aa3a542ad934708ad19ce71980bb060208642ad901f0ce63f2c247848728da21f2339c0bb1f96407c2ad848f0d3e115e812820d1f1e03544db4219a0463d742d58e330ab6367c80f834f2c6a) (q (ReplayFast.packedGroup 6 0x28b213ac54723ea0c7419883270aae051c13a8277109e11b434f94d506ae211c12242759fe60c7419883270ab622c413a824501d6200c59f42758286151c8fa8331064e155c51388c709f609d49578a33048a0b4c8f148c7864e0cc418e854723ea22c45138a33144628b4446824491630cc498546db873214ec36d48ab856a5922106c0c1059a47c43d987b90fe648943d38791285a083406f488d80ee1f4243fc3270aae21fc1848331063a0914aa18415166921fe2ab8331145121f69bb90770e6121de522870905b61cdc39985e90d8e301242fce811b9d215eaa18bc30295211e281870905b6458439b95430bd21aaca9c8e5d0e2b108c7eb46eb8342384a36dc3bd0dd51afe27b80772545184ea1086f1072e03bc38a96168aaf0c9c2ab93e6856f1b4429e93cb056e511a2abc6bf0aae184c382846d08ea08fc1848847082a1b6c198831d166d211e23684750662211c51542778e0a140c74382770e6d184e2ab823f10420c24309841506620c7459946bf8d7e155c1848837047e0cc418e872c906f01dc27b82d3106d1afe4108309066a0cc418e885f0c270cc44108a268aaf208430986bf1846299c2ab8c39265214448c382c1189a17a428192d090ab4254aa392168d7f184c35f846d08ea2084382830906620c745ad8a310466105436d8c008d7f184c1848331063a1afa309d1cf09a6120c4af882106120cd4198831d048a3fcc42b885f046601dc20a861318061b6e05f86db10a9217e42f8b5d266e2cca42fcc732b8a2fc242bca2700ee021472048558f423d42427c2752241211e11b867108bd1c56917811a8aaf524c268909508ea22842a1856d08222084aa3814726ad14461de855709f2041c05f9329230e4bb438a8510906f449c45285ef19062022030c061212918be29e862e904b4844857912e904754dca4c812490334444090481788fe57423f3d27b0fce4c3a401c4c516dd1f9e02e806121311f4627c82d32bee243c45b84cb23a11f365cc82c915c11f2e29f812d21351f1e1668a448f7f0b541648ba28f3f0c9c9f3479b900618523cccdef1dea06e475f47938bde01dc3c991dc8f231c0494f475d859e381a3a1ca330eba2da2396cb3f082a28ca393ca2325ca2cfa35fca311702571459e46a18d42449a353cbef2896302a350d495100d15ee3f38a3085470a8c2bd469d911a1a5a339ca9f01d6323232cc2d30bde01dc25f4415820e1f1a055c4150156348a317c53f0595185629e936c8c2713e41698107169d181e1a290728bfb378c6ea81a11ba5179e1e686148ba7079c85e45cd8a6e2cc2153c1e722bd03b6053908b028203b2152c2a5054d172e3b981868b6f407471883d5203116ae2a89348896f0e4c1ca84b68b47154ca05457582ce053a2b7c65b0c0d11f603b8df4807b00f477644578e8250d2222c3cd091d110602e88aa87cf1c9c39694c907ce021221fc37d04950fe629090da87cb148c9ad434f8bc252d41a78194876b1414042434f802a48345a24301a50635ea121c07715dd088616d873084371c24293807d010a141445842198e864e443174213827642340b4420b88460e7a04ec09f161e02720f2c22f04662ba20e9c94b0642076a0c3c2fb1c75060625a888482d30524aec802a807b00f473c4137828225d2092c82d0575045605794ce812f134426985e70f7d018e04c8062812722141f588a08113118c17d94dc8103206c04240479b3636442528d0a807b03546fa403580be00fc10c4031879a1222017c3cd076900ae0a4813b0a6100260178031005600240f78046801300c4017802b00123d7401a803d1c66528c7c781a1204243a41fb901e807b3d74313869d00de067c489847d1f1e175441c8114806b3d7480f802b006200bc004841d1b3e10ec221843f2036399401a8fab03ca505c0b440358c4e078442f874d026d00ae80f8031005e00ac71994a31f1e00d4351803d01023a5410a8faa81030774123403d88ca2092015d01f00564084004802f006200f4732917923d600c201ac02b204200c47ae8035122606847d34035801200bc01890230056408401e8e65006a1074b4c87d10f3a02940458e9523d6407a01ec03d1eba07b4023cda9048d00f601e8e3329463e3c0448fab042a3a5402d8097288900f620e87e10fa21f547d9901b087a407a015d023006200bc00486a10baa02047c780931cca049401e9285008e00bc01885b9030e3eac04685d50d4215e4004841d005606a485f8ffb0f321f74b4882e30426405c16f8846807b00bc01880811f1e024c350803d03fe091a01ec0811f1e04947ae819f1c66002401780310126399401a85d50d4210748498f131d2a420c0458613014a16dc3cd803d20350496004802f006202047c780931cca17543509023024a3d742dc9285030e3eac0c080479c66011c1f8844e8303002420e802b03021e6c85f418783ba18cc35f4181879a20543a7901b07d6407a092c009005e00c40408f8f012639942ea86a12046107401a96990fa21e740f280a51f56022c8498e95012f119480f403d807a061a049c0891f56024c10a8e94812702247d58f1d2366084c80b40898c6605aa040c0310baa00bc35080091b3e52d40ca801500d601a488385b9241a2d1412380af03fd00c60178097006207bc80f86a9048d00c67ae80970012107401890210b4a) (ReplayFast.packedGroup 6 0x2962367d6150ab615cc940886110ca03348de888d0c3e2f145648ac7148d187e9a196db143902e600282c10ab615cc05c43af8692244205cc799148a2cdc05c8a49141601d429c93270d9d02e605c8acb158e2f1a05cc12d0e7e14e4a2f886310ca20bc05c8c05158502e63b085390aaa1b449e59207257e418459a83af252e1d6c86786fd0dfe03cc30f88f901712cde55c8b8d146e2b1e083938e8f331c043cc8ac72c0a2be650f900b153d2b1eb028ac727b22a42563cc7f0a721c043688e508f331e64a2f8865105e4f2c62d872091fb2d0c30b479995ba1e6460b4851868e0d2c52147d984f653da3dcc54505be0b6400096d52db24e541ba93ef04f644123d7d49b1fe91e6627885f124d6158a3aac7d90f711b06a278fd08d331b442f88feb25563f8a30ad05f237e1b922b8d6dd237e575228cd1bf28bd13861348a54843b08bc10e8f8488cf26244c58158843b21aca5a94b31f3a3fa410e8e8c83631e640d88deb037e3b12002c7ab00090c3e75581a71d5d00b6187802d2b8241a2194c3392b3500161948004860708f4181426980ea08bc05e8def04d239ca1e7ce491c7a12946f4430f805a38240cd8e12805b389cae08f52803b10ec1e7400586a20b7c16c801d0aa200141df801d062e45ac133854d0ae61544290800505824764233802d22761dec0a484d309ba1bec1008699061e01bc042937f07f61a6c28c8a99166e2a5a233c317005a0e12181c5f10c7e492200ec35105b20072134d68b0605007600282c105be007450c8b13158a041c380834d200a1f0c3fa8295049e4ef200ec1331e0a0b7c18b961d000a0b043a693bd22761dec00e871f23b21b04134826b09a6138426c84dd0df6009c7b78b9108ce15cc036806f0a322a6454d8a4318c62a3a28cc10702461ecc3f987e508b9125e54d8c8901d632b21dfc85114310c6e7508c8c860b01d406c400585b20012071c107052e31a46464005858200140718a491596041c3278bb9052f14dca7c416baab226fa071c00502660c5c9de82691ede038c50f8ea11505038e89e84f3178623d41a68314800b0b7c002802d86fa0dd409983170e9a4ef4182857103a205aa002c0050a720b8c160835901c6282c47e88f91592193c05e95d511ea2afcb06855d10c6547c675802d00e21d8456181298a3204ac09493170c29038e07183770a720b049de930504d6134c37d8b91031a4feca7c418dabaa23d44328ac71481038e29c82c12a3e038c6028a4681c714e4aea8865105e46f403a91410aba132c9e58a40800b13cc099831705c60b046418005270a28741d38af8800b042c279855506b21c0447a93d92baa218443287f3105e46f470e872128ae048c077802d1ede002418687550ffe1ff43f587af221203d418d8297092e00140718a13031a0d545c19341077d320e18b835107093206279900520de5b6a634c0bd122521fe54e887f148d00760108015001a007409a41b18f3206cc0d88dfa980b01d42ae4c019e5e0df47f1464f8c9e56ea5e1cbd32de2323a5c0c41100f12dd61bf8339236104d6b0e81348abb13cc083855c96df13cc083966320b52d9e8b78bb896bb0c24ad24b5b97f65bc45c94b4f94ae29643728a0c9697589c94049b7953e29245509265143d01e611e80790be626dc7d683dc967b08f44db46c186121b02142c17702e20a1259bc5f119011b4e1ce86d30c6d2cd636a92e8966701e426a4b31846e030406f4aa782ee05c414349b78abe17ccb1349698d0a3f724aace011dfa035c72a491380ea08f4491490980de248a308c4990c210a2617082888a47148c8e2476b8e824d3c3b5918f0e61231e1848581030a1944a7b48b181de55da446cb932dba2b6a43fc23124b921de36380ef0519215e81a81d8909f0c244b44847828e3fea3c8c2cd0f211efe16787be9027167c40940938126432240fc3092435200e18494028fb70c2490e428b86120a2a144c30905110a36184828c850f0c24143479f86123cc22b8c3090ae1186e319861a802f576c00b41d78612075a142c3090509015e0cf80568e87051c7e5472d846e1a5a19ac4fd22990c2619a8308871f078c298433187b2219218ec38f08490c263968309028e0c72184c72d0f3e0cc4aa18147061210545174225844a2022396c3310f3e0624198830909e6517c436880f10ad1c9e37689468d4312947784667894a3e0a2abc5390aad097616d871104ba2a9ca9b45fd80f617cc881457b8ce225522abd645288d15263ed88a8863b0cc418e8b3a875f124c29e881e84ef1b1c13b43ab837a068c7694327a3062ff213bc4fd075509d62a483ae822f01dc417926f237a045c7d2426585be0d4c8e692e0849b57cc857959a83d302fc03a85fc828f21fc13a832706620914266831d0a8e155c184857b028e425c5c08743167d051e184855706620c7419382450af6133419a86670a8e051c0f4824d0a061c1413b884f22c217a4350863f047e099481c8b3907322cca350cb7514622d6c59e9551058a01dc43b424d8d422e020f4c245099a155c1848501263a159c3938277109e07a4b52824d0e2b397438a8fe48e4f1c9c350c23f0e5915ee266855b01d61c4c2bd8a2305a61a82393ca9d182a131464d4275863a0cc4193854710fe3fcc13a947f212e144c26682450e4e2cfc5b784c514651c9e9728727111a))) (q (ReplayFast.packedGroup 6 0x26244c5856f046e4e0c2458ef2844f089c13b8a58852f291411b8efc844f1c0427891df0e3902e616f80b8831b2ae4b788ad0817302e4113818d04820cac00282c116362b7450f82d9020e2b2c27c93430f8603348de886123ce2bec40d8b1511ea51dc2708b04844f063405c824106560014160822702ca151c9fb9323122e0204adb96b31f5e0ce40658297142a284451a8a13142e03041cc8dde852f0a5c096873f0c5e041ca6287c3237a479c577909b15e10a5e5699329159d089e16c8227143a282c50c93d92baa285ca3988650a9a0cd4508422785b200141608297025a089c5628b13069213e4a0a80ef077e143caf8422785b20e1428788f516062b24113905c870b0904195838506722eb214bcab915b655e456b427789e62d6a0c6c2df031908766098c8117290636160818d043a059413b8aa1195a041c1d38297191d09de10e818d000a09dc03a8165153602e42878a831d424174524886d2c9248b433d84d5151909de0b288f50746304a10ec0b904820cac94e818d000a116413b821d17a5116610e8a4884ef001405c8241031a0cac94e838504ee0ce409686ce84ef08745ca418d8d82059423380b90582143c0c6827715022a6482e86ff052e2184b2484c9244a19ac33d8459151509de05c84670d820634287837702ca1cfc12082c1025a09dc4fc8c8713ee14fc0ac909b0afe325c33d9333082e59242c79355010a00b213bc6fd2c9219ac33d8509017a33ac63c418d86ee0594120800505820e8c16c86730a7213c4a2f8865105e46f425896dd22824f7c51d88cb119a132c97d80ef02b209dc0c6450f86ee09041958005015e1cec32b831f03fa056428796588dfb1bf437fd3fb052d1bf66408bb68d9f041c8a0906f02b91b0605c8241240519ce521821d83160872270c0af2be2195c13c820088cf02e416c82410656001416084e102ca0ddc3398699015e195c100818508cd19ce279945f10ca46f444688f52dba28da270c6c109c2151c9fb9323122e51fc04086cf181601d433946cf84d2293c5288a4d14a60ef42fa95268d8314e4279945f10ca46f403a96dd0aba28da34ccc110d32295205cc2df05b202e2353ca9b01d6322234cc0eb17ed146603a9574824314e428c8b4e8173048405c869927f61a9cadb8bca8d4f2f4c160853929f22b2234cc0b92b6e048434c8a99154214e49c68a1c8d330014090810b01720b0434c8cad1832469c9a180ef0f8603348de886123ce417471f4699800a048408580b905821a6409693430f8646f417b8b132db612f492046998942304460a86fd09e603bca2f8f2510c61a9c5f7882b0ec22fec5a88fe721890ebe363931a824302e4adb8121148a0ebc5218a4920be14e443291bd0ae31b9450543af800a04841d78bcd2caa2e521d7c0050242291408380b9075e4ea422e8ac520ce17c411e86fe875f2e3c55c85392791048605c95b702410c0e52b931b149d0486090830306372a5c8058a188607048408580b9000a0c0c58893c5181d0c0e07f8701000a0c0c05790672be2185c79586c12b523002181d10b077d048605c812105820c0c54f857114350c0e07f830310ca417a181c4f90a9a20bc84f8e1d24ca4dd45084121800a0d6447a84f90a9a0b0407f95f1024234ac829856310c22194066914d268613f4567412182420c6c380910a82431c0429c82f7290a259c36740b986060014160812101722c6c5508c19075e329a090c00505822f145c98ac9148e0d2c48840b98582001405c830306fa048450e80751036021430b86191c89048618180050582048458b8c15075e328a090c2c1000a02e4181837d02ca042c0908adb161a4d0c27687c3237a2d54b2f81228243001418182c101720df42a3816506560484317869918160b2c03a812d0e7e426c649951b23551a660b282c11036021403a83af0ce72fbc76e8bfa8243001418182c101720df40b28fef0a8e042c19580af2be256f45a180ef024e14b403a935708ea04846058c93047a2092090c4ed02421ecc06683af250e300a1becca1162630441d78a98860702e400282c1060629141be8a49141628dc52088f90e7e17c4368853d240e1c6c077889f2be21d84ad38a3c86fb0c0c52280b901d60df4077867315962f34b1f8bb9047a1a6237fc617180119ce0758a45058219cc9038bc1158608f42f886999802059447e437d81d60df45e68bb902ca57c21bec0eb148a19ccaf8816506fa2b1434c8bc08ce7041c55f82cb0da23272181c0b905821bfc339810b09f223e43cc80ef060626dc50f807510310c0e38082c106064fcc5478a9116861e4c53748f982ca0df454b8a1915361a645474799abe22be4181c2c106062a4454b8a1b14fe1b4494d881b14e50c0e31784f90e020b043cc8a1706060b2a3ccc73f0e020b0436893cb113e1d843ad95030c7e17c453e80750a8e15ac2b680810f3119ce37f82c1025a0d2427c8673015e1b04b1195f08d830d241bb837d2686399c36087c3237a035c8f8467381d61c0416588f90ce6442c58248f98da2403a34cc23d0d311e66b3f8e448dff1c0400282c10dfe295452b8a5b14a605949f980ef2be250dc52746ff8e02001416080eb0d9e1bfc3cc93f301de57c40b2957118c51e6656e910b182d1bfe56a910b18111b3e568910b17f102e600282c101721b3a37ecc192c1a) (q (ReplayFast.packedGroup 6 0x32ca59867b2cde025a10ec32b03920014382850508b2087c8b296ed0e66182c5888915046e464c1568e2d0e4e34bc05e80cb06f2424c313863119da00ac0fe41eb85925b6c25e87e480f70b2403d818b010a383c43594b52966385a0c6c0e3227a12d410e818d172a292494c8bc6831b0014071821d031a12d452084ed0a7207ac5058a3b00ee4a04436922d10ca49bc1178b33010a389c7a88a3f1c820904059848f170229120f5c8cd11961c1410f9165055a282c2f48a45074615ec51f418d8a720cac89e84f320b6218406681eb03920e9c8c1818c83d7001489e84b520b6218406684f303d6218c2ff828504be01d4042855d16de380407783a710fa0f3c36e8297148a09041b791331c4e06f472242978d06123c720425f8e0a141410f96ed0e66182c39392a704bd087614b80e3096a087454a906510ca46f4b6e8a1e843b038c89e829709e6087218bc2c900ea1dfa10ed605043a2b7214bc0e309e60014195945f10c621943b091bd2dba072413b82970a7244f40028a0d1182021451a88bf0e7e0d1c7208e3706f2389c11b8a1b118e112439886c70dba1d6c7709310852f1c14282821f22ca5bb439988bf14361c9c156823706f2032ca538e8c84ef13ccab9425f946e254c05e8329128d07ae52091831719072600281c9070d075ea2c885f01aa035c7274135815e15c47b740e383ae038c2a6800503d627e45e58cad153227dc09a8c11069204b49a1873f0f821f0c3b0926f237a03fc12f8c87109e14fc84d86c70dc61bdc64b875b270618ec31f8ca90482105c3578c6b0bd201dc27b83df07ba107c26084e084bf03fc5e5944b18d613dc18d41eb83ae038c09a84f303d62f4c5509605183107ae0eb84f301c604d4a2f8861019a07ac09a825f09e6517c43291bd10c20334130861f14b10986279947928bd097e09a834d068e296209ac0ff000a1e7c2a68499065604cc9de874d06a23c3c1908f0504c2097c38f81d1109e46dc09a86f71e7655b20f5c6ff148d075e07181d703d6290c00280eb176603fca258bab00ee14445dd8ac5010a11dc16a85f5052d07ae0eb80e3059a09dc54d81eb062e2a5c120867314310c5e07f82cd0e0215344528a7109fa2d44a2590c5229a0e5c53e86c7106222cc98d41eb81fe0cac002831706a221c47878321152e07ac0ef8a7d046e0e1213bc00509a9075e071800503ae0c9452480ff04ee13c4a2f88630ec220ac432854d022e28ec5a8944b218a0e5c1d78a3c864b075c27880e30a9a0cac00288f501fe547c7f795f1029e054c00b858f024e07b45ba41d789e2038c00281d70e3a1cec192833906ea517a39dc4f10a9a517c432882f229a470c931471d89e21534a398a7709fa1c6e8a690b683af0b3400288f51e21038e07181d70ae62a645e590050f8646f418dd6db1625075e07181d7179a2f0452181070da202f418d8b8f1bba2b1218dc317148a327456241d781c61c6c085800506360df40eb87c304d11c6e1ed92eb0dfb01d450c4269a98a09a40b0431b800a0c5c18d84d5869a135480245718cae0f92071c0e30ae658549408865237a15c452396dd143915c607185732c2a4a0443080cd065600142b886fd0482563c37fd18317251bf652280bd12262b222b8c0e30ae6585496040e381c623d42b88a49152a042c16687bd0d8301d450f457181c623d42b9800528be21948de86c10ae209de5228241141608bc13b45718d8214e42b846c1a7b256348f840e38ae6001436086ff01c62a7c524900b059a08dc0e48eea81c7041c0718bc70a6a21ec9e486fd1729038e166960501c644c460640e3ab76320c07181c88dff1b042b9832b0a72517c430886510ce03348de888f0dfe1c6c2b88a448e3720bc00282cd27b2075c70e8f0715220ce43ab88ad06fd1bfe8de832b000a041c8a081c917fe0dfa37ec1c919051b060028b7e8cab2a4cb348bc4857318fc15c9476831b0634506458f94922d9c5ca4589991e2a848b78c188a1f43740ed44e18ab24394a6244d583ae1f0a233c23714890dd60eb8864862f0c5c1ba44598e0e1414b3243a3847a29121c2c63f1f810df64288a5510a20d345c741b59eca40240da8e4486eb0014ac842978c2e38aa13bc2d51f8509a605e8a54833b3b64763819d1e2102e60d58eca81033eec1758f9c800b0cac05c8553010250a43a28241000a19543ec8768844f14dc29a82ca8397259c53f4081817221a405c832b0aa65b547d480051ffa19240ed863b27a61b1c2a78ab50dea09f413590750146072c11387b916aa020413b82692b322e1213bca13142e3e2c5084269a6862e143e295750f4e4282113c0b90aa64f4cb6a9319024e000419c8ab5044e09a45218ac50d9e2f2a134c22701724f4c37a857303965b542a98ab52db209ac1958fa9000a3ff432481db0d8e00041ba82c106fa09a450c822f1ee909a638093712685089e0e580b927a65b5455a96d904f600041ba822704d216245054269acaa09a4564422781724f4c37a85730396154cb6a9319024e2ad4b6c86c700020dd42a782c1044e09dc43f8a1c84ef09dc92f8a1a84ef1c04708900b1425089e00083390a9e4d0c066886128ee50ec16541cb81724f4c370855306563ff432d86c700020dd4b6a854f156a00141608227168e1ee45aa81cb0912240c4809382844f196c14b8227181e) (ReplayFast.packedGroup 6 0xa343b481f52d09072e3838bf4839316a4105419d8ed2148c0f894fe80f3152c36f4005800a21a403c4121a47a2742002c079156a048400281c9148e00140e480790aa6290c46588cd065a0d642a791c71ffa072c31d821a82430594090400582420594090807900020de40e4832d0aa6471c7fe863b000a2a7454c88ef11d613cc2b1856f046e34dc4334005800a067416687fa843708dc696856e8393086c0e4812100f2153c0b2845c8437072410d821f021a04840b2807900020ce419689f913ee09a42a991c70f8a3ff4654888f0c7615bc11b8ac0843f1eac03c421b8392048403c80050002153c1bc86090f564f4c40e86988393048403c88f503920e9c5db905d10c203348c187ab1725072609088f500f200143d580010a9e0ce474f855b0ae6089c5ad88dd0ca906761ac854f0395048603c8ab5000a0cb41c396d90392154c7fe81ef0339025e38c923d1a5101eeaff959a80f3001403c8f0d00f501e604b807b00f20484550821b04821edc53b8077276a287a10dc07b012e01e454d8121154212d454a8535153e23cc478964912a219ac53b8b3d143d01e603c807b06560c5a03cc09700f6086c03c821f11c623844a8848f010a28d4720421f843e01e210dc4f30a7201e404b807b065600141a994d5043e28241c0866b0a4214bc1158f052502086c433888f0486239c14b4079824201ec04b8a9d1532417c4318867111e483452c873f0ec214e403c8a810c7e1d6c363907d15261b3459a835310da48b447688e9046e0ab439692b3151619ac337866d259e15f429588752afa02cc48993870bf501e60908097153a2a6429c80af0aa2048404b8a9920be219c447886d245a219493784f3046e0ab4545841112fe29d49c380b300f22872156c67128f6287214bc00500f60d4c50491cd0a4214bc782821b12a2123c28c8e4084cb21ec4c7418d815a11ba04bc07b000a0cac5d48297031a44f404b807b000a0d4c8e68a090a4214bc782821b04ca02f41a58e991c6e48f44a882f284cb262c56b826500ea55847204297831a087e2a8807b000a0d4ca6a8a09056a14bc156418d812e04841948c1123061f143d3807b06560c5c65493a700ea2c4a04bc09709e6063403d832b000a0d641a98317227a5354504912107020e0c33585210a5e08ac1d388ab1e0a089c10d905b001221844338313019a223c3ff83272172087c8b78c16843f089c2798b4b0d2617a410f8731091e0a5c13780752c6a3d8a04bc4f30242063403d835320be21948de8097065216220c6c53900f60cac0028353062e063489e94d514120e0433585210a5e08ac4558f0504360ab482d886110da219c066922d111e090c8c18ad9017a4e72121c4f30a724acc5a585e9043e0a5c03a8242855b3c1425a832b000a02bc7b7827124861cc4282969521d24b4a0c6c07b024214e482d920d10da48b443080cd06560c5c156818d00ea4e9a04bc4f3020e0cac05783a7029e103404b42ada30630520c6d18315b50486090818d065601ec18b8cab0d4e2a6c002920d18262c5411e82d500ea37744128e2f016632648418084831b01ec0c6812111ea0cac18b8a9f06062a0c29b82ac860701ec47a832b062e2a7c1928a950a6a0ab630a8a1e84bf0b5497d914082430ab4389807b06560d6418b812104be0c0c53e853f0c7e483434c873f068e41f4363831a868f1c4c1ed831b8eb622cc4178346860701ec38982ad02420d64195831704be041c18d907d0d8e0c0a18dc32b00f60634156812106b20c5c12f87132d62041c16586d1060732741df412180f60cac18b82ad031a0d64278853911ea517c43188650ec220bc19481cb024203fc83e86c7277e0c0c39f83490eb50c0e47a854d09e2517c43187611056219418d941f060504861ac807b055a0cac18b818d11ea072c19481210e7e13c4a2f8865237a218c3b085390dca0d243ad86d1142d0d2618b95028653483403d42ad80f60c94195807b062e0ab4057818d0e2615cc9068329152e29541ed8a8f0e7e0a1444f8347a77e2862194c07b031a0ab490687130ae60cac18b80af020e0ca439f810723061f043e182850e150ca66078c070da2327456b42858da214f42a885ff0ec20a12156c07b055a0c9607f832b015e4d44855431b949a045c52b42ad865601ec90682ad062f00145d442ad8656063405784f128be21948de88f50a72048439f82ad15221b9450b42ad89e2517c43187610bfe14e42a886d1050b0a141bd412189e2063447a871302410a16253875b01de0e5c31d927084bf259c642418d865601ec002959480f701ec0c6825f22c605945aa8b71175d097e002807b1d72063452280051d72458c0b2832b16aa072416a85f1251d06360c6807a843b4ec4802418d82ca0cac0028b55031907ae83791ca831b0c5c0e440e38d7221dc9ac4097800a103a03dc0e3000a44f40c6807b12c6290c4b28b8f230602f43e287a703d62eac03b93b7148a09044638827158a08bc04280971bb107ae0028a43227a2e3c8c187c50f4e25944b1870522ca0874156846700ea44bc5dd407b81c6063489e800503d6097c538807b1431097e47188e10a0a0ab4b728a1901962a1c164818b01823a120f5d13d06fa043413487c30f8a46f43fa87a703d6087489e800515ea0214179891512324edc05e8b110482231c4138de7012f)))) (q (q (ReplayFast.packedGroup 6 0x21840668a23020e02f40ad8127064e02d4ad2432784aa0b7c1228a23125a24ac07e9393167e23d415c4317a306289a17bc74116410b7e16f80fd05ee0c0e083918522a50bde16f82f706b20c5c436880f2d4a0c0a18bc0fd09e64194a2f8f7104ee062496c8a2686070dac1b482d306160c5c51942df94460bdca3c82de85ef0d1419e8a2285bf417c07e425585be0c0c12a80fd0ab6059c122834106ae3c8212ac30305be09141a08255031203f4279945f05be0c0c12282c510da203c364425582660b8c17b80fd0ab60b7c0b3824506060b1427985531e66438490090a301de0ce4a038dd1237a095418cc80912150c0e07e8303163a0c640c4905f10da48b416f82450ab628840b390e1014643aa18cc2df048a03f4279945f10c203345108313820e0d14559430385be091407e84f3060627840c4430385be091407e831316464174436880f2d4a0c0a189c2df048a03f4b1e897b20be21b44078303867a0dac160832719690bde0bb817512561d3418342df860603f417b82df163a0ca418182df163a0bdc1a493a901f90b7e17b82df062603f4279831904ee38a40c4945f10c2033415c812720c50c6618c80fc85ef0b7c07e8a2105ee09dc18cd06527b22194800818885ef0b7c07e8a2105ee13f4a398a2685ef153416f80fd1442453443295d506910b7e17b8a2105ee0c6407e827720ca21b491682f706260cac077814f014628cc16f8f11070e046411580e0865703f48328865237a042c27993af023d0bde181832b066a09dc07e84b5167e0bdc1a4ce2903110cd689880fc86570c0c07e8b2d163a509c194d29904ed0c4e18180fd09e60c4c1948b1d074e45bc5914329a52203f2189c359016a0c4c18cd42714650c4e2a680fd11ea2884a398a2709fa2adc8a6947114510c0e1ac80fd09e60c4c18180b5144215343d5913d031228cca2f947310ca0cd4513430386321eac181818886330c4c89e8a3286270d6418980b50a9a126409983510c790c4e3d58189060603f429c83132cd203f2189d13d16590c0e07e830301de48aca8f8276860703f4279945f10c620aca31941d029e09dc2a880a327b21b4459195ad148a57a4285814a85731534184951c84930c24854424786123c720a5c4e70a6a0ae207ec247048a03f42a384cd0632092451983130da20b4c29e814b14421c04a0d8e1d121e03bc44f88a714464624415910f014647c403b8a2723ea208498e8a3114524954515414b899a0c4c3688147241a288c185873f2bee1e6c7fd9027117209ec407814b2ba63d72124c31911922314123824501fa133428183031442483416d8a23104e0c2cb5282490e850c0e18c80fd0a8e1c141238245099a042c1628303144653b493b83390cd65a945bc836b144e202c8fa8821111e28c49598a2886070b1425a827709da133489a830310110c660838247048a4b74a28424781fa05945ae9163048e0cac9d78b2c848f03f40b28b552b6e09dc2899163028e091c519831926622da218ccdf10a2611d44a7424781fa05945ae8df10a26091c51080eb164611d42888b24848f03f426695b704ee1b448ac84d302ca151c0a38e1d2836227407787f302a614bc3bc83390f22062c0a542258612053a07ec225048e28bc07e8b3b06b202d42a6893d128212d407f8b7d01d651bc5b28b29289609d45ac8b0700ee2dec08b87a5274d091e18c8a2f0652091a18cc34916f903f61128a2f227a2df41ac80fd016a0d2207ed13d16fa03ac5b2855106a21d3418c8133127a250424c861118f62db42888b59156e512c07e8b28844b09141128a2e869328bc0758b650aa20d2459d946f16ba2ca21a4d20d2a3e1eacaed8b2904ee06240778926844b24f44a08225241a2cec1a4818910d2516c5be950d27710d26112920d16764b74aa8422586922ca419484b504ee13b40a5834316f608949224349a5ca2df21a3c30b0829091e16f8359096a0c2405a8247070d0ca638284b5068e0d6416f9165016a0ca21a3c245020e21a40c4830902ce3c741858b3b241a24945944331928a0382196c245061212d45d8432b85aa052a194cb7116b10c9e18486e90ed50c9636387571a890c6e3688f48862b01dc1988f70862709dc18a83130a82289c8fa83150626289c266854114624c744108a2b156228a218ad5b7048a13ec2a084cd05a60c542f78837047e40441eb87570d390c5627d824505a601dc27a8313099a28c48e78ff3145228ac29f86130d8e4bac510920d14465a946d94313a5ca09140b28513079a19a40a380ff24f6053c21e897484ef09dc5b98313048a05948b185470a262ddc516856d01d60b2c23a851116d50c4e516827716e613341898a2d020e514413b8b73127224dc16082d3058a2ddc99c8b2684ef09dc5164303a37a5b6c0a5427786062ddc18a8245227a2ce413b8b27156a4ea40c44277860609dc5bb431586062ddc18a8b2704ef21a413b8188862b0c0c5bb8315062f21a40c44315a41a0c4eaa98b388607595459c8303241a0d345934303860623d41898189062a2eb459c431389e21eac55a8b392c0a2c9a181d2e5048909a611582691ee50ad65ee834b14c9067e722819f1f2d0ab6a739046852f3f644b48fda84d31a2482140d39d22034c72f424391ee3692120ceeb037e37ca10fd48b0c6a4b3a10dcd7d0401082e3a4955a83eb) (q (ReplayFast.packedGroup 6 0x543c433888f0d1a19ac10489d11f6e0224817835d1bae26ea13ac0010a6a14e44f9419d819e02dc0008255136658544e5823f2cd6247a067c275019e04260ce80b4819f02dc000810913f2033c2ca85850df209d42c88663020a185c42d90508213042413a427788ee02d213ac0b7000227b44fc80cf0b2a161437c89d704ea020c1c8903b0732412423d89c484eb275c05b89f90002033c4fe85950b0a1be42c889f50cc246ea0aec0010bde096a058c001016e24a45004025861215d2010c30929fd000604180010c9a02d2000c0b102ba53d4010836f0001008605b89db13e2264c47784e722dd0006058815d29ea154c000874100260094010801b04ea235447388d1047e09dc436880f022e548cad781650cd6455c9308e0a84eb02c40ae82270e82126c1ca85530a62049ca7a800120b62184066917302cb0ce43bc87111981057605b92f513f102c600080831fe6057491e80b10496004c00d807f03ad02c60418ff304ea15143a081470eda16442c280970cca126c1ca81f100563bf204bc0830b2a0e4c2c28d4f012e4252000c36f016200041b78ab5000a02dc04183950b220e4c2c2832f20261994579923d08e611c43ba85072dd905762a2931c8163020c0a380130b2200842c2800502ca37c423a866501623d1416f41039c4a0f547ea40b782ba095419489a9016e040c4e28013003601fc04183311b4e1d344c5816706160c2423e4331816e057419489fd0657493c05a4329a1f602da0aec15d0a72156c009801b016e040c03f82550b2a16642c28ee113a25354059833902ce416c43080cd2b360c9e8f688d682bb156c05b80832776004c00d80b7020601fc12a89cd02ce47b2084c083072646ba081c083072235e205bc08307220e540128393003602dc0a385030a8e042421383270e0a495ca498103022609d491e84710cd60ca43a993951ffa2c7c3a086c70c760ce4150871f25a2049c2f48691111603340ae88d711b65be48254329816e151c0418705247a09d4236849b256e140ca49832707220424213814704aa31f4194899b11aa26ec4cf8077017a18fc6f2432980260094010801b06560ca478082732a420cb605e807a865318fc194432b937a236c132c07704c90ca68118ea5061602f446843278722020c05b8109084e271c03b8255135e09d44738265817a0d1403d41098026006c03e40b784aa429c05b89e7016e27d4832886d101e02dc4fa8535016e27d412a89af12162914906826511cd02de05a810909da0c9c2b18867111e0ca431d8275016e1a4c082866b13a202cc9458922865302d412a819d214e02de193810909da158c436922d0a6a0e44009801b065619ac5a585e9016e037c05984b700fa568a05bc327021213b429a832b0cd62d2c2f483290ac621b491680b7016a09541c8806f00ee4cf4ad189bd096e18fc05989cd01ba0cdc05184230f1e15d2195c329064e0424276856310da48b405a825513a202cc48980dd0146243431f842312424ad419b80ef0ae90ca6193810909da158c433888f07221a5c34985e90cd61d644e895a301662422193c0b504aa0e444d4823f064e0cac0ce8329116e22d43d4888f0d2e1a4c2f4866b0eb227445cd95a2865709544d4823f016a059c471832b13160d1c43489fc86570e542c8849b0b0a168cadd8660865309544d480b7016a06744eb82d713fa26344c5920d0e0a5bb216bc2d701690c9e05a863b033a275c31f89fd05af154c19b8ffc833b02bc1934109a42a02d412a8109020a12d44d2823f0651042612a84f30ac621840ce8109096a0b2a0cec0cd072219e4a7a89a5130e45b446f4109821212d44f9410989e6158c433888f10da48b405b8255072218fc25a89a5047e1a5c34985e90cd6274405980df16a60ca2082c08307220e542a880af281102de28284ff09ca02d412a87130712067445e89af135226944cd85350abe01dc432886d24de46f4916832b015e0c242ba80ef10e6401c497811d0bfa0e6c082810b02120b5c3fc8781016e4e1a195c50504aa266c009801b00fe13fc1c8956129de38e20cec0130036141403f84ff072206744f789c700ee0cacab090b113b10cae282819d138e13fc4f789f50a6a01dc05a8255015e0c242ba80ef125e0b3c48e419d84aa059c0ce432981060e541c989c113da01dc82f892310da219c059922d111e11c425b8bcf0cd6123c05186930c760c9a0cec0130036141403f84ff033a47b44e0419d8026006c282807f033a1b1c39591ed1c023c444e2811910e5067611f80130036141403f80b506123bf48f68f1d033a27341858f2712f256ec24743278aa2598218bc30903f90b7e0a3932485b30cdc05a41fd83fa02d213bc22720b509d68538255800a02d2122c44320f507fe0ff80b5861202d210fc0a32755062627889d32ba9045e19d932081fb153417b40b5816a483412a40b584aa0b7c1228ab503120c9c19488c5119202d42a6939314660b6407f80fd14622c1c13a86f7109d03f607e80ff0a9a13cca2f88630ec220ac43080cd10ca045c18b944b218a2d447f38a28816b0ca419380fd09e6095416f8245156a0624a2f886d245a218c2ff835304ee02d416c832d06fe28cc115821f06f63b7c077811906610ca619380fd09e6095416f8245156a0624b29945e864f03f4279825505be091455a818928be) (ReplayFast.packedGroup 6 0x2042241c0bd29b50a1e03680268157473c28084fb09a6245c4af8483028e020c2478109015604d42958413089e013c25787b12d2a07fc35681db241a1de41709171050d152e6a68d510eae350a28cc5270a4a14642fb8d94852f38cc72487571c8d034e0698fbe84a70a5c7204251864e1b1207bc0fb01ee009a0e6c10f05c1001e3ee87e904a2094c00385770399148e0488065004d146e65985308a3336e4298418d8baa063220dc4610835018602d80608a2744bc3d080cd244a226a285ca39241a292a27fc0cd10c21f1441f947709764962272d08d269913865a292c489bf41143439046836f137c0de81b71e9d137e7ab81b31f7913760d38f4285430a6c1508a251a4a0e0a15fc711057d05760ae82ca86471d1c1918262852f146c72680d11cb509a614b82690d163dca26ad1430c6d05561848154899b03fc37a846f255a1f6a260c99510b912f618485530dd241e225cc309001112de6178967189902d668680b48003000405a41f583ea02d203cc0790169086e10d80b4894f59cc05a4135826a02d224dcb490169007600e80b481db03b405a40ab815602d222bc4570169074e0e980b486670ccc05a4383870602d21c0c3810169123e69180b488fb3c1405a4477ab7a02d20fdc1fb016911ce5f980b486430c8405a446f93d602d2233d42b016911267b780b483f307e405a44438c9602d220bc649016907be0f780b48307060c05a41ed83da02d20f8c1f1016902b605680b483cf079c05a41dd83ba02d20f0c1e10169077e0ef80b483a3074405a40a7814e02d220ac6470169080610080b4881f197405a440d8cb602d2202c651016906160c280b483ef07dc05a43dd9a1202d21ebc65f01690ebe12a83ae877f19fc1bf43af988e2a5c8fe8c47059e2c4218cd407237a0c621d3c30902a50e8e1a09302873748345224395948a203450d43938bb615e21c8c4d109be13746b5413d829a04f20c6c63303690006000818c80f3000403c425d800209721c4c00110450e1e000881681db0004076421980020862092c00102490e160008d2e8707000469a4381800215ba1bfc00116c50df600091b886f3000430d4159800205621bac00122910dbe000894686bb00049bd435980025a6a1a9c00108910d460008b568693000420243378002516a19ac00110590cc6000933a865f00049c143298002209a193c00123250c7e000912c8203000408042f7800244ca13ac00123fd096e00090c68413000484541f9800241aa0dac0010b35009e0008026833b06d40ce81b7037238ba0ced2351eb1057654780eb1941050e5228ba50c7e2e6209fc1ed217904868e380b4820b193c05a40138aa622bc17b813f002502261918088819f1d34b1c40b78d5207fa058c143028202be18f80b4812f07e405a40898e8e58e203fcfa90169006e2bf946880271d042a9849905ee1b9c99f938108aa0cdc44b400580021da48ce85450a06175a000c0010026006ca8484fd00fe23fc12a8167000a47b44cd400584aa000447f800502ce004c00d950909fa01fc9728326810702bc05a4005816e0014503800107220e54a8488ff09ca27e429c87ad0d8e09544d9945f10c61d848bf899302661d3492840058972000604180890026006c2a3931d00fe16142c580cf016e183c00080050162041403b80971c8a05745034105810602242a3931d000202dc12d89ca812f01dc00280830112004c00d8547263a01fc0678147000216442c28e411c6611d43ab86611c8d001604180890026006c2a3931d00fe16142c580cf016e183c00281470b2a000437c839120a2392481d902707aa273418589cf12f10016000800504aa26ea002c255000a02dc6eb89b2800b02240828005012e39ec084c6570169025e12a899e800b025c0828595016e161400086f90b22267c3308005126a415a04bc097011104162c2841d019e022405b808304aa04149098956820b02dc4d989a51336581c4d740cf81123fcc0414089800202dc041839504aa033c0448105137626cc4d2899f0da23a6c4cd886f0002095408289bb016e26cc4d286d10112267c2ca85850df2164433091bb135d0416044800101060e441ca8393024204144f989df0466042423884b725b61a8c3b889cc82130004067810513e60484832886d245a08cc04183950166037c4378f00820b04840848089019e041416586d109e2020ca2f818910c625743b095f729e225f2082c121019e042427882750002020c1ca810513a25b5c059928110da48b40ce825b04663d420cec0cf04ea13c49408865105e218c3b091a32b06067474d898727a225820cec97927a2256a082c10502430674090866b0112033c08492e50412239a0d7c1af2565082611a84f128be21b4433880f111e578c68b92b312fa48344ae419d824219ac067810909e202240008a0513be51dc433888f2c422482084c089019e02dc00089f1140e276c2738109140251dc11a8867111e4acc33581208213033c05b89f109ce00045038083072a517c436922d020a2744b6b80b31396228c48f41058cf6020a044c083072646bc2c8858500020424331863b016e004c1ca8551015e04149ab80890412067450042098b2a02dc2c280010df2162c307865320a102262c2858b016e183c12a8001019e09d40418591093602c4184819d09e2057412d90212502))) (q (ReplayFast.packedGroup 6 0x2846c3808f25e635d2050c03b04da0c2426c84db04f2014c15d8283009a135c267816f1b2e000c0a881c709b2136c15d85290a4a127c2ed8b4d01420e240ab417b9b36126426c84cf0e6a060c6ca416f89b20a3c12a804d0932133c1b0817b1aee35cc001816f0e6a35c40c1c1bd29c105be0e384d909b60aec2948525093e176c5a680a1071205ba0bdc36105d6001c8684053808e061412a803b04da0a0c13c830902e214a4293849902f6355418380530006365c6e18d631b0e35cc1b082eb0306421c5f18b871b7218141488639296a152a0bdc04704aa00ec13682790612079c6cb8d631b0e35cc1b0817b274235320bdc4d7099e532ca558400811f135c267808f0801014e0b8803b04f20a0c136804700a6135c26794cb02a105be65f80d519dd055e66180d519e5054605d840080a70c2412a84d9099e014c39a848f024b136426787350a4e14a40e38307093235ec6ac8d8b1b0635a46a082eb034e2b5456e86d115b5014e0e381fb04aa4bcc04883f700a635d46ac40538612364c09285270a520c240e383071aae55bc1758052824b080c6a44091861204940488d43042e3662092cd41042e3622048c255024a024466b41258a4e14a418481c7060e0bac09283612ade014a092cacd170e55bc14881bb197502466ab80d7197d014e55c82cf170d011e0c28255007609b41418279061216441e681710a52149c26c84db0a3a07b40ee81ef1aaa0c1c3b7804701220aec0298d971b0e35cc6718d4d05d60a445c58ab903e606a41fb8cc88123176c949863880a7014c6c881c919b5014e26c84db0576014c048875702a2072466b812519a505466b68d47024b0bac1488b94812336bc0e48ce480a733640e48d7e808f00ec14185270a3a0c240f7876f0a5209b40ee83071aaa07b413c8591079a024402980468123135c26784010076023e02f922080a71364267873500a6023c0e48ce519ae3364670859b05d61c5c60c408f89b2136c15d84cf0e6a36bc6bf8d6d1a8e36ac3ab82910e2e2f4a029c4d9099e1cd46c88d9b1af6365466d8d4308461c5c0d58b02808f00ec13c8d8704da35cc6a6829109b2136c15d8283099e1cd40b78db90b122b2201dc04704f600ec04885d71ece32f201dc3090a52147401d800302ad00ee18485290a3a00ec0928d5480770f3418480470b8602440a8804304de05c424f816d0bae3d9c9448d071abe355c6b18ced01ca00ec1c582eb011e5a443ef878300a6180a0a8c2551b22356c6cb81ed227216a466d8d5508461d3c31087d511064a943214091808e09ec13783090a52149c04881511aaa0c1c2eb817b07ee364c6aa826f034a0bac6b741a586120954293852904de0c1c13d81a506c236020d2c22f159905ee0bd81712512069410382031a7d081e12a84d709b2136c26782eb040e33e40c1952c834b05c4021849f0c11060e1b081bd159905ee10180bb1a85054618485290a3a04962fe815681230544023827b0a52149c292851d012217f40924091808e0244184827b060102462938529008e09ec0a885250a3a0244092ccd919a2046428d40919aaa060c12a85270a52011c1378309060e09ec26784d707fa10042e1859102e2127c26c80030b3205ec0488523024a16540d286130232343a0d2c2551a8235a40d282eb0c21184e0dd8361091e2ba489286e90c7e183a2cac203197505ee66680d51a01011e0bd80470bae17f46b2830900060614689804902e2135c267859508020ff466585990c26099c08c8d8a8c2735546cd82550a52149c24f83071aee0bac1038cff0a4635440d28611959a08fc56c459582f6011c2eb85fd1aaa35940b892890b2905ee0f685d6808f359c2eb85fd1aaa012418481710a4e135c28e84cf008e364412a8003030a1dbc6d68757040e33dc944817b07f9183e11f85fb847a2bb20bdc49f09ae133c9448523080233146a385990c1d011e2eb830902f6011c1848d930bfa355418481710932135c2678255000606142fb82070b3233cc944840082f7175c2fe8d5500920c240b885270a3a095400181850bf61dbc0bd84a50eae1844944820719d1184624f84d7099e10041fe8cb70b32035467485231a0a183e0d292bb15d917f62c894ae8bf7175c0b8800329a206142fd92890bf9182602f8603814e009a2fecd55040e34022fdc2550932135c267840107fa16642fbc5f7047208f462045f795ca08fc58545d786124c522d1c59b084636bc3ab8d908b37336c3ab8ce48b331a7c3018638839302340e445978612055a2cac20719fd16460b885290a4a127426b84d909b6147426782550106114c1848383089209e4141826d0b2a100439a80bb0b21165626c84db0bb618142c8c2bb091e36322c7c49d1dc1162e220807c8b13361c0d58d4c850f136c26b849f050d16160a7911b0082082205bc0b703ed15f62a2927922ed15ee0dc8d3889ff13ccb68956286cf0cec1b341618f424e7c3d140c388120d1406184ff02c224cc26494d8874757548b483a284a3165c12844e58e961392266c309099915e67aa80968a4705cc291418d82ea06322bbc0891e6515d627b86128427052410940178612005a076c0ad01d913a61cc84e921ea212c667884b1066211491283990a76421406892ca8ae7030c2b8ce8f2b3515be5f780eb17c9157e29087e28a9f03045ec448f8f7e) (q (ReplayFast.packedGroup 6 0x1bc047823f03c9023e24c80230bee149c504833903c6127400f80192056041c27681230f660334acd89d50dda0cba024c1470091022e00f80230a06023c04582450121023e28187051f0e007c00c8023292631f436c83748117140c011801f015e023c0a380a103ee027404f862d011502763168c7d0e82027458f409f828e02840fb808f015e032c04f808503ad027e00c83310a061c1439b882106a2027c0c3934c8143007c0a380a105064d42050c0a10a061c1439b8023269a44dc95440af8046148417e934c814309ec00f4093820e07acacd408f8a06007c00c81e30f12072c13d81e30a06007c00c87890396189c011808f01231ba463e408f828e07dc045c27d03a5014e0238578809315147fe40478c66189c04b401f808e007c7438023028e0124504934d011643a48718201012e0be4145814d0282425a024c047003e3a1c01181470e9a1d2c02485030a42425c3a5874d0a4e011c00f817f1d0e4e5400c8023028e0ddc029837718fa0a841ab408b8046051c9a690d521d2438c2c0857880a715e41ab85b917a10126a6a90e921c615e2023c17f0046011c290843f212d011e87b8a08807701dcb41401f82fe3a1c00c80230c160dbc87b870500463a1c305860500320d441b783850076140c9ca882118fa051c0fe801f16a900ee84983790132106200fc0231d0e00641a8817f0c160dbc1bb824b0c0a0e142819395104231f43828147003e025c0498049000e0f9c2138212803f02541bc40198046140c0a3817702e205d401d88212d3a31f40ff801916aa0504145401982ea051c0b88503004600ec410969d18fa025c115854722c6033c98e801911a625c44d0890500ea209200cc1470a06008cb4e803b104205d40b88c7d03fe2d540a0879f0e521bbcae58019012e004403e89e50776007c2a3931d018e033c363822b02e6011c467890103d22602023c17502ee011c47889dd05ba27a2023c62f06163eac7f882f12a9100ee0ba81710046140c0a38767007602bc04b824518f900ee01191630495008e3828503028e3fcc2a3846d212e47d401d80190b1a008c1e580470d461aac9a6877d25a2467c9118112808f05d40b8802300321c1404b80b11d761e7c8cf82db022500ee023850322c611b401d83531d0e1bb41ab8158808f051c3a696390e0a265c33b8675064e094417b8e8680770b6c1944037861203fc224400986123f2a003c0090612014c003400980761d4c0038051093222140b884d909b6133c12a8309006e00241dc85d31aaa011c1f8808b050609b439a808f024a0aec247408f8a52127c02f80271ed24ffa023c0070012174c6aa8499110a05c424e838308760ee401b83090a52135c267840325e6176c22484d909b609b415d80908013001c24c88850106001c184803b0ea6171426c84cf0b5e022c1418735011e011c004408b800e0c240454037800e095424c88850a4a147409f8036811f127424c86f91b95011e3ab8dc480770c2401d800709320a0c023408b8932011a029c499110a14a413c8448808f22142948448807712640038885008e042429383dd04aa00eca6685fb03c9011e24c8007110a00ec292851d008e11441f68ccd01ae339a023c499000e020c442403b84aa14740038499110a14946b381ed006f129c12540078a52149c2c88309007609e4141826d04aa011c01b805301ce022c6af8d5b1aae55ac047842319aa53446aa830705d62f8c56e83110586001c3fe408f98660b3c582408b8b220c2401d8279050609b4023803700a6039c31d85290a3a023c04581bd0376068c28c854b0bb652b49d28cca8117023c01b805304aa00ec136828304f20c242c885290a4e126426c808b15c218fc2d18ae929a215846aa830729c22b346cd82eb1aed022e04783cd0b220c2401d8279050609b4023803700a6039c1b08d910b5203a42d1859b073e022c11f8d9319e6032c23d8b00811f1644184803b04f20a0c1368047006e014c0738255014253446aa808f01d22bb2047c255014206f40dd80e902a2023c6b88cbf07ee35ba0a8c17b19860fdc6c940e986c2050468e40a181d20d846c88cdb08460282074c63b18662bb40de81bb01d233746d58cc507ee07ca074c42319be33841fb8cb281cf09546bd8d591afe362c6b48757011e3554a688cd9084630cc050c2391609023e12a85290a4e071c175830717c608b456e4037808e00ec136828304f20c241e681710a4e1274248851d0ea61dbc0fc81e70006171c6aa816d011e35ec6ac8d7f1b1632c46b48cd9071616b435d82eb006e0c443ff87fd0fd620541b18785000e095c1d086d70c4a188c07380e909461c044298205040648fa047c527007609b418482830a3a1dbc0b8849d03f209e404784d909b60aec12a80a10c0a123a050c25509b2133c39a848e811f149c01d8309050614743b78171093a07e426b84cf0bb60542029c04704aa00ec136828304f20c2424c84d909b6014c15d808f1aaa079c6cb8dc31ac6361c1b080a10ac253840de81bb1b7252a466440a1808e023c6aa81e71ac600ec13c8d870612365c1b082831b86136426d826d00a60aec12a8499069e370405094e1037a0e4c6dc40a1808e023c6aa81e71ac600ec13c826d00a6136426d82bb0506133c39a8839042233ea047c4d909b600ec13c826d00a60aec02381711ace) (ReplayFast.packedGroup 6 0x19acb3b822c881715dc97282f314ee483451d83a384660e8a179c25508162fac53882f318d604cc0758c5502ce0cd2179c2551842102c5f5920d17560d0425a8c65046613b4162810b05e61ed2205c419081631b220cc25518420c2c2b28a7086cb0c2c4c6823506c9102e12a8c2113860cdc1d7823f10d231ac169833d06d6202441791bd1a222bd21f3c52b23290b460568602826f04dc53a82d1003229c2168c13714ea052451d84b5241a29bc52689a320c9052609b8a7500320524538418984aa156c0b34149aac621b44078d33142104de09b814914de1b4453895d50312218c51d87612bee061e9068a4c829309542a6813701fe059c01280832bb6121c526830b029104de09b82d314de1b440c3868305a228ec380890f05310b4629e920d1b7629320c3c13705a629bc27c871314e6061c51d920d149a0c2c39f86190f35061e36895831152203c68b4137830e04cc3a6925101fe04cc2a0808f29d20e9c21a8136830f293407f86f10d8e0c2c0c38a7305a22842116c22d18be0f9c00c8c6087cf095453692e5183908b65368255183a08b45f392e507ce3182116c255183a4b941168c6087cf0f9c00c8c5e87cf095460e916d019a218483283e6845b09543a68c1d241a28245d38339079608b457843e7896a31721eec5f32c9d0f2e08684f3058a534a1c8c4d707210e4e08584ee85c33bec3508eac857700fc0218200836706a410981b305750986099842c849709545c440b5816a092c4348aca816b02d4522824b159623ec19b40b584aa2aec65c825505c209541308ac515922aec557824b159602d450542f1a7f21b1c3a08472816b0ce447a90c1016a0bc2130ca0b04c22afc2ad801901d62b22130c26100322b22130c25514162aec0558a451e12208455e424b84c22b1400c8255091e0b8455d8393148a08fc1258fc2872709541308ac50a8e00648fa82e1091e2af404291e284c3282c1c9826087430954170439f86162bf21c9c255068a2aea1c5c10723cd078e0f1877708aa09d21aec67f06b90e26296859686af09541ab43838812331a1bcce6b1d4a03447234309861216da1bbc3090b5502de18480b681230c2404840a186120282073c30901cd014e1848052811f0c240474375861243321b9c3090b090a5e184829686df0c242af436386121122131c30904c501fe184807e83eb0c240fa43618612119a067c309019d0016184800486b70c24a1e40fd861203f205ac309016901e6184807884370c2410d428586120a1209ac30902690d4e184849a803b0c2400e4219861208621a8c309236d0cd6184847686630c24a29432986123ff2193c30906e50c8e18484c2860f0c245c243018612582a17fc3091db90806184820085fb0c2420542fb86124d4217ac3092c810bc6184835a85bb0c24b0e42d986124ab2164c3090af107de18481f685870c244a542bf861245aa12dc30904b50aee1848f4085430c247c6429186123c520ffc30903fd0a1e1848ec2812f0c2404b428186123f12128c3091b3d09161848f1a84270c247bb421186123f1a103c3091cc508161848ed083fb0c2477641fb861237d20fcc309060d07ce18482fe83d70c2481041e986123e3a0f2c3091ff507861848e3283a70c2481341cb9c323ed20b6c74102d907262d281a121f106b6a5e830c82d3020c0b441ab8612080404b8053012a4b120d2c309034906a61848f4d1f92066c7ad41a585023d720c8c3091c6100f6184803c830f0c244fd418380ee01d457d417f84aa092a0bdc3cd095d05be085823505e905b62a9856d027615f20acc3091e31055e18493e882a7054c827904d0d0e3f8a0a9d52f1fca1a143458fe882a34d840f083228203134c9b5409180fe04040484147828e3d7a0a7ce3520520f54816414986123c5a0a3cf9103363f3209fcacd15da4ea4507412589e204341a188912cb5048e19a82be822b137c7ef41138eaa0712074c339259e3302073c1f718ea0802057c06b00d25bdc87740a182e205d404b409f8c4e09d204ec2d908ad02460a7815328920822047c54721bd022e0a48455086e05a2031c2750eed011e21e804b2b9900ee0a08ec680571aac398402381c21e9c433905c803f3d947a381ad1c1100668b180190046092a00cc5470116007c00c8503028e159c047802b0076011c04b82010dba1bb4197857929da2c3c21882fa8077022c0a3802b012e080404a870524ee4d343a581da8057140c00f8705005609ec39b402b803e170c00c8729011e140c2b390970116008c0a386ef0dba00ac0da91370baa1764a0884590a561ec401d806308e2122408a84528077007c37787290032170c36e81470a06458c0459097011e0a0c01581b508b244dc3a6836f0a5e50442ed83390092008c0fe80850002112404e803b202a44940488e2f254229141648ae88123183c048403b811601248b18023007608fc048403b828e00ec71783611c6500ee011814700760c2c11f8a452aea0b247c4409d9f863ad408c8e26812329146528a9f182e2c6462782c3122100ae2c3874b09ca0e14296818d005607f2047c01f0032008c0a381e3011e0644023800721c5023e00f87050a061cdc13d8d6703c6022c0a38097008e080404a81db241a52d4281856703c6022c0a38097040202548f587050e6e006404780ad050d023e8b180230582))))) (q (q (q (ReplayFast.packedGroup 6 0x13cc16794d287830f0400744478dea40f412487ad088e49f22d4c357013d169e280800e8b47012431d93950d8e42741b586fb101634dc848459ba3e6003a2ccd083001d16562d38757110219022c8c42d256a12ea12ac2770195027e02493950b7647a404f9144827f095409f40e984aa03a22c6c2552d55142e12a850a8a9f09542a7448f84aa123a0e6c255039912de12a84b6828709540a1416584aa0592012c25500490ad612a82b485130954144458984aa1f322c2c255210d15f612a91228af309544ea457784aa32421c6c255071915be12a8cc08adb0954902456584aa499a2b0c25529c1157e12a89b88a9709544da454184aa26b2295c25515cd14a612a88d28a4f09544d8452584aa269a28ec2551749146e12a8ae08a330954614451584aa297a281c255186113d612a8b9889df095461744e584aa30b226fc2551339136e12a8c3a89b3095461c44d384aa2b8a262c25517b1130e12a8a608983095461b44bb84aa2f6a25cc255173912be12a8c3e894f095462144a384aa30f224ec255189d126e12a8c4a89230954622448984aa3142243c255186511de12a8ae888db0954507446784aa2b9222cc25515d5115e12a8aec88a709545f0444984aa2b3221fc25512e510de12a896e886b09545c3443184aa2f5a216c25517b9109e12a8a6888330954532440f84aa299a205c25514710f2612a8a62873f0954525437184aa29aa1aec25517450cde12a8c4c863f095462442f384aa3102163c25517c508b612a8bde841709545cf416784aa059a0eac2830b2d061e2828644800f126400387b081231534048416f87fe003a0afc25505a6292a0a4c31f231504de5a1800e822f512c0074105a6d2003a07ec5ef047e13d403b82d3106e40443ab9226801f03f408b800f024229da007c117020a293407e800f061604dc7f982f309e64dcc2ab8a3b0d8e097453a8117001e03f409b8ff305e6558c436880f020a378452640fd822e03f45394117822e03f40828bed001e057c0a48c71067e0bcc0968539110e26120afc11701fa0524638800f020a2fb400c933718dd052607e8105022e2fb40078149067e04b400c8c6f0d9e2bda0a4c00f05e603f408b85530e8204145f6916d019a2184434906518de319c47a80ff04921bd48d087da822f045c0a4800f06060bca0a4c10512ee052419b8bf08293041c08b82f309e60414007956310ca46f46de8ace822f0064055855b020a15bc7f9822d003202ac007903f022e131499b8c58822f003c7f9822d017e057c3e287a706e22bea082c00f02920414205816f022e29d20b7c14905e6003c082857702de060e105956282df003c205811718e50416007814905e603f4539810518ae055e105905c829303f4007814914e600649728c6e8293055c00c814882af15dc007815714ee02f40c1860682af003c1698ff323fa04da0a4c0ab001e29d462c8ff3241a041c1168e43068a2ebc97c823324a60b1c25d87a10f6648e406e80ef0146023a08bc149001d03f600780fd073e0bca07ec25506ba003c16283c9030e03f400c8117067229d438084f91a2e42740b788090d8e093c8de81d50511045e00c835d001e0b1408b818702ae093c53a870102dd045e08b818714990e7e1ae833ba0be21b44078948858f0b14007424b84aa4a9208bc00f06ba0cec171818701fa045c17982c714ea092c53b8539073d045e0078187047e0d7419d801914ea13e408b8f3f100e1b1c3b09395284629dcafb8a6e86bb03f451d8187801e061c17982f5a0be082e4308207819a0c4a0c3c00f25ca006400780fd16be2eba07ec0fd05ea081a07ec207001e0b4c07e8187224e202441791bd1a2228420c3c00f0616061a103c207041603f41798539001e416c436880f241a578c526420b803229d2103c00f01fa081c00c920d17de08d41a3420781fa003c1798207041648341ae43c9847e003a1aec00f068a0bcc25a8be928f24192105c33f1759081e17980fd001e48345f78235120d03f6007820b01fa0bcc1ae886914ea0c0c103435d841603f4179800f241a0b4c17a8c53149903f63a08711241e483419c95af0cd6154c194863b0032003c07e8a75047e0b4c3cb8aac81fb4e5400c874105ea2fbc07e812d045a1fc41998c5885eb4b94007420b94ee003c105801925ca31ca105c00f05e629dc083905f10c203348a9920d17e1081e9068bee82db0c2c25c40d781ae081a002c6e9154e001207ec5530dd227241948381082e0d72007c255001e0bcc07e8a5d02da306c29b966912b105b600782f3020a03f612a8a5d17aa003c17980fd2752309a07ec25517aa297400782f3230603344309065183e03f49ed8c24801f006412a816d183629740078c2482db095420c841108ea29740838547133202f40b69183200a056cacd8bd5172e049c19c874d27a2130433e867f22b659720b6c25502da309c00c8c2509f2106423a854713321f043e185ff010634c420782f5183e13ec8a68b97082203fc10582c3065e0f2217ac53d0da20bd20b6c419082211d4a4988a102da134442a441984aa0274613825514ba08b420c8bd50032309405f8ddd15bd106612a8019184a08b452e80ab18460c840778671118621141bd80ff183d0526906857705e610642138a7717920522213c3430a2a2f24116441994761d3438289971b4e) (q (ReplayFast.packedGroup 6 0xf4602283b287771b4424987011c3a4bac275889d00de0f441cb835507760ff223bc82f237a34421b0c3610672168c009446b8156004a10dc17f04350f8e22083e309c510b60bf8040880303849cd823d098a0bf6009840f05f90f2e0b383a6875f0f54108439b8212004a1c5c12100250a5614a8329068708b4ab1429586860ca414a868302160b141c5829918310e2e19484b50d650d0e090829506510cde041802e866719ac35a432995ae10b416791fd14a9047e404880b237a1e9c08d811f01c10a26167834112d6062c6c7828885fb11bc1e083fa85e7092452942b78786453214ac33b00250a26162810b00ea08e43da424f801e54d41fe422d90da203c4b5411f814616e2061c3c108d5004e12780c3002621840669183200a0e6c1164013823e0ebc009824f2ac61272127c295049e004c1448c17023e0ebc06182b723050a56061824f00260a2460b811f075e57f465742898736093c08f83af0186004ca6683ca849f047c1d781830185047e06182f3023e29141a1801900260ca417e8401195e305c27c96e301de0d0c086870122da1f0c3fa8295049e20bc70e86c705110ca619982f38652047c5228019066e004c24e80c3069a1f1c1799005045a1f0c8de8f2301de0c82179c5430e0253143e1882f237a0e2c2d391f727960bca194c0190ab6163208fc01906520cdc08f82d508ed047e194811f241a08b208fc0c300320ca419b810709f2004c24e855b0e7e151c2c684fd09b2484428887c10f86169c23f91bd0ad2047c0778083050a0ddc1d282f289fb00642ad858d0a8e004c24e873f018604b419b84f908ea104405e9183069622243e080832dc601dc22680ef074a089414282f289df1cfc3e543298032004c17e8caf05a60ca2270c53f10810d9619e8364811704ec04544cd8bb611b21e5c343079506ae90681aa8103020400444b7a41a138221ec04b087912361eb878a879b0f34246447b879a141a1d8c3cd07610ede1e683b687670f341d94403879a185a007c403001d0fee1fd800e87fb0ff400743ad875a003a237c47b001d0fae1f5800e87db0fb400743a5874a003a1d4c3a9001d0f861f0800e881f183400743f78c0a003a1f8c3f1001d0fd61fb800e87d30fa400743ef87ea003a1e2c3ef001d0f0e27e800e872b0f1400743878786003a1c0c505001d0dfe03b910285fb0bf4199d20d00321004194d1fd01850bf6061801905fa4b9460a42fdaaa6030a15bc0cd10c212d44c140c381860ca452b40c386660bf41d7840f0186291400c8a9d0e02004c54f84010a8e0d9c89a82b7001e20248368a908653103c17e83af00322a74061832914890cce0098a9f081e0bf41d78019153a030c522830b05310bf60098a9f0a72103c1ca80c380262a7c17e88e50186003c388833315220e1c53f853f081e006454e82d3241a508c52b86c722fe0dfc45c4333881e0bf400c8a9d00262a7c9068a570fa201d450d40c387021c440618a9106660bf21c0c013153e103c185920d14ad0cce1e687e700ee078217ec013153e103c0b3920d048e0c2c52b40c380ee103c0098a9f241a295c3e88a9d0032278c1d7401381861504199809f0672004c49f87c5107e15042a281b90cd60124206809d09de0bf405e832f285a1362199c0c310d21d0419984b685fb1b849ca40e780ea01ea061cba10d8e1b8437986e901860ebc07392e50025039e02484170a8a02743a0801313fe322c0dc8275065e326c85681070e19030e3a09643013a004c07389ff1916154c0dc832f0186326a073c22709e24a04432886d105e203cac18a45241a56bc0b2866b29f6039c48d832e81cf156c284861880270bf41d7846f14fe14dc2808a9100262a74278874109320e0452b8553081e4a04169886d101e182430f836b0456133422380ff02765594073461f867a103a304c5010dea2a42237c50108de2a42280c869153a103c1c082fd075e295c83282d310da0dfe4078dda85fb4bdc54888e50aa606e43358049082e103431d809d14fe006454e93950e82103c370837f065e44dc2ef8a8901821b6c204942d001e20ec4218501105617fc91682fd261a57ca1c0d651153a4834522840f06530b8c14c41b987020ca20cfc6091c81007e00f819f03721baa057c0af03291216242800e8c371b1c9ca447f88fe003a30cc48b18ee032c64d96b1017a39f2309ce67293e3a62308c1110002096a307c26d0bf5100652282c5059a0cda1ffc3ff001e1004710460b887658ea304d04107aa40da21ec43d21b115c68268e4707aa40e223cc479001d0d7e05f884d265215c4421835f245a3d42303cebf1bd6035473746039bfe39fc77d45fd90f6109a26ec0a30449051e0a384dd1e950f4e1e98e008bf704cc0fc42f985f20a2a0a7c14f02dd17de4f2800e8bb7287c1858a0c8207040c7f044819bce3a741ea8ea288033f4c1ea8fd883f707f40fd81bf02b10846200800e832312040074101a63a003a043c051219222143fb810109fa03fc043825a81af064406b821088e307ec6f683071bf637fc6fe86210d161652150c2010b76174a020c22512aa01047b4968c83670cbc23840858a0202120d4c1a903660a822ecc5210a5e0e9a184c3ff0612003a2e9c2011cc207da2e1d545001d16e607785968b6f03ec01f82248b5f1cf4366814a8b5b538c0a545ab820e) (ReplayFast.packedGroup 6 0x1cc03a81671bee010421181ef1bf9038e0308329013a10c427994770892008403d843505b601cc436922d10c617fc29b807501c60e040b3839f16de100407784dc822f112403a8e41004201ec21a870926ba0e0408b8d1f024311042db807c822f01840b3409d813a03ee0308328813b156c279844900ea02749ae8f7110ca21b4433926f245a223c08b8b33045e131413b801302fe03ec71041178166244c12a801281f71a0c11e85f307ba0f348ae8694813b112403d84350042027448980c1897e004a04ec0b30b32153a049c51f071101ee010807b00320a5203dc02100f60064194407ba0be21948de96dd089101ce01084b50976156c1cb88850b2221dc26a406180320086010807325ca018451b8021052a01ec03088cf0b52296a03dc02100e60b4c03d8093052a1c040558ff301fa293c528951900ee294c97586c70ae9024e0308a3680f7018451b807305e6004c0398021052a08fca2a85a70a8e01ec529914d022e430ca79883111663f9c527407b89f20c6a039ca59004201845af8b9280c301cc52c810700c22fec4c8871101260ca404e801300f630643a080492b5e103420b93e3077e300a04ec07314b200841a2806117f63fcc07e85731805024e0398a59004201840ab8bfa80e700849728021012601cc009812114b60ca422780fb00c2293c04e812914a2059c11980c1043e0892094c3c108de46b207dc51f0a5a0f2a04ec0730026048452d8093065214e42588a0c812701cc009806100424b945278ff314a203f496b883d23ca2832039c0730126483c19c802105a613e411a85a28127008427c832900c2024c527947710ce223c039874105a608d48fd80e90cd658845064093a5ca0082039c02100f60b4c27c806117fa296c075947710da203cb0c406180e60ca4055809d002601ec60c8073065202ac009809d00420b4c03091fd14b501ce01084f300e601eca2f801310c20334049831314b1024e01080fb03224b94227813480e701cc82f8865237a020c2ad8167044a03bc04980d11ca9024e01084f3012503ee2ad8167004213cc03b8f7110ca46f4041822501de024e08d811d05a6041c52c40738ab6059c82f808310ca46f44178861019a00842a8822502aa03bc093954f14b20bc452d402188a601cc163812100260084051808308620e7c075905f10da48b4850402180e60b1c229839f004203ac04e8430804323d40108225024e03bc04984470975024e083812100261d042a9906510e6218443386c7019a223c96a9173041e056a039c39f08a601cc03d801301f60ca4aea88630bfe218406688f509b2024c335867b0a121312049c10701260e9c29080e91565024e093852f23620ce4967407388a610d4166870109f2024c0098073236a04a416385530e82057c25d83c30e35057e1668701236a04a4163810b09f210dc83285350f7a21844318865168220ac41792631c3a17b42f586c70d9612942399195086218ec18e4073886a024c229815f0652169c22982cd073e15640758431013a11fc16383bb00e6045c25d415f8026515421a409388a6057c049832882bf114c0af8121058e0b3408585392825057e09082c701fa0ca4094d3d90252153425d40fd8a8e03f2094c4f928be4f6443282b7097503f6242859a81f7156c049c0ab073e03ac218407b825203f403d8183065101ee07e8061025201ec9728bfa80f701ec0af85a701fa156c075863f0a8e15a423c8723180501ee094823f02be169c07e855b01d6018404980ff01f62ac41a280bd180601ec1e0847900de093a0afc0fd0252156c075853f0c7e041c0af809301de472c10387b282bf140427e82de81fb04a452c80fd087e2832030c1290d06154403088cf14b2057c07e823f03e2020c17982c30b2e14b4097821b0bde01dc34b849d1125086e2a885a708fe113410d83a9004d0bce0af82f283e308fc52c8167089e3bf479a81f10449018609483df25ca0dcc11f806086e70ca4275833480c31544083899108ee01dc2898c0308ea37e4041806106e511de2d3847f0ad103f631f812901fa4b94527444f85a60bce077920701fe294a07ec08302520b4c07e92e5044a03bc90382f281fb04a404182d30c760f7c0b38d3114a203f423f83e5089e0d8c1d280ef240e294a21fc23f08ee17c434e4093825208fc0b383df17f618fc28292b30d2e10fc33585e915620d1405e8c03012601ec23c83c10f2a01bc00745058252081c445443f87be2fec29f863f025208fc959866b087e0bec280c0a3068a0584850443f81d247f405e811900f50f7e0b38551020e04a411f83df00ee3c242898c0308ea10440418931089a16f421f836309fb049c1a28162887f11d402788a1076d0f7e2a8837b8b4e11fc2b34377865e11a210dc711002a04441ca84e3000e086a094c75308a60e7c08384fd065203ac218807306ee169c0948585193a11221bbc4f900ee17bc28884c508ea020c1bb839707be49349db4129874a53ca039c0ef01fe041c2298437087e1d4c25d85850a7a0dec5018845228e01dc0398071019a22cc0948107250e056c26280b30782425227ec45309f20e7c3a9853911ea4a0443185ff09b213ac1d385210aa215340b28431097616142d644eb824e14bc0b291b089b303bc1bd80ff097512fe1c0840f05b64b42061c411018512768878829097d))) (q (ReplayFast.packedGroup 6 0x24c2a1847f0156004c0bc823d00ea021c069805d07ca0fe4228836308260a0c136837d0e6a1c0c1fb81b480bb020c2e28051013203ec2a180350042001c0b881e703de110c1be805d1c2a094c06b82eb00ce386c136825a80bb0144003807d00ba0f8a069c013018603d2043c075047a0b542f884f901a6132c04340f580ea08f4213882509b5030e061841107823da41bb8199001d034e03a823d05aa17c408991408127020c2a1847f01ea03dc0b88075059e38bc03e8f690882034c0f7809281ef02ac009823f0042287c9dc8019163503d60558013047e11fc010830b01ea043c07b836d06d20cfc00c82d31439043e1a38a1681ef201c3b085ff06161cfc041853d0ebe18ec1f2836301de13b425440f586160b3c423409b813202ac2e28051076e026c25a84028137171402883b701361bbc37a8099006a00849ae80a901ea01dc0558013046e388a07ac0ab00264d742f985ef1636116403b830b03c102a6055817e8137171402883b728460266041809903de00942e280510fee026c1f2809d82ce055204dc5c500a203fc1db80f48133020c0b38040812711442098274810f07142a4872080d7032c052403580d600d43a680510b8a001c04187f7026602a4298842f0196094a035c74d03ba183c19040358e9a4d741f6803503da07bc0ee83e503f209b41904035a6ba0fb4028807d000e0f141f880350e9a001c1908133281e10cc3ba809c80cb09ec13c91a480bf05fc0eb404d890a004a021ce9301aa38ba01bc173006e01ac268808700be094c0329483008603dc5a6804d0412026c2cb82fb06de15b2026c04d29be024c2344043810e094c02f80370086021c02f83170b7e094c0b9862905f61b0c04d81b4810f00dc00183ff046e1adc009406b830a0264001809d006e5344a5a809d010e01ac03483ff02e608dc009810f0b1e138a087c2b3055e03da043c17305a2043c8d4403782e6014400385c50fee00dc0018083013a221401785e101fe559437183c3036a003c846806b041100de2e2800700a205cc129809900ca520c04380fb030e082401b847b02b1026602f83170b7e094c0328173026a01443fb825b01fe0edc04c8b4c826b017c12983ff02de072c09a85d705f6056c021d10102de072c184814f04c6010a0adc0f70bf63bfc2b294b3056235aa09ac309290609e413680f7169a52cc1c885e30562352c8cf85fb00420bac43c40f783e604d4010409b8bc217940b9806501ee026c23480ca82b302740b7888502120ab4009405f82b2094c02f818f2952079c04e4159a9060a9c41c809c82430084039c327024201ca09ac16f029e0c2417382e51c323e7a094c19f02dd048609087ae822f05dc0ba82dd00420c9c08b812185ce0b947d1411782ee05d416e80210f5e0c9a07dc5a709f60eda07ac19102fd039613f802081c711e479340bb9fe6004a036c39500d902e62d881ce814b03a42b6861281330e1c007409582a61abc009408d8d463c9a021c2e7004100d61ca8441001d009e793802726fa3802019c4412d89009e0218033011a06c404c8ebd014a0aec02f8173012e080404a8027093e063c01a40a5822e02340d8803301323af4021932b011a00cc04c8ebd017201ea04cc1a703363b12046c0430176023404c81e700f63bfc0714099811a02ec021809908961784b70948300f65344a568dcc8133023405d804301320104a68932b00f5026604680bb0066010c0fd80a5062e373404c95d6814b534413d8471037e3ca47968f0302423b92046c043006602ec072827b014a023407a81a71d9a3b54345812101f63b22090c2eb0c42165207aced30082534407a40e584f602940468279061e079c07281a701eb080c77240e59d9a3b2435d80e505d6095c3f487fd04720c3205dc2670085029676b81a71e59023610281a702b100ce0218ef50176180476581a11d7e09ec77d80fb1db604840018e5304f2099c0468ead1dd20d6c072803322121fbc3ce878d014a03d420e84a126fe0b82090c1a11d7e03ec76d827b1df616840fe8ef70c421d5c1338ee906b61aec2ca83110be2226205dcd19008602e405d829f00f603ec0d8805f031e00d408bd3f5008100d61008035013903eea688040817702e40fe8043295652d4a5981b11b9a3be400194d104f63bdc225835b1df618742ca40b980860a7413394ab0361010e05c80431dea3bac0e080bb1bdd02e605c83ab1e16069c76740b99dea02e477540bb81763b02021cec101f606f41208043034e52dc76740fb9d823c2c0dd81a31bf602ec76940e3800602ec6e6409d84d21ac4009407b864601ce0f9802080c3103c0094021804201d4506806106520bd403940218042006403d807300420ca4279809d00260cac56e945f10c203341898a0c813b01cc11f832920be21b491680e1014621948de84f300f6059c5068225020e487a03dc0fb0ab6008425a8073059e059c03d82db013a0ed43ae407b80f62e343478a36813b0b3c38482db0eba346c090407380f6008421a844900ea02742188061065213cca3b886d245a045c07184bb00e64d740ec83f507023694363887301de059c1cf822501461002071c4b5004101ce04e843100c20ca4224807500e6028c0714073813a10c40308329089201d403980e3845e008a039c0e300c20ca404e84310892008403d843505b6) (q (ReplayFast.packedGroup 6 0x1a63a6802080cf1aac00940658d061a02031c4050025017e352801280bb04cc010405b84b20082029c2e306ad0146028847f26ba014a02bc05b0e725b12029c05108ea032c02880ab00bd01460b3842d002e04240b38300809f3f5c71383d51fc5012e2368bad0a55011e0d281e8808b1754954403d8b4e0ff2017c5392cd604fa014c0210696133200fc1f30241006e8a2874100c602242b64017805e002c242801308f20fac1f680cb002e007c24c8dc500a236fc21e86850036372200fc017003e002c0178485000e00a41ab817f035500a60058007005e11fc24284790a8e007c00b8b0f02fe025a00bc02f001611e400b80cb0a8e121423f83ed07d200a401e805e803f00bc0058479002e032c2a3848508fe0fac1f683e9000e007c2de8029007a184c0eb80450ade1c448f49418808b0544099862a807b0ee40a0813b0116430c3b28da2805312641dc8050803f4a342a38013003e00a401dc13306a100a60bf8052803f019483f95c30add007628a8ab10985005e01783e9229e002e01783e107d2002c24c83ad172212d4006801704d601141d082a3022e029c0914017801600bc1f483e1075a03fc2a68499000e1e7c40181670122005c08882ab0e220af2006c1670491002e0b3800b087a16742c080a70096011c00f802f07c20fa4003800d1e6a3b1c6938f39048e05f43ab87cf10020c4417181db1dce0b9c79082ab06ad0036025801c8017011c0038201001a002c0bf400d800e011c100804b003e00bc1f583e107da0fa42bf803d0d0611bc01d86a30052032c027837900a200340ca90fd008a064c03482af0579012e2e0843d001600f600380470095007601d817f0076011c01783eb07da001c00e820109160a2c00981411fda11940a9403b808e007c01783eb07da001c237800b019616042ce85c1051600f402b803b009d015e145805d00ae1a8c0be87d302ce21644098f3680bb0de40a08f3480af08040a08fec807b00a410082c902820b8c01e86030c0e43c43e7880106221d5c79440298d061a8c7b281eb1e3e413472290bb209d00360068e591cda088c727400d884249a47cc400b805e11bc0c88683008e007c1f583ed000e10f486c82010016003401486a30192019c02792310fa621642e780570b4a17e42e4905480af167c2fc88130b8e06547cc404f9d0638240688e56809705fc1004047805e012c23783ed008e0ee4305800b001a031402f4047808e00bc025846f02fd011e01783ad0932012c2378013087616f41f683e9000e013c9fa854d00ae118c023805d0a4604bc07c90d324a21d94861405d846e3e747c282171fd1015e2a684991fda04ec55590d2809f00bc025846f087616f41f6800703ae0d4c8bd85d2809700bc1f6843b09161aa406581671fd9011ea1790710d36025a00fc02f07d60fb4003801f000e00bc1f483ed07c20fac0ce80451b7e15ec6664045854a43ba017c011010e01ac02380450a9a00bc09980ff07950116003805507621014100402f808e021c003802f0096160420282c8805f011c0358087000e080405b85bd082a00bc02294dd03ad011e03580870d521a8c04d804f0a9a011c2e0817b095a012c01782fb10ae002c006807a809f001c02a805d03fd011e04d808700221aa40358007008e07fc02b802f009e009202bc54d0b02076c0b3807e808f021c9ae854d0136008400880990d46001c023804b00e6160c2ce80ff02ce0e9c2ec826101d20a3c40f8f6120663e4c02b8e368137021c351907f0133021c354806b000e02642a6805507660ec40ff800d009e16042e082f903b50266008808700d61a8c049809900aa059c15c40998b2e013c07f83b280d7021c008800708720074351806a812714bc099856c80d7020c13b809d0a5e04cc9ae806a810f0044003844502fe0072028cce7199a03446804011800e151c02885bd0876012c01783b1001a0044027918905f63ffc05b803100f23ec42b6877a80f301e433f81b880cf39a475180d11c8901462a380510b8205ec025918900a205ec2e0804b0a8e165c09882fb0bae001c0ff8e3b01d215b40ed858700ce002c022807b818a0292033c5c1076e00bc05580130dde380c032d03120661a14817404b80960cda028c007284601540ff80510a8e019409981d10e9a11f41db83b30afe10bc05584750d020e3a032c1ff015201761d983b1001a529202ac04b01060eca028c007003a0804025802f07661704a11404381aa391201ac46f0025001e01a8181006a22142e28051005e0f0c00387f700ba01ec02a917d08f212141f0856b01fe2e44371826f12da010c0bf80cb03ad010e0438171000607b409d809500ca138c03386110085021e0b8825b03da029c0768001018e010e24780431f8501ee02e85c500a21fdc01a8885005e0f0c2b34065a11a17740da405d806a22142e28051005e0f0c5c8826f000e05c40b382490122547ca6881ed004201ec793917d00ba1594033405d86b60c1c06a803d1ce20bac73a40358132150c2e2805101f600d403283b706f500d604c809b006a020c23f83d70a8612341f281d507cd00d604c809b08fe04dc1d285c500a203ec05580350042001c0b883970106024c02e846708ae11b4276873f025a0064061845909a60a143e0928680bb0e5c0b88051006a008404c809b074a020c00385c501f6) (ReplayFast.packedGroup 6 0x44011935d1c82002c71e83990f5a03a4248805f052d03a603b935d1c8a39241c580230f5a08842b085f5094d03060228023011a0e2c01981370a0612c428d408d8022059c793803500b25792030c02306e248442514059804615e2026c705070201843974027870201846d24023871600440b380450022009c00680a3018208e403a84b500b2013405485d924060c2c046849701d2008c2d58a82818301640138011018202a41858b150606287a060c01102cd013607f8026808f005c4a683c32a0d009e02280f709e6089c9408865237a011c013804d1492041c6de80b4809b011407b8227004e01340608b1b059e01d42ae8aa08183004406040f7808e009c0268011179a32b4060c0c10177059c5b84047804e011c00882891629011e02284f3044e08b49404027809a009c14480470176004458940bb8686009a023c0270686011401382890c5e0044023823302ce3bf2023c011122a1c14115811101ee0c2c6d983670d8e0e043974027808a18bc0268011017602d41678075004e2f2c2ae8a46804f011405d80b500ea0b3c31781250e0a009c07b8111061607840f2935d29560e0475480468223004408881670119009e03a801102ce009a092c0b500ea0b3c00889630aba232a05dc19500b300440b38246809b057402c818f0e2602ec02683a3016901360ae80590e26063c05d804d05321c041698011121e2c22026c18f0e2600440268a4280b30114389815d031e02ec582804509f20644113928110ca20bc431882b10c24894066818f02d60b4c0088167030e08940518059210a04945e38a49094a4c1c26393d4824b0b4c0c7818710ca20bc43080cd1c3a1294a028a9481770e840b94059817600440b38f27006a063c5468059024a2efa05dc04509f2089c9408865105e063c16980bb25f63c9202cc04509f2089c9408865237a20bc43185ff10c215540c78c95177e124c36994731a060d5402c91f0832301143898011092d063e022818f02d600443538227008a13e400886a7250221840668167044a028c03d916d15061b040c8418f82ba063c03d86d100224b9427c830b0fa2155c37e418f8022059c9729229142d05ae077816b031e01d4169920725ca285a0b5c04501de0b4c27c801102ce1a9c113892f250205ac03b8861150648947028f27099200d4546848324b1061e02280110d4e089c5a0816b14910576022806f05a6057407781870e26004424b818f85a603bc0c7415d808a01bc16987130022059c11280a302ba125c113855d150606460118239143d0576022801102ce0894051806f05a64b940ae956310ca20bc8de908109964f2c16580230472285a0aec04500224b94037871302ba1f44631807b1485063e02287130022061c903815c830f0114113892e83073ad43f68fba817701dc8de83d907262cac08d406789ae33346d883af1b7d015e03d8341148d0136022801108b900ce02285390a6e121a009c067002e4d741e940118066004405d801300ee390402b918c8067011400880bb006629e400980771142390454283d12b0100ce2a38011258602ec01984db031e004a019c0450176156c07592e50a3100460c38183009a151c05d807703220e2c00c8a8d1516004403d87110fa20c2c542825103c213ec45d8032802302ec0c3819100322a2c1c58a8d009a01dc51f8c6300222a120c8c183009a063e03b8345017a09320c3c045030601340c3818f00ee0e2c00c8a831502064416587d118c601ec51e4191802201320c7c04d0022013403b8187017606440c7838b152a120c22d418f831e060c0cac30b00f50646026935d03c1063e0268019030e0e2c0c78a47149200442748a40802303fc008418f809a060c1c992df0f65061e026818306be01140c18019009a4ca428882cf1605060e022804d0176060c28a85190a22006428141838176156c0c184c301d6006426d4183809a4b5c02688430f9248b40c380772422060a0c3c83d24de01341de84f700ee1afcb0b8c350791060e753939b01de028c047401189f6151c00884b2830303ac1b8417f82f210620bec4c311ea136a0bcc04502f213920bdc38105f905e6075831e8107250c1b8404b8096115a022c1790736020c02283e508d6059c19a4179808a092c11b8fde819f01a402e80cf03c505ce16780751c5d01462d383fa808b020c028403b8d060112017c2e3005d00a61718028804300ec01040fd8d061112018c6830061004e07e801282e31a0c245416f85c616a2046c08d002505962fd802082bf1a0c150415b8d06174a0acc2e30a1d03a617180e8805700ac009408f811e00820aac3750041054e341859282a31a0c954414f897a0082067c0cf0041050e341814282830b8c0b240898112008209fc2e3056904de12e8012826b1a0c82c41338d0631f2098cee1002504be3418da282470cc4010412185c615ba089c2e304e504464cb8020821f0b8ca4441098d06434a07dd4ed004103e634196ae81ef0d6400940f5a6be0082076c32b0025035e93b802081ab4d8401040d386920082064d5db0041031e3418d84818b1a0ca0c40c380421a0c31540b78d064f92055c683255502a6a8f8020814b4384010409da59a008204dd2010041026635e802081230afc010408b85ee004a043c2e3109101fe171886a80f748340104073a0fe0082035c7470041)))) (q (q (ReplayFast.packedGroup 6 0x28608b809e808b072c710403b82e2005c1e085f68027154c16b81b90c7619ac031400d802607bc006401380260034076803b10d203da01dc1c10099004e00c803b001a00ac2a382c500260284059809f09f20d8201dc00d003200ec80680f080770b142a38049081a043401593670c7600ac067866b00c626ac445400d801a00ec434812301da01ec181801280770064006400b8076002a017c02f001500860228020803b002c022801c822b045400541f9a58e002a0f9d69f001503f602280fd001500c60058045006105c6005804502e107c61c1800a83df0cec005415f801601140af41eb8b5e002a0adc00b008a056a0f4c365001507963a8800a82a7054c005415182a2002a0a5c14b0015050e0058045028506be0d7800a83c70c9400541e18c2a002a0eec21d0015076e5a5800a83b32cc400541d79226002a0ead66b0015074632c800a8397092c00541c5808a15f40054135826a002a099c0450266002a097c00b008a04ba0e0d00b001506fe67a800a8213002c0228108837b581c00541bb9c96002a0b1c163001506d6b5e800a81f3011407c800a8367011420d41b1a74e002a0d5d0a10015031e0058045018d069e86b800a834b1c8c00541a3a48e002a062c00b008a03120cfc0452b95030e02280c30015067602282d8816f011405b800a8337002c0228fb883332ac40054195aa52002a0c8d54b001502ae055800a831f4acc0054187931a002a0bdcf6d001505ce0058045292d05aea2a800a82bb32740054155a77e002a09bd09f001504c6022908e825717c400541258476002a091c04517710476345800a823718fc0054111808a43b4005410b808a146a07bc045190d03ce022851881e3011464740ed808a3222074c0451479036602282ca8183011428a40b3808a2a02054c04514f9028602288d8813701145db4099808a140a048c04509e902360228bb2811701142724071808a137a032c0650015018e349800a80c317bc0054059808a121a026c04515fd011e338800a806b08c4005402b846a002a013c2370015008e34b800a80270114541400d808a008c0068bb700f601146478a8125ee0b2c5da8b02801b002c0228023047e009c009800d1505004e00584f905a608fc0094027808a4b9451e4023808a008c5dc8bb3176e13cc2b18167147a21948de802a8047002c022802305a6009c6448aaf067a01ea013c00b00460b4c0138aaf06720cf404c402b85a657f44df80ef0135009e02292e514f9008e0228c8709e6158c43080cd06262a02009d20f0672168a008c34700f500369dc807a8017008c008816700161b1c013802b09e6013415c852d001a028c29c945f10c61d8439f875b0c761b8c37b886d245a3c9c00b80472a0e00d426880770026036405080b303650136011801102ce02a2011c045004e00440b3800b0d8e008c026851507923a6c793803500b2008c02683c9004e00440b3800b0d8e21cc0778225014613cc015945f10da48b4182846c809b009c279802b28be21840669183004e13cc015945f10c203345ff8069008a009c279804d0596008c0aa96f100b612e2026c045004e13cc015945f10ca46f4008816700161b1c011887301de17640aa805b009a13d4b6e851a809b009c00586c70022059c43980ef0bb20554135822501463a6c79380350196016467881191ced00ae0088167004e002c3638023009a4174015886110ca21b479380cd244a48b41c5854b0abe0dc4248887309aa03c474d80ef01e60e7401a822509460184051967127364a1c28483c7260e3dfc064833900e204ac30e85d1098e024424a911e809b0114011838b090d00ae0268027004600ac041807a80bf0f0ca79404d804e4174432882f001612d437a800b0d8e008c2448e1d0a39011e0228011008d009e0118011004e05fa019c0452df5009e0228033004e002c02f86ed009a24ec0bd405f8dde002a019c0450046004427284c100be059c0bf8419006603b4257849b0a9a13bc091405f808a028c01180110982009c03784e500161b1c02f84af0a76059c0bf8419020e4e6c50187a101de494c46185d906720cca02fc0230022002c377817e809b4d740134033808a008c00884e50a76009c037800b0d8e059c20c8225020e5b9a013c045004e008c008852509ca002c25a86ed0dba12bc098808b0a564d341c280750a4214bc23e90d91c7a0e641c385f680571bd40054027804600440bf400b808a00cc0058023002214ac03a802b095e13940b3817f004e4d7417f4033806601349ae804500460044005802b095e13941cc852b00ea0e2c24d829700c60ec471e40338016008c008852b041601d401584af0716126c631831e805703fc0118011001608a40bf400b8716008c019808d00ee002c2a6802b125e22c418a402b801600ac16080ff0519002e015838b011a002c01184f300664a04432805f05820a3407780e880bf011403b802300bd00ae022838b011a002c03b80230066001c3d6802b00bf2a9418a810b018213d2015c04509e6008c1c5803325022194046800b000e1eb407480ef00be01dc72091bd24de218c2ff82c1091e162401580f70b9a0f3c23340f7808a008c2c48077016a12e41cc86b9220606f470f40e9808a01dc8de84f30046401c08e811b02161624060c3990971017e9ae808c80170e2c04680c100ee) (q (ReplayFast.packedGroup 6 0x22dc459883502f6016c212401b801a1024042400b80160074006800b0236019c2ad80eb034a136a005c00d0016019c2ad81810911002e03380490e82103420b801b00ca19ac0a9800b0e1e177c04f833900e2016403e806f00ee01ca02cc00d08120164042c0bf020e4c0202cc00d084e102c106802708be0162039c5a7001d01c6006806700e6012420684170036054c04f833900ca17842ef870f001619ac31d8741272a151c03d80710ace005c018821100de01f42bc81d92496064203ec4c3004e0cb2038c0670a8e133c27d85a702d201c42cb812700fa0144261407d801a1b6c61583c880e7019c8948b470062169a038c27104fa0a4a033c00d00ce00ec24d84c1034a18ec16b4067801a019c82e8861244a07c2033c17102fa3c9a02dc407020901662d3806f001d01368a8800c808b072c0138fde806b00d49ae8044801f003c00b8210807f00340e2811b2d621222012c00d00761222008c00d094e56141e4400d801a0044045905f10ce223c0124011801a004402c855300e2006402481b9007e02648bb85a701e2079201fc00d0182004402c80710032027c04c8339007e11e403b8061036900fe00680710022016404f833900320264060810701e6494c3d9914102150096006801100b201c40138012801b0034008c01102ce00640268025007e02cc03d805b23f900fe026803f00ce01cc03d80e880e713e4012802b1e91019e9728024809b05b40124011804a019c039801101de0894064830b005607f479381ed002e03f414380b905210046012804d0022558c436880f130a01ea026c0250022558c43080cd09fe0c4c0744011804a019c05492e501ee12d406c84ed00fa019c01280a9009a0494008407d804a0234015831880e701cc03ac1cb008101ce2a680d90a42019c012814d00563c9c00b80fd0396480c77881fd05c214cc1858ebf29a209bc0b2406d839607f2033c019004a019c185947f01b21d4c015834701660b4c368884700020912033c01928fe151c06480ef01b2009403d805b240e4feca2880b280b70b4c162809a804b009400c80c1004a026401f810702ba042a028c12d0696058a01fc6c70da2508c06c4025811600fc25a80d920ca218c2ff80510d8e2d8407780250215014601f810b00a2009601a808b096a0364832886d245a01d407080a300490146085808b007e12d406c906510ca46f443185ff09ce14e407784ab00a25b74110809080a312d406c80ef256a419443291bd24de1f5c36a84e70a7217a41bf81cf021600d40eb807503b6088c0e1403f811614e404c81e1021500ee01d803f02ce3c4201fc05b00a200fc1628bcb02da01ea02dc2d300a305fc01fc03f1286014201fc0510076016c033811b0ea60174b58806d1e223c9c79a801700e6153400a803e80e70b54233406d8a7e51f4431811b0ec5019e033805b82ae0146028853f084e06fc03d8a47101a2872028c11b0a7e51f4433888f0086218c3b0846d030e0e8c03d80b4808700d40958022807714fc160804300b600ac028803b28fa13c443681af101e19ac1b5833900e500ee028805b0ea600ac021805d0002046c075803b07b6072c7f5405180b6010c02e82c100a22a6404e96011795014602d802b00860b0408d805100da2a4c832886d101e015c1b5406d80560d148fc405b82361d4c021817f00a2017400082c10a7e01b402d83c9013a59a425c405b8a7e51f4432882f10c6046c0f586d124564f2c0e984e101de1c0405181ad044a3fe447a805b081501b6021817f00cf017429f8427013a017eb34835c80a31d4c02e80010075010e29f804302fe17f43a9804300be05fc000805109e245bc1e4405f82fe1cfc02f86d10295017e250873f0ea60c7c0a584e722de0e32028c53f05822e442a680ff078605fca3e813710c9010e16081e8807703fc01d819d208900fe93a942101fa0f0a019c139028a042200fc3c108f20142000c1cb000216d4019827d04f609ac0af803f00861b8c2a6805f27ea05cc00f801480bf025c01d818d0229010e0008033015500fe00080330156151c13d815f000200cc24c83f3154619a409d8015012e029c0ac807b0741007e049801e807703f400b805e802b16ec05b8499021100060198039039a0e8413e826b04f6005401d810d00ce00040e58081012e05942dd86290221000614781df1c4e3f8c7a980010fc244340c1400183be05d4043809505a200041a7810f00ee01b201dc547044a15aca3f85a7033e0f4a01cc1cb02ce009c77e4015806600e400a8711074100e601996c1010a02dc23d83ef2082411408e81cb1fbd005601c803f04f600cc1d0858b00fa126400a80b7039612dc04b403984f6019a019c6ed0dde09ec39480330072072c0af819f0252010c2a391550276042404a91eb0075041623c8104807300cc392872b04f600e4033c1cb02bd00e601f858a80671bbc13d82db0e5209f439587131a7236fc68a803900ce00cc6d881231552175c3e98e8910b2354c9ae81c8824736fc69c81a12956354a033c067033e175a021c117025100ee0948043003200ea021c04f0ae2120408e8042822f03f401d410d805600d422c810b2d6211b2078c5b30c4e05cc2ea8553043205242f340db812e18ec7ce80a300de3e1410a80db245a2254031c21700c503b63b985cb214a06ca067c02b1f75) (ReplayFast.packedGroup 6 0x64008816b005e0024018807a800f000c3d087a5019a49bc8de8035006600640084003800e009c007806f0006037c3d080cd244a00d4014800a801f00dc00c80270b4e151c2ad80070006005c00f802d0016011c014802b108617a4407800f002a135c19c80310041005e0038011002e00d497f8028806f072c003802702e23f7a000c0cf000100d618980008007000c241403383a20002018c0010006044a017c1bb00010036ac2800c805b03ac006402b832a0032014c191001900969048000804710ac006401f85a6000200ec2c50001005e0018c9e802b0dac000401180062a82005c003151900260018a48800f011423c80388007000400687530236000c01581cb0a8e001c02e8009002e3f6c6b080c280130034000800700ba000c2a381cb0056046c3a9800b1fb6358422a80f90022007c0f982650011004600680010396002c015875302363f6c0018547000e01746b0845501f20ffc06380cb02a23a2c7ee8f7d00f652e2005c00d0002001c00181990056002c0658011002a006403d84ed15160c6c51f40158002072c597401180020034001800b0062169c003805d0a8e06640e5802b0ab6046c3a98fe5025e2a1407580191925002e0068001000e01740018547039600ac08d875308f23f946b3845501f24d740274009800e000400180190056015c03d87bb148d001e0b6800080070004001802b02ce01b2001c167001a0004185803b0e0a035c33580fb0672046c3a9802b031e2254407800700063cd2003c001005659f2001d19d02e500060e58027000221a400680070016020c00380010016000c384873f00220054004905e802b003408d800b000200bc1c0401185b60002004c00d023614dc43188670ec2223c3ad81e32695001e00080070032106409a852b067202f4073400780022c7c0008019004e0034003801d001217a400840098012008c003801d001600540144023800e00740058281002a012a00ec00d0a6e002c43d81c4802b003400385370002000c38481d5070200546ae8fcf018e00740578146802b001c001800d00160ba429b84f328ee020c431876104860002003c00d0002000c384800b027e126c295813502363f3c00e801505b616cc0db8fcc8007000400180190aee002c0038027024206247774003804e3e14001800b000201fca5a8193012e4d3c063401d8b7e031200ac7050029000e0008705000616fc0038015963e0312003c0530015000e0068003000e009c38a40038002000c00a82d70032008c00a8577003a00948328867111e009c00194d100c63e6a012c467031612e2011c00d0236050c0c58456803b12d40004015804e000ca688015000e000416b8019096a00340058f7b1ed63e0469e821305de0bb408d841f0922013424d40158002532ca5580370032045a005c00d0002002c25a801500d2006403d849b095e046c0e58577026a00740208023000e061401294cb032652ac0cb80c7020617da012cf811ef634ec0f3803302ca3acc1378666804700740008019001604d4295807b0aee072c00a815b040215fc2d985bd032606a47bd8fa11e79007600680010032002c09a852b00f615dc0e580150936046c25a84af0e0a02b400e83810046031c0cd81931a76162c01640239ac643bc7c0401d801a0e6402a802701fa3f4a00ac8690001002e00088690016156c07e81891e4d002e0058001070204ca008c0232b0e224a005c18900ea01740c4801d074e1534051800b00220054006905d10c620ac08d84e108521294758401d801a01a40518189001614dc82e886310da20ac91681ab001a028c1b881c503f23484203813c802b0034051905d10da48b40d583708023003482e886d245a06ac1e4400b829e000600680010022002c00a84f111ea51dc436922d003a029405181aa803b003400880150ab600ec00084f1001601ec53d851c802b003400880eb0001002e00580510001002e00a800b00021d040a087868017154c005810102fd005600680110002561400680010076020c0bc4011802a0044000800b003a11e4028807a803b151c005810100ee00d422c401186ba000400e800d00220d74000802502f214dcb344025801a1b1c000800b01c6169c23c9177091200fc29f802526861cfcad94025801a169c005847922ee122429f80010782012409881dd00de00f2008c00d06ba000400580110912009408d8043004e40140ee87c500de223c2e185e9004501260068001011e028c1a68027017a058406e404380020d7400ec07703b900460068001272a05e429b805e800300040088015804a0c7c293802720be219c447801280230034000817f0a6e51f4433888f10ca20bc01d837100221b1c0aa846c8023154c3a092d50c76010c2364001803a142c005805908f2169c00e842700920dc402e8547059a000400a812f00220e346db83ba8003109c166800b00b211e42d3801d009207141b88db520060eec00094230791016600e842700f605ac20540498a52151c0249395037218ec363850b020219ac1668061034500760068427003a13ec2d38011037a069c30d8370803b00342a3800b084e14a400e8049272a45dc20686c708f201e40d38010803b0034213852900160dc40e2853f0e7e00741c6875b116e22cc887882f04be11b200ec00d0a7e541ca3a94230dc60e5c363832f0eb6))) (q (ReplayFast.packedGroup 3 0x103420b800f003a01ec003827500362ef2007c009020e009c00a8025100a201c08f850d0a2e0334415959b01a2008a000c1cb0072000c0078017004e0004008800b02de000c75a829b05523f0c0fa811904de389c06d81f6801f009c008800f0015005e01380110016005c007c1c7001d005e0138080802305dc0ba80808003009c000817702ea02c41ad4001800600e400082712729000601c80270e86002c00082eb001f000c00481b91fbe359c0768f9c8017000c0508038800b000c0028038801300e42a28002800f000c022805d0112154c06a81b9081a105c230867f01a5000e00180bb000601dc00381b10006) (q (ReplayFast.packedGroup 1 0xb0400f801d000a01ec523400380060004044800b0672009c00a880b111e004c0014007801200e4001800d0002022402e806b00160ce407280f50c76) (ReplayFast.packedGroup 0 0x80070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39955 : (runProg 6 (evenMask 217) (s39955,get4 s39955 0) p39955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6355 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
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
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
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
  intro h8 h12 h16 h22 h23 h40 h64 h76 h78 h79 h84 h87 h90 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s39955 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3602,(R Z7754 u40 40),(R u1 Z4 1)⟩,⟨Z1147,Z4712,Z1147,Z1147⟩,⟨Z1887,Z5734,Z1887,Z1887⟩,⟨Z2659,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3814,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u90 Z1351 90),(R Z5289 u79 79),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2087,Z5825,Z2087,Z2087⟩,⟨(R Z2836 u87 87),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4270 u84 84),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1514,(R Z5393 u84 84),Z1514,Z1514⟩,⟨(R u107 Z2273 107),(R (R Z6166 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3009 43),(R Z7345 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4526,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R Z1673 u128 128),(R Z5503 u22 22),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2507 113),(R Z6546 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3317,Z7508,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3652,(R (R Z7790 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u23 Z1166 23),(R (R Z5210 u22 22) u79 79),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1950,Z5756,Z1950,Z1950⟩,⟨(R u49 Z2688 49),(R Z6823 u40 40),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z244,Z3860,Z244,Z244⟩,⟨Z1392,(R Z5310 u79 79),Z1392,Z1392⟩,⟨Z2155,Z5854,Z2155,Z2155⟩,⟨Z2873,(R (R (R Z7162 u40 40) u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u12 Z589 12),(R Z4308 u84 84),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u78 Z1553 78),(R Z5445 u22 22),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2316 109),(R Z6278 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3077 u64 64),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z993,Z4562,Z993,Z993⟩,⟨Z1755,Z5668,Z1755,Z1755⟩,⟨(R u49 Z2524 49),(R (R Z6599 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3392,Z7584,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3686,(R (R (R Z7836 u40 40) u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1242,(R Z5252 u79 79),Z1242,Z1242⟩,⟨Z1984,Z5775,Z1984,Z1984⟩,⟨(R Z2756 u22 22),(R (R (R Z6873 u40 40) u64 64) u128 128),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),(R (R Z4192 u79 79) u84 84),(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨Z1413,(R Z5356 u84 84),Z1413,Z1413⟩,⟨(R u43 Z2216 43),Z5990,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2934 113),(R Z7297 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z708 78),(R Z4352 u22 22),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u23 Z1577 23),(R Z5462 u22 22),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2356 109),Z6362,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u127 (R u109 Z3134 109) 127),Z7402,(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩,⟨⟨Z1009,Z4600,Z1009,Z1009⟩,⟨(R u107 Z1815 107),Z5693,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2556 113),Z6690,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3462,Z7648,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1287 90),(R Z5270 u79 79),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2025,Z5799,Z2025,Z2025⟩,⟨Z2781,Z6997,Z2781,Z2781⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z4234 u79 79),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5374 u84 84),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u107 Z2240 107),Z6082,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u90 Z2979 90),(R Z7323 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z749 u16 16),Z4492,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1636,(R Z5481 u22 22),Z1636,Z1636⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6470 u40 40),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3183,(R (R Z7467 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨Z1125,Z4652,Z1125,Z1125⟩,⟨Z1864,Z5714,Z1864,Z1864⟩,⟨(R u113 Z2614 113),(R Z6742 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3522,Z7678,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R (R Z7762 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u23 Z1152 23),(R (R (R Z5193 u22 22) u79 79) u84 84),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u45 Z1892 45),Z5739,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2666,(R (R Z6792 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨Z194,Z3823,Z194,Z194⟩,⟨(R u90 Z1356 90),(R Z5294 u79 79),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R Z2098 u72 72),Z5830,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2847,(R (R Z7106 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R Z4278 u84 84),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1519,(R Z5403 u84 84),Z1519,Z1519⟩,⟨(R u45 Z2299 45),Z6194,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3035 107),(R Z7354 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z936,Z4534,Z936,Z936⟩,⟨Z1678,Z5654,Z1678,Z1678⟩,⟨(R u113 Z2512 113),Z6558,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3324,Z7522,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z35,Z3658,(R Z7797 u40 40),Z35⟩,⟨(R u23 Z1173 23),(R (R Z5214 u22 22) u79 79),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R Z1966 u40 40),Z5761,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u113 Z2712 113),Z6834,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3864,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1397,(R (R Z5318 u22 22) u84 84),Z1397,Z1397⟩,⟨Z2177,Z5863,Z2177,Z2177⟩,⟨Z2882,(R (R Z7172 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u45 Z631 45),(R Z4324 u22 22),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u90 Z1558 90),(R Z5449 u22 22),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u109 Z2324 109),(R (R (R Z6291 u16 16) u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3093,(R Z7388 u16 16),Z3093,Z3093⟩⟩,⟨⟨Z997,Z4572,Z997,Z997⟩,⟨Z1770,Z5674,Z1770,Z1770⟩,⟨(R u49 Z2528 49),(R Z6630 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3397,Z7601,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,(R (R (R Z7842 u40 40) u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5256 u79 79),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z1989,Z5780,Z1989,Z1989⟩,⟨Z2769,(R (R Z6883 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4196 u22 22) u79 79),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u12 Z1421 12),(R Z5360 u84 84),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u43 Z2223 43),Z6014,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2947,(R Z7307 u16 16),Z2947,Z2947⟩⟩,⟨⟨(R u78 Z712 78),(R Z4358 u22 22),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1584,(R Z5467 u22 22),Z1584,Z1584⟩,⟨(R u109 Z2360 109),(R Z6378 u40 40),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u127 (R u109 Z3143 109) 127),Z7412,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R u23 Z1056 23),Z4610,(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨(R u107 Z1828 107),Z5698,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2576 49),(R (R Z6706 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3467,Z7655,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1336 90),(R Z5274 u79 79),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2043 u111 111),Z5805,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2786,(R (R Z7030 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R u1 Z423 1),(R Z4241 u79 79),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1470,(R Z5378 u84 84),Z1470,Z1470⟩,⟨(R u43 Z2244 43),Z6102,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u90 Z2985 90),(R Z7332 u16 16),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4500,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5485 u22 22),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R Z2483 u111 111),Z6494,(R Z2483 u111 111),(R Z2483 u111 111)⟩,⟨(R Z3206 u128 128),(R (R Z7488 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1130,Z4666,Z1130,Z1130⟩,⟨Z1874,Z5719,Z1874,Z1874⟩,⟨Z2628,(R (R Z6763 u64 64) u128 128),Z2628,Z2628⟩,⟨Z3553,(R (R Z7686 u64 64) u128 128),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R (R Z7768 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u23 Z1158 23),(R (R Z5199 u79 79) u84 84),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u109 Z1918 109),Z5744,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2676 u84 84),Z6801,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u65 Z221 65),Z3830,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1362,(R Z5299 u79 79),Z1362,Z1362⟩,⟨Z2102,Z5839,Z2102,Z2102⟩,⟨(R Z2863 u40 40),(R Z7131 u40 40),(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4292 u84 84),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z5408 u84 84),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2306 45),Z6222,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z4542,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5659,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),Z6574,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3328,Z7541,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3674,(R (R Z7814 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R u23 Z1208 23),(R (R Z5218 u22 22) u79 79),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z1973,Z5765,Z1973,Z1973⟩,⟨(R u113 Z2719 113),(R Z6850 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3875,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1403,(R (R Z5322 u22 22) u84 84),Z1403,Z1403⟩,⟨Z2202,Z5915,Z2202,Z2202⟩,⟨Z2889,(R Z7184 u16 16),Z2889,Z2889⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4332 u22 22),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R Z5454 u22 22),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R (R u109 Z2328 109) u111 111),Z6330,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R Z3100 u128 128),(R Z7392 u16 16),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1001,Z4578,Z1001,Z1001⟩,⟨Z1778,Z5681,Z1778,Z1778⟩,⟨(R u49 Z2532 49),(R (R Z6650 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3418,(R (R Z7611 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R (R Z7848 u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R Z1275 u26 26),(R Z5261 u79 79),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z1993,Z5786,Z1993,Z1993⟩,⟨Z2773,Z6905,Z2773,Z2773⟩⟩,⟨⟨(R u8 Z354 8),(R Z4212 u79 79),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1431,(R Z5365 u84 84),Z1431,Z1431⟩,⟨(R u107 Z2228 107),Z6034,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2958,(R Z7311 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R u78 Z719 78),(R Z4363 u22 22),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u127 Z1602 127),(R Z5471 u22 22),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6394,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u109 Z3151 109),Z7429,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1077,Z4626,Z1077,Z1077⟩,⟨Z1841,Z5703,Z1841,Z1841⟩,⟨(R u49 Z2587 49),(R Z6732 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3495,(R (R Z7666 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3769,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u90 Z1343 90),(R Z5280 u79 79),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R Z2048 u111 111),Z5812,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u23 Z2797 23),(R Z7055 u16 16),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u12 Z463 12),(R Z4246 u79 79),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1477,(R Z5383 u84 84),Z1477,Z1477⟩,⟨(R u43 Z2248 43),Z6130,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2989,(R Z7336 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4514,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1653,(R Z5492 u22 22),Z1653,Z1653⟩,⟨(R u49 Z2491 49),Z6514,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3210 u128 128),Z7494,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z1137,Z4684,Z1137,Z1137⟩,⟨Z1879,Z5723,Z1879,Z1879⟩,⟨Z2646,(R Z6768 u16 16),Z2646,Z2646⟩,⟨Z3561,(R (R Z7704 u64 64) u128 128),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R Z7776 u40 40),(R u65 Z26 65)⟩,⟨(R u23 Z1162 23),(R (R Z5203 u79 79) u84 84),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u109 Z1931 109),Z5750,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2680 u84 84),(R Z6812 u40 40),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3845,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1385,(R Z5304 u79 79),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5845,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2867,(R (R Z7151 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u12 Z579 12),(R Z4296 u84 84),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u78 Z1548 78),(R Z5413 u84 84),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2311 45),(R Z6246 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3073 u64 64),(R Z7365 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z988 u87 87),Z4554,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1742,Z5664,Z1742,Z1742⟩,⟨(R u113 Z2520 113),Z6590,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3372,(R (R Z7565 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,(R (R Z7829 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R u8 Z1218 8),(R Z5248 u79 79),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1980,Z5770,Z1980,Z1980⟩,⟨Z2731,(R Z6863 u40 40),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z305 8),Z3879,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1409,(R Z5352 u84 84),Z1409,Z1409⟩,⟨Z2206,Z5970,Z2206,Z2206⟩,⟨Z2893,(R (R Z7289 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨(R u78 Z698 78),(R Z4348 u22 22),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1572,(R Z5458 u22 22),Z1572,Z1572⟩,⟨(R u45 Z2332 45),(R (R Z6346 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3104 u128 128),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z1005,Z4583,Z1005,Z1005⟩,⟨Z1782,Z5685,Z1782,Z1782⟩,⟨(R u113 Z2552 113),Z6674,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3436,(R (R Z7632 u64 64) u128 128),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3737,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u90 Z1281 90),(R Z5265 u79 79),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z2017 u40 40),Z5793,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2777,(R (R Z6958 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R Z4222 u79 79),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u90 Z1440 90),(R Z5369 u84 84),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2233 107),Z6062,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2973,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u78 Z723 78),Z4476,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1625,(R Z5476 u22 22),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6454,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3177,(R (R Z7452 u64 64) u128 128),Z3177,Z3177⟩⟩,⟨⟨Z1093,Z4636,Z1093,Z1093⟩,⟨(R Z1859 u40 40),Z5710,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u113 Z2604 113),Z6736,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3512,(R Z7673 u40 40),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3799,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u90 Z1347 90),(R Z5285 u79 79),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2080,Z5820,Z2080,Z2080⟩,⟨Z2819,(R Z7059 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R u78 Z492 78),(R Z4265 u84 84),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1503,(R Z5387 u84 84),Z1503,Z1503⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6150,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z2993,(R Z7340 u16 16),Z2993,Z2993⟩⟩,⟨⟨Z883,Z4520,Z883,Z883⟩,⟨Z1659,(R Z5497 u22 22),Z1659,Z1659⟩,⟨(R u49 Z2500 49),(R (R Z6530 u64 64) u128 128),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R (R u127 (R Z3260 u111 111) 127) u128 128),Z7504,(R (R u127 (R Z3260 u111 111) 127) u128 128),(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩⟩,⟨⟨Z1143,Z4700,Z1143,Z1143⟩,⟨Z1883,Z5728,Z1883,Z1883⟩,⟨Z2651,(R (R Z6773 u16 16) u40 40),Z2651,Z2651⟩,⟨Z3581,(R (R Z7732 u64 64) u128 128),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R Z7755 u40 40),(R u1 Z5 1)⟩,⟨(R u23 Z1149 23),Z4714,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1888,Z5735,Z1888,Z1888⟩,⟨Z2660,Z6779,Z2660,Z2660⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3816,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u90 Z1353 90),(R Z5290 u79 79),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2089,Z5826,Z2089,Z2089⟩,⟨Z2840,(R (R Z7081 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z512,(R Z4272 u84 84),Z512,Z512⟩,⟨Z1515,(R Z5394 u84 84),Z1515,Z1515⟩,⟨(R u107 Z2274 107),Z6174,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3028 107),(R Z7348 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u90 Z926 90),Z4527,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R Z1674 u128 128),(R Z5504 u22 22),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2508 113),Z6550,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3321,Z7510,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3653,(R (R Z7793 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u23 Z1167 23),(R (R Z5211 u22 22) u79 79),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1962,Z5757,Z1962,Z1962⟩,⟨(R u49 Z2699 49),Z6824,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨Z1393,(R (R Z5315 u22 22) u84 84),Z1393,Z1393⟩,⟨Z2172,Z5857,Z2172,Z2172⟩,⟨Z2876,(R (R Z7166 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4321 u22 22),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u78 Z1555 78),(R Z5446 u22 22),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u109 Z2317 109),(R Z6282 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3078 u64 64),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z994,Z4564,Z994,Z994⟩,⟨Z1756,Z5669,Z1756,Z1756⟩,⟨(R u49 Z2525 49),Z6618,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3393,(R (R Z7587 u64 64) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3688,(R Z7837 u40 40),(R u65 Z64 65)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u87 87),(R Z5253 u79 79),(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87)⟩,⟨Z1985,Z5776,Z1985,Z1985⟩,⟨(R Z2757 u22 22),Z6876,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z4193 u22 22) u79 79),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1418,(R Z5357 u84 84),Z1418,Z1418⟩,⟨(R u43 Z2217 43),Z5994,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2937 113),(R Z7298 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z709 78),(R Z4354 u22 22),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1578,(R Z5464 u22 22),Z1578,Z1578⟩,⟨(R u109 Z2357 109),Z6366,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3137 109),Z7403,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z1012,Z4602,Z1012,Z1012⟩,⟨(R u107 Z1818 107),Z5694,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2557 113),Z6694,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3463,(R (R Z7651 u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3759,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1306,(R Z5271 u79 79),Z1306,Z1306⟩,⟨Z2026,Z5800,Z2026,Z2026⟩,⟨Z2782,(R Z7003 u40 40),Z2782,Z2782⟩⟩,⟨⟨(R u1 Z411 1),(R Z4236 u79 79),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1466,(R Z5375 u84 84),Z1466,Z1466⟩,⟨(R (R u107 Z2241 107) u111 111),Z6086,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u90 Z2982 90),(R Z7324 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z750,Z4494,Z750,Z750⟩,⟨(R Z1646 u16 16),(R Z5482 u22 22),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6478,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R Z3184 u64 64),(R (R (R Z7478 u40 40) u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z1126,Z4656,Z1126,Z1126⟩,⟨Z1867,Z5715,Z1867,Z1867⟩,⟨(R u113 Z2616 113),Z6743,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3536,(R (R Z7681 u64 64) u128 128),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3617,Z7764,(R u65 Z19 65)⟩,⟨(R u23 Z1154 23),(R (R Z5196 u79 79) u84 84),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u45 Z1898 45),Z5740,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2668,Z6794,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z195 1),Z3826,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1358 90),(R Z5295 u79 79),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R Z2099 u72 72),Z5832,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2853,(R Z7112 u40 40),Z2853,Z2853⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R Z4280 u84 84),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1523,(R Z5404 u84 84),Z1523,Z1523⟩,⟨(R u45 Z2300 45),Z6198,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7357 u16 16),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u23 Z941 23),Z4536,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5655,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2513 113),Z6562,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3325,Z7531,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,Z7798,(R u1 Z36 1)⟩,⟨Z1201,(R (R Z5215 u22 22) u79 79),Z1201,Z1201⟩,⟨(R Z1967 u40 40),Z5762,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u113 Z2713 113),Z6843,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z283,Z3866,Z283,Z283⟩,⟨Z1398,(R (R Z5319 u22 22) u84 84),Z1398,Z1398⟩,⟨Z2178,Z5864,Z2178,Z2178⟩,⟨Z2885,(R Z7174 u16 16),Z2885,Z2885⟩⟩,⟨⟨(R u45 Z633 45),(R Z4326 u22 22),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u78 Z1559 78),(R Z5450 u22 22),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2325 109),Z6294,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3094,(R Z7389 u16 16),Z3094,Z3094⟩⟩,⟨⟨Z998,Z4573,Z998,Z998⟩,⟨Z1771,Z5675,Z1771,Z1771⟩,⟨(R u49 Z2529 49),Z6634,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3399,(R (R Z7604 u64 64) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3712,Z7844,(R u65 Z68 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u87 87),(R Z5258 u79 79),(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,⟨Z1990,Z5781,Z1990,Z1990⟩,⟨Z2770,(R Z6885 u16 16),Z2770,Z2770⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R Z4206 u79 79),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1422,(R Z5361 u84 84),Z1422,Z1422⟩,⟨(R u43 Z2224 43),Z6022,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2949,(R Z7308 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R u78 Z713 78),(R Z4359 u22 22),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u23 Z1586 23),(R Z5468 u22 22),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2361 109),Z6382,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u127 (R u109 Z3145 109) 127),Z7414,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨(R u23 Z1057 23),Z4612,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1833,Z5699,Z1833,Z1833⟩,⟨(R u49 Z2577 49),(R (R Z6710 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3488,(R (R Z7659 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1337 90),(R Z5275 u79 79),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2044 u111 111),Z5808,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2787,(R (R Z7033 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),(R Z4242 u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1471,(R Z5379 u84 84),Z1471,Z1471⟩,⟨(R u43 Z2245 43),Z6110,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2986,(R Z7333 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4504,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5488 u22 22),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2484 u111 111) u128 128),Z6498,(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩,⟨(R Z3207 u128 128),Z7489,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1131,Z4668,Z1131,Z1131⟩,⟨Z1875,Z5720,Z1875,Z1875⟩,⟨Z2633,(R Z6764 u16 16),Z2633,Z2633⟩,⟨Z3557,(R (R Z7687 u64 64) u128 128),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,Z7771,(R u65 Z23 65)⟩,⟨(R u23 Z1159 23),(R (R Z5200 u79 79) u84 84),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u109 Z1924 109),Z5745,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2677 u84 84),(R (R Z6805 u64 64) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z225 65),Z3831,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1371,(R Z5300 u79 79),Z1371,Z1371⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5840,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R Z7136 u64 64) u128 128),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4293 u84 84),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5409 u84 84),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2308 45),Z6226,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3052,(R Z7362 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z4544,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5660,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2517 113),(R Z6578 u40 40),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3335,(R (R Z7545 u64 64) u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3675,(R (R Z7816 u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R u23 (R u8 Z1209 8) 23),(R (R Z5219 u22 22) u79 79),(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨Z1975,Z5766,Z1975,Z1975⟩,⟨(R u113 Z2720 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,Z3876,Z300,Z300⟩,⟨Z1404,(R (R Z5323 u22 22) u84 84),Z1404,Z1404⟩,⟨Z2203,Z5954,Z2203,Z2203⟩,⟨(R Z2890 u128 128),Z7203,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4338 u22 22),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u90 Z1563 90),(R Z5455 u22 22),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨Z2329,Z6334,Z2329,Z2329⟩,⟨(R Z3101 u128 128),(R Z7393 u16 16),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z1002,Z4580,Z1002,Z1002⟩,⟨Z1779,Z5682,Z1779,Z1779⟩,⟨(R u113 Z2549 113),(R Z6658 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3432,(R Z7612 u40 40),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z88,Z3724,Z7849,Z88⟩,⟨(R Z1276 u26 26),(R Z5262 u79 79),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z1994,Z5790,Z1994,Z1994⟩,⟨Z2774,(R Z6920 u16 16),Z2774,Z2774⟩⟩,⟨⟨(R u8 Z356 8),(R Z4214 u79 79),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u12 Z1432 12),(R Z5366 u84 84),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u107 Z2229 107),Z6046,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2960,(R Z7315 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R u78 Z720 78),Z4470,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u127 Z1605 127),(R Z5473 u22 22),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z6398 u64 64) u128 128),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3158,(R (R Z7433 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R Z1089 u87 87),Z4628,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1847,Z5705,Z1847,Z1847⟩,⟨(R u49 Z2588 49),Z6733,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3496,(R Z7667 u40 40),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3773,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u90 Z1344 90),(R Z5281 u79 79),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2076,Z5814,Z2076,Z2076⟩,⟨(R Z2808 u63 63),(R Z7056 u16 16),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u12 Z474 12),(R Z4248 u79 79),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1490,(R Z5384 u84 84),Z1490,Z1490⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6134,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u90 Z2990 90),(R (R Z7337 u16 16) u40 40),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4515,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1654,(R Z5494 u22 22),Z1654,Z1654⟩,⟨(R u49 Z2492 49),Z6518,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u127 Z3252 127),Z7496,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z1139,Z4688,Z1139,Z1139⟩,⟨Z1880,Z5725,Z1880,Z1880⟩,⟨Z2647,(R Z6769 u16 16),Z2647,Z2647⟩,⟨Z3572,Z7708,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,(R (R Z7781 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u23 Z1163 23),(R (R Z5204 u79 79) u84 84),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1939,Z5753,Z1939,Z1939⟩,⟨Z2681,Z6818,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z233 65),Z3854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1387,(R Z5305 u79 79),Z1387,Z1387⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5847,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2869,(R Z7152 u40 40),Z2869,Z2869⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4298 u84 84),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1549,(R Z5415 u84 84),Z1549,Z1549⟩,⟨(R u45 Z2312 45),(R Z6254 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3074 u64 64),(R Z7368 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z990,Z4556,Z990,Z990⟩,⟨Z1746,Z5665,Z1746,Z1746⟩,⟨(R u113 Z2521 113),Z6594,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3375,Z7574,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3682,(R (R Z7832 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1219,(R Z5249 u79 79),Z1219,Z1219⟩,⟨Z1981,Z5771,Z1981,Z1981⟩,⟨Z2734,Z6867,Z2734,Z2734⟩⟩,⟨⟨(R u23 (R u8 Z306 8) 23),Z3881,(R u23 (R u8 Z306 8) 23),(R u23 (R u8 Z306 8) 23)⟩,⟨Z1410,(R Z5353 u84 84),Z1410,Z1410⟩,⟨(R u43 Z2212 43),Z5974,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u49 Z2902 49),(R (R Z7292 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4349 u22 22),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1573,(R Z5459 u22 22),Z1573,Z1573⟩,⟨(R u45 Z2334 45),Z6354,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3105,Z7398,Z3105,Z3105⟩⟩,⟨⟨Z1006,Z4584,Z1006,Z1006⟩,⟨Z1784,Z5688,Z1784,Z1784⟩,⟨(R u113 Z2553 113),Z6678,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3437,(R (R Z7642 u64 64) u128 128),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3739,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1283 90),(R Z5266 u79 79),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R Z2018 u40 40),Z5794,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2778,(R Z6976 u40 40),Z2778,Z2778⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),(R Z4224 u79 79),(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,⟨(R u90 Z1443 90),(R Z5370 u84 84),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2234 107),Z6066,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2975,(R Z7320 u16 16),Z2975,Z2975⟩⟩,⟨⟨(R Z746 u16 16),Z4480,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1626,(R Z5477 u22 22),Z1626,Z1626⟩,⟨Z2435,Z6458,Z2435,Z2435⟩,⟨(R Z3179 u64 64),Z7456,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z1094 u87 87),Z4640,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1861,Z5711,Z1861,Z1861⟩,⟨(R u113 Z2605 113),Z6737,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3515,(R Z7674 u40 40),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3800,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u90 Z1348 90),(R Z5286 u79 79),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2081,Z5821,Z2081,Z2081⟩,⟨(R u127 Z2821 127),(R Z7060 u16 16),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4266 u84 84),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1506,(R Z5388 u84 84),Z1506,Z1506⟩,⟨(R u107 Z2269 107),Z6154,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2999,(R Z7341 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z4522,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1663,(R Z5499 u22 22),Z1663,Z1663⟩,⟨(R u49 Z2502 49),Z6534,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R (R u127 (R Z3261 u111 111) 127) u128 128),Z7505,(R (R u127 (R Z3261 u111 111) 127) u128 128),(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩⟩,⟨⟨Z1144,Z4702,Z1144,Z1144⟩,⟨Z1884,Z5729,Z1884,Z1884⟩,⟨Z2652,(R Z6774 u16 16),Z2652,Z2652⟩,⟨Z3591,(R (R Z7740 u64 64) u128 128),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3614,(R (R (R Z7758 u40 40) u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u23 Z1150 23),Z4716,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1889,Z5736,Z1889,Z1889⟩,⟨Z2662,Z6781,Z2662,Z2662⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3817,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1354 90),(R Z5292 u79 79),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2092,Z5828,Z2092,Z2092⟩,⟨Z2841,Z7085,Z2841,Z2841⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),(R Z4274 u84 84),(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1516,(R Z5395 u84 84),Z1516,Z1516⟩,⟨(R u107 Z2276 107),Z6178,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u127 (R u107 Z3031 107) 127),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R u90 Z927 90),Z4528,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R Z1675 u128 128),(R Z5506 u22 22),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2509 113),Z6553,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3322,(R (R Z7511 u64 64) u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3654,(R (R Z7795 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u23 Z1168 23),(R (R Z5212 u22 22) u79 79),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R Z1964 u40 40),Z5758,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u49 Z2700 49),Z6825,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3862,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1394,(R (R Z5316 u22 22) u84 84),Z1394,Z1394⟩,⟨Z2175,Z5858,Z2175,Z2175⟩,⟨Z2878,(R (R Z7169 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4322 u22 22),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u90 Z1556 90),(R Z5447 u22 22),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u109 Z2322 109),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3082,(R (R Z7384 u16 16) u40 40),Z3082,Z3082⟩⟩,⟨⟨Z995,Z4568,Z995,Z995⟩,⟨Z1768,Z5670,Z1768,Z1768⟩,⟨(R u49 Z2526 49),Z6622,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3394,(R (R Z7596 u64 64) u128 128),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,(R (R (R Z7839 u40 40) u64 64) u128 128),(R u65 Z65 65)⟩,⟨(R (R Z1249 u84 84) u87 87),(R Z5254 u79 79),(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨Z1986,Z5777,Z1986,Z1986⟩,⟨Z2762,(R (R Z6877 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R (R Z4194 u22 22) u79 79),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R u12 Z1419 12),(R Z5358 u84 84),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u43 Z2218 43),Z6002,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2942,(R Z7302 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u78 Z710 78),(R Z4356 u22 22),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u23 Z1580 23),(R Z5465 u22 22),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2358 109),Z6370,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3139 109),Z7406,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z1015,Z4604,Z1015,Z1015⟩,⟨(R u107 Z1819 107),Z5695,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2558 113),(R (R Z6698 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3464,Z7652,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1334 90),(R Z5272 u79 79),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2032,Z5802,Z2032,Z2032⟩,⟨Z2783,(R (R Z7008 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u1 Z414 1),(R Z4238 u79 79),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1467,(R Z5376 u84 84),Z1467,Z1467⟩,⟨Z2242,Z6094,Z2242,Z2242⟩,⟨Z2983,(R Z7327 u16 16),Z2983,Z2983⟩⟩,⟨⟨(R u78 Z819 78),Z4496,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R Z1647 u64 64),(R Z5483 u22 22),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨Z2479,Z6486,Z2479,Z2479⟩,⟨Z3189,(R (R Z7482 u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨Z1127,Z4660,Z1127,Z1127⟩,⟨Z1870,Z5717,Z1870,Z1870⟩,⟨(R u113 Z2617 113),Z6744,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3540,(R (R Z7684 u64 64) u128 128),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R (R Z7765 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u23 Z1155 23),(R (R Z5197 u79 79) u84 84),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u45 Z1905 45),Z5741,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2671,Z6795,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z200 1),Z3828,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1359 90),(R Z5296 u79 79),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R Z2100 u72 72),Z5833,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z7117 u64 64) u128 128),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4284 u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z5405 u84 84),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2301 45),Z6214,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3041 107),(R Z7358 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u23 Z954 23),Z4538,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5657,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2514 113),(R (R Z6566 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3326,Z7534,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3671,(R Z7803 u40 40),(R u1 Z37 1)⟩,⟨(R u23 Z1206 23),(R (R Z5216 u22 22) u79 79),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R Z1969 u40 40),Z5763,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u113 Z2714 113),Z6845,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3873,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1399,(R (R Z5320 u22 22) u84 84),Z1399,Z1399⟩,⟨Z2195,Z5866,Z2195,Z2195⟩,⟨(R Z2887 u128 128),(R Z7176 u16 16),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4328 u22 22),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1560,(R Z5451 u22 22),Z1560,Z1560⟩,⟨(R u109 Z2326 109),Z6310,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3098,(R Z7390 u16 16),Z3098,Z3098⟩⟩,⟨⟨Z999,Z4574,Z999,Z999⟩,⟨Z1772,Z5676,Z1772,Z1772⟩,⟨(R u49 Z2530 49),Z6638,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3412,Z7607,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,(R (R Z7845 u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z5259 u79 79),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1991,Z5783,Z1991,Z1991⟩,⟨Z2771,(R Z6895 u40 40),Z2771,Z2771⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R Z4208 u79 79),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R u12 Z1423 12),(R Z5363 u84 84),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u43 Z2225 43),(R (R Z6026 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2952,(R Z7309 u16 16),Z2952,Z2952⟩⟩,⟨⟨(R u78 Z715 78),(R Z4360 u22 22),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u23 Z1589 23),(R Z5469 u22 22),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6386,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u127 (R u109 Z3147 109) 127),Z7425,(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨(R Z1067 u22 22),Z4616,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1837,Z5700,Z1837,Z1837⟩,⟨(R u49 Z2578 49),(R Z6715 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3491,Z7662,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z139,Z3764,Z139,Z139⟩,⟨(R u90 Z1341 90),(R Z5278 u79 79),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2046 u111 111),Z5809,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u23 Z2791 23),(R (R Z7035 u64 64) u128 128),(R u23 Z2791 23),(R u23 Z2791 23)⟩⟩,⟨⟨Z455,(R Z4243 u79 79),Z455,Z455⟩,⟨Z1474,(R Z5380 u84 84),Z1474,Z1474⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6122,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u90 Z2987 90),(R Z7334 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4508,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5489 u22 22),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R (R Z2485 u111 111) u128 128),Z6506,(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩,⟨(R Z3208 u128 128),Z7492,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1133,Z4676,Z1133,Z1133⟩,⟨Z1876,Z5721,Z1876,Z1876⟩,⟨Z2639,(R Z6766 u16 16),Z2639,Z2639⟩,⟨Z3559,(R (R Z7696 u64 64) u128 128),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,Z7772,(R u65 Z24 65)⟩,⟨(R u23 Z1160 23),(R (R Z5201 u79 79) u84 84),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u109 Z1925 109),Z5747,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2678 u84 84),Z6806,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u65 Z226 65),Z3832,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1383,(R Z5301 u79 79),Z1383,Z1383⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5841,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z7144 u64 64) u128 128),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4294 u84 84),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u90 Z1546 90),(R Z5410 u84 84),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u45 Z2309 45),(R (R Z6230 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3061,(R Z7363 u16 16),Z3061,Z3061⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z4546,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5661,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),Z6582,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3337,Z7547,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3677,(R (R Z7817 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R u23 Z1210 23),(R (R Z5220 u22 22) u79 79),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z1976,Z5768,Z1976,Z1976⟩,⟨(R u113 Z2725 113),(R Z6857 u40 40),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3877,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1407,(R (R Z5324 u22 22) u84 84),Z1407,Z1407⟩,⟨Z2204,Z5958,Z2204,Z2204⟩,⟨(R Z2891 u128 128),(R (R Z7237 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4340 u22 22),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z5456 u22 22),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u45 Z2330 45),Z6338,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3102,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z1003,Z4581,Z1003,Z1003⟩,⟨Z1780,Z5683,Z1780,Z1780⟩,⟨(R u113 Z2550 113),(R Z6659 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3433,(R Z7618 u40 40),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,(R (R Z7850 u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R Z1278 u26 26),(R Z5263 u79 79),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z1995,Z5791,Z1995,Z1995⟩,⟨Z2775,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u8 Z359 8),(R Z4216 u79 79),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u12 Z1433 12),(R Z5367 u84 84),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u107 Z2230 107),Z6054,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2963,(R Z7316 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R u78 Z721 78),Z4472,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R u127 Z1611 127),(R Z5474 u22 22),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6446 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3165,Z7436,Z3165,Z3165⟩⟩,⟨⟨(R Z1090 u87 87),Z4630,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1853,Z5708,Z1853,Z1853⟩,⟨(R u113 Z2602 113),Z6734,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3498,Z7669,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3793,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u90 Z1345 90),(R Z5282 u79 79),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2077,Z5817,Z2077,Z2077⟩,⟨(R u127 Z2815 127),(R Z7057 u16 16),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4254 u22 22) u84 84),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1492,(R Z5385 u84 84),Z1492,Z1492⟩,⟨(R u43 Z2250 43),Z6138,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u90 Z2991 90),(R Z7338 u16 16),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4516,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1656,(R Z5495 u22 22),Z1656,Z1656⟩,⟨(R u49 Z2495 49),Z6522,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u127 Z3255 127),Z7501,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z1140,Z4696,Z1140,Z1140⟩,⟨Z1881,Z5726,Z1881,Z1881⟩,⟨Z2648,(R Z6770 u16 16),Z2648,Z2648⟩,⟨Z3575,(R (R Z7711 u64 64) u128 128),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3649,(R Z7782 u40 40),(R u65 Z28 65)⟩,⟨(R u23 Z1164 23),(R (R Z5205 u79 79) u84 84),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1943,Z5754,Z1943,Z1943⟩,⟨(R u49 Z2682 49),Z6819,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3858,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1388,(R Z5307 u79 79),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5848,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2870,(R (R Z7157 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4300 u84 84),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u90 (R u78 Z1551 78) 90),(R Z5443 u22 22),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u109 Z2314 109),(R Z6258 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3075 u64 64),(R (R (R Z7369 u16 16) u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z991,Z4558,Z991,Z991⟩,⟨Z1748,Z5666,Z1748,Z1748⟩,⟨Z2522,(R (R Z6597 u64 64) u128 128),Z2522,Z2522⟩,⟨Z3378,(R (R Z7577 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3683,(R Z7833 u40 40),(R u1 Z45 1)⟩,⟨(R u8 Z1220 8),(R Z5250 u79 79),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z1982,Z5772,Z1982,Z1982⟩,⟨Z2745,(R (R Z6868 u64 64) u128 128),Z2745,Z2745⟩⟩,⟨⟨(R u23 (R u8 Z308 8) 23),Z3934,(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,⟨Z1411,(R Z5354 u84 84),Z1411,Z1411⟩,⟨(R u43 Z2213 43),Z5982,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2916,(R Z7293 u16 16),Z2916,Z2916⟩⟩,⟨⟨(R u78 Z702 78),(R Z4350 u22 22),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u23 Z1574 23),(R Z5460 u22 22),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 Z2335 45),Z6355,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3111 45),Z7399,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z1007,Z4592,Z1007,Z1007⟩,⟨(R u43 Z1789 43),Z5690,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2554 113),Z6682,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3439,Z7644,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3741,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1284 90),(R Z5268 u79 79),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2020 u40 40),Z5796,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2779,(R (R Z6981 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R Z4228 u79 79),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1446,(R Z5371 u84 84),Z1446,Z1446⟩,⟨(R u107 Z2238 107),Z6074,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u90 Z2976 90),(R Z7321 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z747 u16 16),Z4484,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1627,(R Z5478 u22 22),Z1627,Z1627⟩,⟨(R (R Z2456 u40 40) u64 64),Z6462,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R Z3181 u64 64),(R (R Z7460 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1122,Z4642,Z1122,Z1122⟩,⟨(R Z1862 u40 40),Z5712,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u113 Z2612 113),Z6738,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3517,(R Z7675 u40 40),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3810,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1349 90),(R Z5287 u79 79),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2083,Z5823,Z2083,Z2083⟩,⟨(R u127 Z2827 127),(R (R Z7062 u16 16) u40 40),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4267 u84 84),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1507,(R Z5391 u84 84),Z1507,Z1507⟩,⟨(R u107 Z2270 107),Z6158,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3002 43),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z4524,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1668,(R Z5500 u22 22),Z1668,Z1668⟩,⟨(R u49 Z2505 49),Z6538,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R u127 (R Z3262 u111 111) 127) u128 128),(R Z7506 u40 40),(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩,⟨⟨Z1145,Z4704,Z1145,Z1145⟩,⟨Z1885,Z5730,Z1885,Z1885⟩,⟨Z2653,(R Z6775 u16 16),Z2653,Z2653⟩,⟨Z3598,(R (R Z7747 u64 64) u128 128),Z3598,Z3598⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3615,Z7759,(R u1 Z12 1)⟩,⟨(R u23 Z1151 23),Z4724,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1890,Z5738,Z1890,Z1890⟩,⟨Z2665,Z6788,Z2665,Z2665⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3818,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1355 90),(R Z5293 u79 79),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R Z2097 u72 72),Z5829,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2844,Z7087,Z2844,Z2844⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z4276 u84 84),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1517,(R Z5401 u84 84),Z1517,Z1517⟩,⟨(R Z2294 u76 76),Z6186,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u107 Z3033 107),(R Z7353 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z932 u84 84),Z4532,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1677 u128 128),Z5653,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2511 113),Z6554,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3323,Z7517,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3656,(R (R Z7796 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u23 Z1171 23),(R (R Z5213 u22 22) u79 79),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨(R Z1965 u40 40),Z5759,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u113 Z2708 113),(R (R Z6828 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3863,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1395,(R (R Z5317 u22 22) u84 84),Z1395,Z1395⟩,⟨Z2176,Z5860,Z2176,Z2176⟩,⟨Z2879,(R (R Z7171 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z618,(R Z4323 u22 22),Z618,Z618⟩,⟨(R u90 (R u78 Z1557 78) 90),(R Z5448 u22 22),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u109 Z2323 109),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3087,(R (R (R (R Z7387 u16 16) u40 40) u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z996,Z4570,Z996,Z996⟩,⟨Z1769,Z5673,Z1769,Z1769⟩,⟨(R u49 Z2527 49),(R (R Z6626 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3395,Z7600,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,(R (R (R Z7841 u40 40) u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u87 87),(R Z5255 u79 79),(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨Z1988,Z5779,Z1988,Z1988⟩,⟨Z2764,(R (R Z6880 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R (R Z4195 u22 22) u79 79),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1420,(R Z5359 u84 84),Z1420,Z1420⟩,⟨(R u43 Z2222 43),Z6010,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2946,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z711 78),(R Z4357 u22 22),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u23 Z1583 23),(R Z5466 u22 22),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6374,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u109 Z3141 109),(R (R Z7410 u64 64) u128 128),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z1042,Z4608,Z1042,Z1042⟩,⟨(R u107 Z1827 107),Z5696,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2575,Z6702,Z2575,Z2575⟩,⟨Z3465,(R Z7654 u40 40),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1335 90),(R Z5273 u79 79),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2038,Z5803,Z2038,Z2038⟩,⟨Z2784,(R (R Z7015 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R u1 Z420 1),(R Z4240 u79 79),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1468,(R Z5377 u84 84),Z1468,Z1468⟩,⟨(R u43 Z2243 43),(R (R Z6098 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2984,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R (R (R Z828 u72 72) u76 76) u79 79),Z4498,(R (R (R Z828 u72 72) u76 76) u79 79),(R (R (R Z828 u72 72) u76 76) u79 79)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5484 u22 22),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R (R Z2482 u111 111) u128 128),(R (R Z6490 u64 64) u128 128),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,⟨(R Z3205 u128 128),(R (R Z7485 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1128,Z4664,Z1128,Z1128⟩,⟨Z1873,Z5718,Z1873,Z1873⟩,⟨Z2626,(R (R Z6747 u64 64) u128 128),Z2626,Z2626⟩,⟨Z3543,Z7685,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R (R Z7767 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u23 Z1156 23),(R (R Z5198 u79 79) u84 84),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1913,Z5743,Z1913,Z1913⟩,⟨Z2675,Z6796,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z206 1),Z3829,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1360,(R Z5298 u79 79),Z1360,Z1360⟩,⟨(R Z2101 u72 72),Z5835,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R Z2862 u64 64),Z7129,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4288 u84 84),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z5406 u84 84),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u45 Z2303 45),Z6218,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7360 u16 16),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨Z960,Z4540,Z960,Z960⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5658,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2515 113),Z6570,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3327,(R (R Z7538 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3672,(R (R Z7811 u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R u23 (R u8 Z1207 8) 23),(R (R Z5217 u22 22) u79 79),(R u23 (R u8 Z1207 8) 23),(R u23 (R u8 Z1207 8) 23)⟩,⟨Z1970,Z5764,Z1970,Z1970⟩,⟨(R u113 Z2718 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3874,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1401,(R (R Z5321 u22 22) u84 84),Z1401,Z1401⟩,⟨Z2201,Z5869,Z2201,Z2201⟩,⟨(R Z2888 u128 128),(R Z7183 u16 16),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4330 u22 22),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u78 Z1561 78),(R Z5452 u22 22),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u109 Z2327 109),Z6322,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3099 u128 128),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1000,Z4576,Z1000,Z1000⟩,⟨Z1774,Z5677,Z1774,Z1774⟩,⟨(R u49 Z2531 49),Z6646,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3415,Z7608,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R (R Z7847 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1254,(R Z5260 u79 79),Z1254,Z1254⟩,⟨Z1992,Z5784,Z1992,Z1992⟩,⟨Z2772,(R (R Z6900 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R Z4210 u79 79),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R u12 Z1430 12),(R Z5364 u84 84),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u107 Z2226 107),(R (R Z6027 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2957,(R Z7310 u16 16),Z2957,Z2957⟩⟩,⟨⟨(R u78 Z718 78),(R Z4361 u22 22),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1599,(R Z5470 u22 22),Z1599,Z1599⟩,⟨(R u109 Z2363 109),Z6390,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 Z3150 109),Z7426,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1076,Z4624,Z1076,Z1076⟩,⟨Z1840,Z5702,Z1840,Z1840⟩,⟨(R u49 Z2579 49),(R (R Z6730 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3493,Z7663,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z141,Z3765,Z141,Z141⟩,⟨(R u90 Z1342 90),(R Z5279 u79 79),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2047 u111 111),Z5811,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u23 Z2794 23),(R Z7053 u16 16),(R u23 Z2794 23),(R u23 Z2794 23)⟩⟩,⟨⟨Z459,(R Z4244 u79 79),Z459,Z459⟩,⟨Z1475,(R Z5382 u84 84),Z1475,Z1475⟩,⟨(R u43 Z2247 43),Z6126,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u90 Z2988 90),(R Z7335 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4513,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1652,(R Z5491 u22 22),Z1652,Z1652⟩,⟨(R u49 Z2490 49),(R Z6510 u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3209,Z7493,Z3209,Z3209⟩⟩,⟨⟨Z1134,Z4680,Z1134,Z1134⟩,⟨Z1878,Z5722,Z1878,Z1878⟩,⟨Z2645,(R Z6767 u16 16),Z2645,Z2645⟩,⟨Z3560,Z7701,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R (R Z7775 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u23 Z1161 23),(R (R Z5202 u79 79) u84 84),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u109 Z1930 109),Z5748,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2679 u84 84),Z6808,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u65 Z227 65),Z3837,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1384,(R Z5303 u79 79),Z1384,Z1384⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5844,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R Z2866 u40 40) u64 64),Z7150,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4295 u84 84),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1547,(R Z5412 u84 84),Z1547,Z1547⟩,⟨(R u45 Z2310 45),(R Z6238 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3067,(R (R Z7364 u16 16) u40 40),Z3067,Z3067⟩⟩,⟨⟨(R Z986 u84 84),Z4548,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1731,Z5663,Z1731,Z1731⟩,⟨(R u113 Z2519 113),Z6586,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3339,(R (R Z7560 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3679,(R (R (R Z7822 u40 40) u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R u23 (R u8 Z1211 8) 23),(R Z5247 u79 79),(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨Z1979,Z5769,Z1979,Z1979⟩,⟨(R u113 Z2726 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u23 (R u8 Z303 8) 23),Z3878,(R u23 (R u8 Z303 8) 23),(R u23 (R u8 Z303 8) 23)⟩,⟨Z1408,(R (R Z5325 u22 22) u84 84),Z1408,Z1408⟩,⟨Z2205,Z5962,Z2205,Z2205⟩,⟨(R Z2892 u128 128),(R (R Z7264 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4346 u22 22),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u78 Z1565 78),(R Z5457 u22 22),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u45 Z2331 45),Z6342,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3103 u128 128),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z1004,Z4582,Z1004,Z1004⟩,⟨Z1781,Z5684,Z1781,Z1781⟩,⟨(R u113 Z2551 113),(R Z6667 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3434,(R (R Z7626 u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,(R (R Z7851 u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R Z1279 u26 26),(R Z5264 u79 79),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z1996,Z5792,Z1996,Z1996⟩,⟨Z2776,(R (R Z6945 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u8 Z365 8),(R Z4220 u79 79),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1435 u26 26),(R Z5368 u84 84),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2232 107),Z6058,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2968 u26 26),(R Z7318 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u78 Z722 78),Z4474,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R (R Z1619 u79 79) u87 87),(R Z5475 u22 22),(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6450,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3176,Z7445,Z3176,Z3176⟩⟩,⟨⟨(R Z1091 u87 87),Z4632,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1858 u40 40),Z5709,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2603 113),Z6735,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3510,(R (R Z7672 u64 64) u128 128),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3795,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u90 Z1346 90),(R Z5283 u79 79),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2078,Z5819,Z2078,Z2078⟩,⟨(R u127 Z2818 127),(R Z7058 u16 16),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z4256 u22 22) u84 84),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1493,(R Z5386 u84 84),Z1493,Z1493⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6142,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u90 Z2992 90),(R Z7339 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4518,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1657,(R Z5496 u22 22),Z1657,Z1657⟩,⟨(R u49 Z2499 49),Z6526,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R (R u127 (R Z3258 u111 111) 127) u128 128),Z7503,(R (R u127 (R Z3258 u111 111) 127) u128 128),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩⟩,⟨⟨Z1142,Z4698,Z1142,Z1142⟩,⟨Z1882,Z5727,Z1882,Z1882⟩,⟨Z2650,(R Z6772 u16 16),Z2650,Z2650⟩,⟨Z3578,(R (R Z7729 u64 64) u128 128),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3651,(R (R (R Z7786 u40 40) u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u23 Z1165 23),(R (R Z5206 u79 79) u84 84),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1949,Z5755,Z1949,Z1949⟩,⟨(R u49 Z2687 49),Z6822,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3859,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1391,(R Z5308 u79 79),Z1391,Z1391⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5850,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2872,(R Z7159 u40 40),Z2872,Z2872⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4304 u84 84),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u90 Z1552 90),(R Z5444 u22 22),(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u109 Z2315 109),(R (R Z6270 u16 16) u40 40),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3076,(R Z7373 u16 16),Z3076,Z3076⟩⟩,⟨⟨Z992,Z4560,Z992,Z992⟩,⟨Z1754,Z5667,Z1754,Z1754⟩,⟨(R u49 Z2523 49),(R (R Z6598 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3380,Z7583,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3684,(R Z7834 u40 40),(R u65 Z62 65)⟩,⟨(R u8 Z1221 8),(R Z5251 u79 79),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1983,Z5774,Z1983,Z1983⟩,⟨Z2748,(R Z6869 u40 40),Z2748,Z2748⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z4190 u79 79) u84 84),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1412,(R Z5355 u84 84),Z1412,Z1412⟩,⟨(R u43 Z2214 43),Z5986,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2928 113),(R Z7295 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4351 u22 22),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1575,(R Z5461 u22 22),Z1575,Z1575⟩,⟨(R u45 Z2337 45),Z6358,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 Z3115 45),Z7400,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1008,Z4596,Z1008,Z1008⟩,⟨Z1807,Z5691,Z1807,Z1807⟩,⟨(R u113 Z2555 113),(R (R Z6686 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3460,(R Z7646 u40 40),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1286 90),(R Z5269 u79 79),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2021 u40 40),Z5797,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2780,(R Z6995 u40 40),Z2780,Z2780⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R Z4232 u79 79),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u90 Z1452 90),(R Z5373 u84 84),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2239 107),(R Z6078 u40 40),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2978,(R Z7322 u16 16),Z2978,Z2978⟩⟩,⟨⟨(R Z748 u16 16),Z4488,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1630,(R Z5479 u22 22),Z1630,Z1630⟩,⟨(R (R Z2457 u16 16) u40 40),Z6466,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R Z3182 u64 64),Z7463,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1124,Z4644,Z1124,Z1124⟩,⟨(R Z1863 u40 40),Z5713,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u113 Z2613 113),Z6741,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3521,(R (R (R Z7677 u40 40) u64 64) u128 128),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3813,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u90 Z1350 90),(R Z5288 u79 79),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2086,Z5824,Z2086,Z2086⟩,⟨(R u127 Z2830 127),(R Z7066 u16 16),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4268 u84 84),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1513,(R Z5392 u84 84),Z1513,Z1513⟩,⟨(R u107 Z2271 107),Z6162,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u43 Z3007 43),(R Z7344 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z906 u22 22),Z4525,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1672,(R Z5501 u22 22),Z1672,Z1672⟩,⟨(R u113 Z2506 113),Z6542,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7507,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z1146,Z4710,Z1146,Z1146⟩,⟨Z1886,Z5732,Z1886,Z1886⟩,⟨Z2654,(R Z6777 u16 16),Z2654,Z2654⟩,⟨Z3601,Z7750,Z3601,Z3601⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39955 ok39955)
