import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s34065 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 846774590507466800) (lf 57349)) (node (lf 33538393350181) (lf 7600977385056530694184) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980235) (lf 17181597744) (lf 13758980235) (lf 13758980235)) (node (lf 15772246187) (lf 936826793187737614) (lf 15772246187) (lf 15772246187))) (node (node (lf 1006739467) (lf 1144021518340046878) (lf 8560136028093227171896) (lf 1006739467)) (node (lf 7852154901) (lf 9371810780636921724982) (lf 7852154901) (lf 7852154901)) (node (lf 132505178595533) (lf 6567779555349635563528) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419363537) (lf 8707691946493453205524) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1261056277933637652) (lf 107215269625920) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 137451705696426) (lf 1080973869248675912) (lf 137451705696426) (lf 137451705696426)) (node (lf 1007709) (lf 9003074032256896827400) (lf 1007709) (lf 1007709)) (node (lf 17114816747) (lf 1044936279357980728) (lf 17114816747) (lf 17114816747))) (node (node (lf 127005875298439) (lf 774706003769131038) (lf 127005875298439) (lf 127005875298439)) (node (lf 1630403) (lf 17181597708) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 828755793682972684) (lf 7852564549) (lf 7852564549)) (node (lf 3309861) (lf 7010609514903689986084) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3195245) (lf 882808885621522480) (lf 1597587)) (node (lf 103365704237220) (lf 7600878308063751618604) (lf 103365704237220) (lf 103365704237220)) (node (lf 130305886871749) (lf 140753059438696) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823917) (lf 738678309751390228) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671480967) (lf 864785697394393132) (lf 8707746011679214305340) (lf 10671480967)) (node (lf 31339772796967) (lf 8855392018564662329398) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632900) (lf 8707628889501600137224) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846315699) (lf 1153051256911921172) (lf 16846315699) (lf 16846315699))) (node (node (lf 1302559) (lf 112163273048140) (lf 1302559) (lf 1302559)) (node (lf 69823350956063) (lf 1144026463994871884) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810525) (lf 765693303332175884) (lf 1810525) (lf 1810525)) (node (lf 141304358985975) (lf 1071971071261786192) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 57728185999397) (lf 900806793335734302) (lf 57728185999397) (lf 57728185999397)) (node (lf 7822338331541218279556) (lf 116009886548010) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 129749620228108) (lf 7047274535) (lf 7047274535)) (node (lf 3244337) (lf 8707628905994274553894) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 1071971067906097200) (lf 13221666949)) (node (lf 104465014505614) (lf 7822320301741961707564) (lf 104465014505614) (lf 104465014505614)) (node (lf 131405666967751) (lf 1044909887320064008) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203907735787) (lf 7231862348601457147924) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1225023082331226124) (lf 1144008874291871788) (lf 9003074065242245660740) (lf 1225023082331226124)) (node (lf 9076653869361651925158) (lf 7600977398250670227520) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974931) (lf 8707664918298619166728) (lf 974931) (lf 974931)) (node (lf 2023655) (lf 801732003874881574) (lf 2023655) (lf 2023655))) (node (node (lf 303139) (lf 1144030864524427348) (lf 303139) (lf 303139)) (node (lf 2089151) (lf 131949717749856) (lf 2089151) (lf 2089151)) (node (lf 1826975) (lf 103364830920716) (lf 1826975) (lf 1826975)) (node (lf 3227907) (lf 765702099828031524) (lf 3227907) (lf 3227907))) (node (node (lf 128105521160329) (lf 1080950780309930014) (lf 128105521160329) (lf 128105521160329)) (node (lf 1646665) (lf 1004406082002976804) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 140749836845068) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440961) (lf 1153051258119880742) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7305658333200028598407) (lf 878296495940796446) (lf 7010609522600271380530) (lf 7305658333200028598407)) (node (lf 7717969971) (lf 8855392013067104190508) (lf 7717969971) (lf 7717969971)) (node (lf 62127843434569) (lf 747685508200841224) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946225) (lf 882786895388868628) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14295408773) (lf 100066497888310) (lf 1153055660998295662) (lf 14295408773)) (node (lf 106115288719529) (lf 105561438552128) (lf 106115288719529) (lf 106115288719529)) (node (lf 1826967) (lf 8560136001704948105224) (lf 1826967) (lf 1826967)) (node (lf 17248887001) (lf 129753110380592) (lf 17248887001) (lf 17248887001))) (node (node (lf 1026915284316102818) (lf 1144046255204073539) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1441187618913452080) (lf 116008409006092) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1892547) (lf 936838887815544844) (lf 1892547) (lf 1892547)) (node (lf 3358995) (lf 1062939679261065252) (lf 3358995) (lf 3358995))) (node (node (lf 11611234443) (lf 819747499480105000) (lf 11611234443) (lf 11611234443)) (node (lf 119310502109321) (lf 1062965521945559082) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175145129) (lf 1099005860212703244) (lf 16175145129) (lf 16175145129)) (node (lf 3539277) (lf 6936804527508742930474) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 1071954575231434800) (lf 77978150488493595035746308)) (node (lf 59927477755949) (lf 954855486422417448) (lf 59927477755949) (lf 59927477755949)) (node (lf 1679437) (lf 950367285460631602) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 7674674275065304383502) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624270987) (lf 878307491728326696) (lf 8707746009480191049784) (lf 13624270987)) (node (lf 3825508373) (lf 8855337975369133785142) (lf 3825508373) (lf 3825508373)) (node (lf 114912791199944) (lf 9002749773083725561864) (lf 114912791199944) (lf 114912791199944)) (node (lf 141303419314385) (lf 9002857866071852417044) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 2080595987) (lf 927851487487967304) (lf 2080595987) (lf 2080595987)) (node (lf 4362575917) (lf 9372026963314640552008) (lf 4362575917) (lf 4362575917)) (node (lf 1007643) (lf 87970459795468) (lf 1007643) (lf 1007643)) (node (lf 68727732084845) (lf 855787294031331388) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 31338833174565) (lf 7822239229252087496734) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681079912863791333380) (lf 950349691261059092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 936842186350477324) (lf 16443580645) (lf 16443580645)) (node (lf 3227943) (lf 1153024869706203172) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 3162479) (lf 1071960072789655600) (lf 1409359877)) (node (lf 1062952877763674276) (lf 819749698503360556) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898132676) (lf 140753864745076) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080994218402152620) (lf 828750302298963988) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 927828394254614662) (lf 918828887084204067) (lf 1153035866433257532) (lf 927828394254614662)) (node (lf 93696104730989123407855654) (lf 100063880413238) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307415701) (lf 846751500763267080) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727329300565) (lf 801730904363253796) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10551960982613777367054) (lf 1144026468625399884) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575607) (lf 9371900865823608832078) (lf 12953575607) (lf 12953575607)) (node (lf 6241820749) (lf 846758097832804364) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099733975230) (lf 1071984265401319528) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 57727649128457) (lf 7822338308443889827870) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630279) (lf 116011094507580) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 846774590507466764) (lf 15638257863) (lf 15638257863)) (node (lf 3506485) (lf 882796790993518630) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1006706695) (lf 3441021) (lf 1071984262045827120) (lf 1006706695)) (node (lf 130854635749518) (lf 9371846803936382615596) (lf 130854635749518) (lf 130854635749518)) (node (lf 131405532717199) (lf 720654014831771656) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194343) (lf 1153011674492731412) (lf 16175194343) (lf 16175194343))) (node (node (lf 82814444134824463330082835) (lf 900827140072210486) (lf 1153049061915164752) (lf 82814444134824463330082835)) (node (lf 9076653868811560468630) (lf 918839885421969472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974871) (lf 6936804508817045258248) (lf 974871) (lf 974871)) (node (lf 17114783975) (lf 93469226172458) (lf 17114783975) (lf 17114783975))) (node (node (lf 1351843) (lf 131948912312387) (lf 1351843) (lf 1351843)) (node (lf 140200551833759) (lf 1004384089891045384) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457348688) (lf 127554087092236) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293443) (lf 7010528450110397169700) (lf 3293443) (lf 3293443))) (node (node (lf 8560118005452542083208) (lf 7379472340983537303592) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874249) (lf 140752454975524) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145191) (lf 1062952873400696844) (lf 16175145191) (lf 16175145191)) (node (lf 3547567) (lf 855777391849898026) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335881) (lf 878307491057238046) (lf 8707746006181656166450) (lf 335881)) (node (lf 133602945163411) (lf 94566322274348) (lf 133602945163411) (lf 133602945163411)) (node (lf 7583965263) (lf 828750301493657608) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695761) (lf 1071938082557001748) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 450583) (lf 900825489529700416) (lf 450583) (lf 450583)) (node (lf 105565532897448) (lf 1144019866925105216) (lf 105565532897448) (lf 105565532897448)) (node (lf 9076798002143725928598) (lf 1153024867827154952) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1153056760913527000) (lf 828760198708920370) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1368103) (lf 6346436652957855711262) (lf 1368103) (lf 1368103)) (node (lf 141300197744801) (lf 122606552645644) (lf 141300197744801) (lf 141300197744801)) (node (lf 1925283) (lf 140748494503948) (lf 1925283) (lf 1925283)) (node (lf 3490073) (lf 6936777502612443775012) (lf 3490073) (lf 3490073))) (node (node (lf 15771984011) (lf 7600923341861002149928) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035209) (lf 116010825220144) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925227) (lf 140753461166092) (lf 1925227) (lf 1925227)) (node (lf 3539279) (lf 7231970447087142141994) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 855785088431358000) (lf 1335429)) (node (lf 59926403915789) (lf 1080956277062631464) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 1044957721445335096) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016824881924623630630956) (lf 7674701296663068655630) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5167751181) (lf 92369916264488) (lf 9003056044246666379320) (lf 5167751181)) (node (lf 7852236837) (lf 918834385984782390) (lf 7852236837) (lf 7852236837)) (node (lf 696403) (lf 7674593206973476683784) (lf 696403) (lf 696403)) (node (lf 1153054011597586640) (lf 9002893894868871446548) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 14832378005) (lf 1080973874818842696) (lf 14832378005) (lf 14832378005)) (node (lf 1423205656265465900) (lf 8855365009061525962828) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1810635) (lf 855761998686830604) (lf 1810635) (lf 1810635)) (node (lf 14020088513050675216444) (lf 1062952876890751036) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 26940786663433) (lf 7527136360068471586846) (lf 26940786663433) (lf 26940786663433)) (node (lf 125907840344261) (lf 950362885400789012) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 140748897206284) (lf 15906676933) (lf 15906676933)) (node (lf 3195179) (lf 1153035864822644772) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 3375473) (lf 1044939574134423600) (lf 4630618117)) (node (lf 16040419495) (lf 7600923344060025405484) (lf 16040419495) (lf 16040419495)) (node (lf 1062970472097464516) (lf 747672307484426248) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080994217999302828) (lf 1062937482922655764) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 3288457225) (lf 954857689941966892) (lf 8781713131959281877052) (lf 3288457225)) (node (lf 101717107957927) (lf 1144014369366966326) (lf 101717107957927) (lf 101717107957927)) (node (lf 8117540287063797563540) (lf 1062924286098276360) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443547861) (lf 882795697656070180) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014031999119) (lf 113262784905294) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575607) (lf 1080977168588996686) (lf 12953575607) (lf 12953575607)) (node (lf 1810645) (lf 1098959680723648524) (lf 1810645) (lf 1810645)) (node (lf 17249067249) (lf 1099008062188847212) (lf 17249067249) (lf 17249067249))) (node (node (lf 92919941079177) (lf 8855364983772758523934) (lf 92919941079177) (lf 92919941079177)) (node (lf 6912860231) (lf 950352990869733412) (lf 6912860231) (lf 6912860231)) (node (lf 16040911015) (lf 1098976173398310924) (lf 16040911015) (lf 16040911015)) (node (lf 3195197) (lf 140748628820006) (lf 3195197) (lf 3195197)))) (node (node (node (lf 10134560903) (lf 3383707) (lf 1099008059235991600) (lf 10134560903)) (node (lf 62126769446957) (lf 8855355984270085161004) (lf 62126769446957) (lf 62126769446957)) (node (lf 8781650092566125265038) (lf 7010402333927667777544) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718443) (lf 6789167512429386874900) (lf 17114718443) (lf 17114718443))) (node (node (lf 945853788350218387) (lf 100062001020963) (lf 1153055658985029712) (lf 945853788350218387)) (node (lf 466999) (lf 8855365002464456196160) (lf 466999) (lf 466999)) (node (lf 1777863) (lf 8560117987306438590472) (lf 1777863) (lf 1777863)) (node (lf 16577896633) (lf 140748898172970) (lf 16577896633) (lf 16577896633))) (node (node (lf 1351717) (lf 8322285635) (lf 1351717) (lf 1351717)) (node (lf 35738356260913) (lf 116007603929096) (lf 35738356260913) (lf 35738356260913)) (node (lf 106994141370981130044981282) (lf 17181179916) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 1153014974101405732) (lf 3178765) (lf 3178765))) (node (node (lf 1342096881098178570) (lf 774711501327269928) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 114912455614661) (lf 1044957720237375526) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608430249) (lf 1062957271447273484) (lf 128108608430249) (lf 128108608430249)) (node (lf 3293509) (lf 1062942977795948586) (lf 3293509) (lf 3293509)))) (node (node (node (lf 110512261111941) (lf 954870333990141982) (lf 8781695112063214223410) (lf 110512261111941)) (node (lf 3825623077) (lf 1144008871808827436) (lf 3825623077) (lf 3825623077)) (node (lf 62128917192781) (lf 936836692550746120) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 6936777493816350752788) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10671546503) (lf 927848738507571264) (lf 10671546503) (lf 10671546503)) (node (lf 16845873331) (lf 927851480844189768) (lf 16845873331) (lf 16845873331)) (node (lf 729173) (lf 1153029265873731592) (lf 729173) (lf 729173)) (node (lf 1153056760108089528) (lf 1044932980823097394) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 88859811120682653817520134) (lf 8855193846986918133790) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 141300197695649) (lf 14965669900) (lf 141300197695649) (lf 141300197695649)) (node (lf 1876069) (lf 846767993437601804) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 9002812838871671652388) (lf 3408159) (lf 3408159))) (node (node (lf 26941055131661) (lf 864783495753891880) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262138234951729288) (lf 116011630624816) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 87970460073998) (lf 16040960235) (lf 16040960235)) (node (lf 3490133) (lf 1153024870108856362) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335431) (lf 3228009) (lf 1062950674377408560) (lf 1335431)) (node (lf 103915460059301) (lf 1144006672785571880) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939107644646129676) (lf 140752455172156) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057873101) (lf 8781587005880947834894) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5301854223) (lf 1144021519011135528) (lf 1153055657374416952) (lf 5301854223)) (node (lf 11363716799950966112276) (lf 927841585239539766) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1990867) (lf 6567806576947399835656) (lf 1990867) (lf 1990867)) (node (lf 16846332147) (lf 8781695095570539806740) (lf 16846332147) (lf 16846332147))) (node (node (lf 14765260948) (lf 954875276826345507) (lf 14765260948) (lf 14765260948)) (node (lf 12953559213) (lf 9371900864724097204300) (lf 12953559213) (lf 12953559213)) (node (lf 1728715) (lf 140747017928716) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902529118) (lf 1098986071956291652) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 31339370061861) (lf 864777998195752990) (lf 31339370061861) (lf 31339370061861)) (node (lf 125908377247941) (lf 1062965520469164052) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 104457765781516) (lf 15369543845) (lf 15369543845)) (node (lf 3391789) (lf 1153052357497307172) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000343173) (lf 3506545) (lf 1098986069003108400) (lf 10000343173)) (node (lf 12819161231) (lf 864785694777147436) (lf 12819161231) (lf 12819161231)) (node (lf 100948774286038799349235726) (lf 828737101985054728) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438291535) (lf 738671705970737172) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5435924489) (lf 1080958479508570156) (lf 1153055657642852412) (lf 5435924489)) (node (lf 135802505339063) (lf 900825485033406528) (lf 135802505339063) (lf 135802505339063)) (node (lf 729159) (lf 6936777487219280986120) (lf 729159) (lf 729159)) (node (lf 8523800679) (lf 1071946882005975076) (lf 8523800679) (lf 8523800679))) (node (node (lf 8191210140627843072142) (lf 116554675683395) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564855) (lf 1144030862041153620) (lf 1564855) (lf 1564855)) (node (lf 1040479) (lf 93469226123276) (lf 1040479) (lf 1040479)) (node (lf 3162371) (lf 747687701318516772) (lf 3162371) (lf 3162371))) (node (node (lf 128104447402121) (lf 9371900839435329765406) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503843527) (lf 950357388916310052) (lf 15503843527) (lf 15503843527)) (node (lf 1908841) (lf 936849882931986444) (lf 1908841) (lf 1908841)) (node (lf 3277119) (lf 8560136018197622521894) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11208351879) (lf 3506559) (lf 6936804531906789441586) (lf 11208351879)) (node (lf 7583703081) (lf 927836087681400876) (lf 7583703081) (lf 7583703081)) (node (lf 53331750412365) (lf 666607514862911496) (lf 53331750412365) (lf 53331750412365)) (node (lf 9372026984762366017742) (lf 1153014973027663892) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 172037) (lf 1080963973643681827) (lf 1153052362060709992) (lf 172037)) (node (lf 4362543145) (lf 8855392024062220468288) (lf 4362543145) (lf 4362543145)) (node (lf 2023635) (lf 1153022668803866632) (lf 2023635) (lf 2023635)) (node (lf 17248985305) (lf 104464342564912) (lf 17248985305) (lf 17248985305))) (node (node (lf 95119098552453) (lf 131952335093872) (lf 95119098552453) (lf 95119098552453)) (node (lf 11806208975238779568176) (lf 1004403881100640264) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876163) (lf 828752495148040204) (lf 1876163) (lf 1876163)) (node (lf 3375377) (lf 855774093315014692) (lf 3375377) (lf 3375377))) (node (node (lf 1342130965958639626) (lf 7084369471799921393704) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 114912455614601) (lf 950360687853895722) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241481) (lf 1062963868517138444) (lf 15638241481) (lf 15638241481)) (node (lf 3375437) (lf 6936777505910978658346) (lf 3375437) (lf 3375437)))) (node (node (node (lf 900812293645844612) (lf 1080971123556745246) (lf 1153051258925187122) (lf 900812293645844612)) (node (lf 4094058517) (lf 7822284278442500816950) (lf 4094058517) (lf 4094058517)) (node (lf 6510223433) (lf 1098966279136378888) (lf 6510223433) (lf 6510223433)) (node (lf 141303419363565) (lf 8707664924895688933396) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3825393673) (lf 107215269396544) (lf 3825393673) (lf 3825393673)) (node (lf 16845889707) (lf 954873078608461896) (lf 16845889707) (lf 16845889707)) (node (lf 14564368585) (lf 9002947931467330224136) (lf 14564368585) (lf 14564368585)) (node (lf 8389615731) (lf 846777895753318456) (lf 8389615731) (lf 8389615731))) (node (node (lf 100616656707719) (lf 7084324430306089467934) (lf 100616656707719) (lf 100616656707719)) (node (lf 1153027620231119008) (lf 116011093688332) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047258149) (lf 1098969576328445964) (lf 7047258149) (lf 7047258149)) (node (lf 3522847) (lf 8560118002699601379364) (lf 3522847) (lf 3522847))) (node (node (lf 59926403964965) (lf 900812290893873192) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302231115) (lf 127558314950704) (lf 5302231115) (lf 5302231115)) (node (lf 16846282987) (lf 140748226936846) (lf 16846282987) (lf 16846282987)) (node (lf 3359067) (lf 9003074050948594499626) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90119) (lf 3473761) (lf 882803388063301680) (lf 90119)) (node (lf 26941055082509) (lf 7822338313941447966760) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772278987) (lf 17181696048) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 1098956382188994574) (lf 1941613) (lf 1941613))) (node (node (lf 2885787659) (lf 774711505823563816) (lf 8707709980683172020280) (lf 2885787659)) (node (lf 4094107685) (lf 7600959378354602573878) (lf 4094107685) (lf 4094107685)) (node (lf 132505178595529) (lf 6936714436824497684488) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419347177) (lf 9002839851673342902292) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10330573028832359645192) (lf 1144019869408149568) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 137451571396778) (lf 109959485063240) (lf 137451571396778) (lf 137451571396778)) (node (lf 761883) (lf 1153051256106614792) (lf 761883) (lf 761883)) (node (lf 2089211) (lf 1062950677867495480) (lf 2089211) (lf 2089211))) (node (node (lf 8486322021408760414342) (lf 8855211861385427648542) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663171) (lf 17181696012) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 846770192460890124) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 7674692301558441803812) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7158066364012550996100) (lf 3244397) (lf 936852081955274800) (lf 7158066364012550996100)) (node (lf 1062952877763674276) (lf 7822239236948668891180) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323589) (lf 1099008065611399276) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057627309) (lf 747685509006147604) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113810124955783) (lf 864785690951942188) (lf 1153029269363392572) (lf 113810124955783)) (node (lf 34638441930791) (lf 954863184882860086) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762089264516544363790356) (lf 1153014972222357512) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9224480056519836713138) (lf 1153055654958497812) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960965571011592206) (lf 1080976073842098252) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823216672799) (lf 954876377143345230) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321749) (lf 81367081844748) (lf 6510321749) (lf 6510321749)) (node (lf 141304358985967) (lf 1098992669026058320) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 57727112224777) (lf 8855337962174994251806) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412634141899923931268) (lf 14966587440) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 134148203610124) (lf 7449927719) (lf 7449927719)) (node (lf 3326257) (lf 801731996492890150) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221798021) (lf 3375485) (lf 1098992666072973360) (lf 13221798021)) (node (lf 130854635782310) (lf 900814489917128748) (lf 130854635782310) (lf 130854635782310)) (node (lf 114912858267791) (lf 1062924286097981448) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194347) (lf 7674584206371291693076) (lf 16175194347) (lf 16175194347))) (node (node (lf 1225023082331226120) (lf 1144021519279570988) (lf 1153051260133146692) (lf 1225023082331226120)) (node (lf 9076653869361651925142) (lf 7822338327135587500096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778263) (lf 8781451894593591590920) (lf 778263) (lf 778263)) (node (lf 2023607) (lf 936839992696242214) (lf 2023607) (lf 2023607))) (node (node (lf 319523) (lf 1144030866671910996) (lf 319523) (lf 319523)) (node (lf 17114325151) (lf 1144046255204073568) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 104464342564876) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3252619) (lf 6567806592340562624548) (lf 3252619) (lf 3252619))) (node (node (lf 828755251310133384) (lf 1144001175227432990) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729796874309) (lf 1044957720103157796) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282128667113555558440) (lf 882808885621522444) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473729) (lf 801734195516145706) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1122313) (lf 819744752982736926) (lf 9002857882564526833714) (lf 1122313)) (node (lf 11289920813158002606098) (lf 954857687324721196) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 5436465225) (lf 765699906710355976) (lf 5436465225) (lf 5436465225)) (node (lf 62129856913489) (lf 936830091722620948) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 116558232961156) (lf 107214598537270) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953526455) (lf 1144019866924875840) (lf 12953526455) (lf 12953526455)) (node (lf 2023623) (lf 8707709954294892953608) (lf 2023623) (lf 2023623)) (node (lf 17248886969) (lf 130852622024752) (lf 17248886969) (lf 17248886969))) (node (node (lf 8412490009117514285188) (lf 1144046259834699888) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197744829) (lf 14161281036) (lf 141300197744829) (lf 141300197744829)) (node (lf 1892515) (lf 1044925280483049484) (lf 1892515) (lf 1892515)) (node (lf 3375385) (lf 1098968476816900132) (lf 3375385) (lf 3375385))) (node (node (lf 15772000427) (lf 9371765736944066543656) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 1098994318964588586) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789159081) (lf 140753058463756) (lf 132506789159081) (lf 132506789159081)) (node (lf 3359055) (lf 8707691958588081111082) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 1098976173398310960) (lf 1106053)) (node (lf 59926672416781) (lf 8855392010868080934952) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388872717) (lf 1098994319501459506) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722466349) (lf 7674692289463813898254) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13624500363) (lf 900827139132686376) (lf 1153035866164822072) (lf 13624500363)) (node (lf 7852204069) (lf 900819989354315830) (lf 7852204069) (lf 7852204069)) (node (lf 131955422773452) (lf 1153011673687425032) (lf 131955422773452) (lf 131955422773452)) (node (lf 1153054011731837160) (lf 1153024868632461332) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 2080595979) (lf 954873085252239432) (lf 2080595979) (lf 2080595979)) (node (lf 8389140541) (lf 1144024264971616328) (lf 8389140541) (lf 8389140541)) (node (lf 104576584825608356753915930) (lf 78068546912268) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 68727329366077) (lf 882808891795603516) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 22542605918217) (lf 8855256897381701435422) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 950352989795991572) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 1044928579017981964) (lf 15638241477) (lf 15638241477)) (node (lf 3326247) (lf 9002866882067200196644) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3211631) (lf 1098981670956531760) (lf 4630585349)) (node (lf 129754989961380) (lf 9371765739143089799212) (lf 129754989961380) (lf 129754989961380)) (node (lf 990906280989769924) (lf 639585914816921608) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8855504637150434525356) (lf 846764700808478740) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1006739465) (lf 918828892922937388) (lf 8707908141265799938108) (lf 1006739465)) (node (lf 93696104730989123407855638) (lf 1144014369366736950) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206549) (lf 882780298319101960) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389566565) (lf 828752502127525924) (lf 8389566565) (lf 8389566565))) (node (node (lf 88521357582479) (lf 954876383787122766) (lf 88521357582479) (lf 88521357582479)) (node (lf 1581247) (lf 1080977167783559246) (lf 1581247) (lf 1581247)) (node (lf 8389369941) (lf 882786895388639244) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099197104318) (lf 1099005863165591656) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 57728185999369) (lf 918821191845249054) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302198343) (lf 129757338665068) (lf 5302198343) (lf 5302198343)) (node (lf 15638257831) (lf 882803388063301644) (lf 15638257831) (lf 15638257831)) (node (lf 3359031) (lf 1044926379994775590) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617319431) (lf 3473789) (lf 1099005860212703280) (lf 2617319431)) (node (lf 35737416605737) (lf 7600977387255553949740) (lf 35737416605737) (lf 35737416605737)) (node (lf 8781650092566125297862) (lf 639585917098639368) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735759) (lf 747678905225494548) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10134659219) (lf 918841538581725238) (lf 8781713142954398154832) (lf 10134659219)) (node (lf 1515577) (lf 9371864829330008408128) (lf 1515577) (lf 1515577)) (node (lf 103367511432038938879508502) (lf 7010591485112017682440) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114783927) (lf 846770199171924010) (lf 17114783927) (lf 17114783927))) (node (node (lf 1368227) (lf 131954482479200) (lf 1368227) (lf 1368227)) (node (lf 17114325151) (lf 1004392885984198664) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457315920) (lf 129753110380556) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326211) (lf 7674611236765148987428) (lf 3326211) (lf 3326211))) (node (node (lf 1044936279962468488) (lf 7527046293573482151976) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 99135164195684672269221896) (lf 950352991003951142) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789404873) (lf 1098981670956531724) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178821) (lf 882798990016774186) (lf 3178821) (lf 3178821)))) (node (node (node (lf 598025) (lf 900827138461597726) (lf 9002947954557074407474) (lf 598025)) (node (lf 16308920467) (lf 1144008871808598060) (lf 16308920467) (lf 16308920467)) (node (lf 53331750395977) (lf 846764700003172360) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695729) (lf 1098959680723877908) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3691241495) (lf 900827140743299136) (lf 3691241495) (lf 3691241495)) (node (lf 12819341491) (lf 7822338331533634011208) (lf 12819341491) (lf 12819341491)) (node (lf 1777753) (lf 7674701293364533772296) (lf 1777753) (lf 1777753)) (node (lf 1153056760913526968) (lf 846774597218435122) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10846928731713944436742) (lf 7084306415907579953182) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 106115557171361) (lf 116009885581324) (lf 106115557171361) (lf 106115557171361)) (node (lf 1990851) (lf 765703198936973324) (lf 1990851) (lf 1990851)) (node (lf 3522841) (lf 7010564478907416199204) (lf 3522841) (lf 3522841))) (node (node (lf 1417261) (lf 7822284270745919422504) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 122607894986800) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449976939) (lf 140753863868428) (lf 7449976939) (lf 7449976939)) (node (lf 3375445) (lf 7674692304856976687146) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 882806686598234160) (lf 1597573)) (node (lf 59927477723149) (lf 92367299018792) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344237589254090412032012) (lf 1062965522885083192) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016382146554406048989228) (lf 8781505941087655018510) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9887797121270128132100) (lf 107213658783784) (lf 8781713129760258621496) (lf 9887797121270128132100)) (node (lf 7852236821) (lf 8855355989767643299894) (lf 7852236821) (lf 7852236821)) (node (lf 679955) (lf 8560036922513145774088) (lf 679955) (lf 679955)) (node (lf 1990771) (lf 9002947938064399990804) (lf 1990771) (lf 1990771))) (node (node (lf 14832607393) (lf 109964250021960) (lf 14832607393) (lf 14832607393)) (node (lf 12953559213) (lf 954875277631717452) (lf 12953559213) (lf 12953559213)) (node (lf 2056413) (lf 936826793187459084) (lf 2056413) (lf 2056413)) (node (lf 14020088513050138345532) (lf 1098981673909780540) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 57727649128487) (lf 7822284265248361283614) (lf 57727649128487) (lf 57727649128487)) (node (lf 112713432342661) (lf 950367283447365652) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 97859890708492) (lf 15906676901) (lf 15906676901)) (node (lf 3244331) (lf 1153049058962374692) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483200005) (lf 3408241) (lf 936856480001851440) (lf 2483200005)) (node (lf 12819193999) (lf 7822284272944942678060) (lf 12819193999) (lf 12819193999)) (node (lf 1062970472298815684) (lf 765686706262343688) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1957999) (lf 1098966279941685268) (lf 1957999) (lf 1957999))) (node (node (lf 5435940873) (lf 954870334929666092) (lf 9003074060844199149628) (lf 5435940873)) (node (lf 101717107957911) (lf 7527172407557188288576) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834406036) (lf 1071931485487235080) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134706416615636) (lf 936838893184614436) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 999887088878010510) (lf 1144027568137027662) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 106115691372703) (lf 1144027563506499662) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810637) (lf 140747420631052) (lf 1810637) (lf 1810637)) (node (lf 17249067201) (lf 140753327358060) (lf 17249067201) (lf 17249067201))) (node (node (lf 128104447402149) (lf 954849988864278558) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893181639) (lf 1004396186398179364) (lf 13893181639) (lf 13893181639)) (node (lf 16577781927) (lf 140749434142732) (lf 16577781927) (lf 16577781927)) (node (lf 3162431) (lf 8707664934791293583398) (lf 3162431) (lf 3162431)))) (node (node (node (lf 11208302727) (lf 3408255) (lf 140753326932016) (lf 11208302727)) (node (lf 7583703085) (lf 918828890305691692) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092016033906830) (lf 7674485120582419595272) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718439) (lf 6936741465019331723284) (lf 17114718439) (lf 17114718439))) (node (node (lf 1220629) (lf 100066497658934) (lf 8781713156148537688168) (lf 1220629)) (node (lf 35737953558569) (lf 927847084676726848) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023641) (lf 8707691939896383438856) (lf 2023641) (lf 2023641)) (node (lf 17249001705) (lf 97867272699952) (lf 17249001705) (lf 17249001705))) (node (node (lf 3020234789) (lf 13087244384) (lf 3020234789) (lf 3020234789)) (node (lf 35738356228145) (lf 122604673695752) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892581) (lf 765702099425329164) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 801730896981262372) (lf 3244301) (lf 3244301))) (node (node (lf 1342130966025822242) (lf 8855211866882985787432) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 128106595147973) (lf 116009885630506) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145189) (lf 1071964470836232204) (lf 16175145189) (lf 16175145189)) (node (lf 3342661) (lf 1098971775351783466) (lf 3342661) (lf 3342661)))) (node (node (node (lf 92368171745412) (lf 89620801650718) (lf 1153049059901898802) (lf 92368171745412)) (node (lf 3825623061) (lf 7379562420672666271798) (lf 3825623061) (lf 3825623061)) (node (lf 6510223437) (lf 1044923083607834632) (lf 6510223437) (lf 6510223437)) (node (lf 13577312605488242360368) (lf 7231925398996240449556) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12282224791) (lf 954868685058244672) (lf 12282224791) (lf 12282224791)) (node (lf 16845873323) (lf 8855365006862502707272) (lf 16845873323) (lf 16845873323)) (node (lf 6510288969) (lf 8560226073697495678984) (lf 6510288969) (lf 6510288969)) (node (lf 1153055660596461752) (lf 1062947379332612146) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 12282306727) (lf 756691607138664478) (lf 12282306727) (lf 12282306727)) (node (lf 869299194305118368) (lf 116010422517772) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315726437) (lf 882796790993436684) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 1153019372147982372) (lf 3440927) (lf 3440927))) (node (node (lf 59926672416811) (lf 9371810772940340330536) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769480) (lf 116012436029488) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846266603) (lf 846764700405825550) (lf 16846266603) (lf 16846266603)) (node (lf 3539285) (lf 8707746001783609655338) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 1071957873766367280) (lf 1597575)) (node (lf 130303739125925) (lf 7084369473998944649260) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114897932) (lf 1098994320709419076) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873069) (lf 1153035863346249742) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671480971) (lf 819749701120606252) (lf 8707718990081450033212) (lf 10671480971)) (node (lf 11363716799950563344404) (lf 8855364996966898057270) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 1728659) (lf 6789167505832317108232) (lf 1728659) (lf 1728659)) (node (lf 16443662515) (lf 1153049057888632852) (lf 16443662515) (lf 16443662515))) (node (node (lf 120958896832660) (lf 954875282128011340) (lf 120958896832660) (lf 120958896832660)) (node (lf 1564735) (lf 1080976068271931468) (lf 1564735) (lf 1564735)) (node (lf 2056403) (lf 87970862497804) (lf 2056403) (lf 2056403)) (node (lf 14093884496544902398014) (lf 140750643003460) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 26940786647049) (lf 9371810767442782191646) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111747289221) (lf 140752454844436) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074085041038983332) (lf 107756703318028) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3506477) (lf 1153055656032239652) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 140750642249776) (lf 11074084997)) (node (lf 16040583335) (lf 9371810775139363586092) (lf 16040583335) (lf 16040583335)) (node (lf 100949364644900102929465358) (lf 846751500762972168) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503584177088541573222) (lf 6567779561946705330196) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 5436219405) (lf 1080971124496269356) (lf 8707800059272789360708) (lf 5436219405)) (node (lf 101717107859607) (lf 8855337980866691924032) (lf 101717107859607) (lf 101717107859607)) (node (lf 974937) (lf 7231925392399170682888) (lf 974937) (lf 974937)) (node (lf 8523800631) (lf 1098968479770247204) (lf 8523800631) (lf 8523800631))) (node (node (lf 999903581552427150) (lf 116561319559252) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12819292319) (lf 1080980467123880020) (lf 12819292319) (lf 12819292319)) (node (lf 778271) (lf 10737811468) (lf 778271) (lf 778271)) (node (lf 3187075) (lf 6789149506826970382372) (lf 3187075) (lf 3187075))) (node (node (lf 101716168319113) (lf 1080950779504492574) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893165191) (lf 950360687451242532) (lf 13893165191) (lf 13893165191)) (node (lf 57731139051561) (lf 1044936275599491084) (lf 57731139051561) (lf 57731139051561)) (node (lf 3350935) (lf 8707709970787567370278) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3539327) (lf 8707691962986127622194) (lf 13355835527)) (node (lf 7583834161) (lf 927836089560449068) (lf 7583834161) (lf 7583834161)) (node (lf 62127843434573) (lf 7674512142180183867400) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 801722100888240148) (lf 1974385) (lf 1974385))) (node (node (lf 5704425477) (lf 1080963977066709046) (lf 1153055660595642472) (lf 5704425477)) (node (lf 532537) (lf 954868682440998976) (lf 532537) (lf 532537)) (node (lf 1728663) (lf 7010609499510527197192) (lf 1728663) (lf 1728663)) (node (lf 17248985273) (lf 107762877497392) (lf 17248985273) (lf 17248985273))) (node (node (lf 125905692598437) (lf 131954482577520) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441187619047702584) (lf 950362884595482632) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 846766893925957644) (lf 1876131) (lf 1876131)) (node (lf 3440913) (lf 882795691481890852) (lf 3440913) (lf 3440913))) (node (node (lf 1417387) (lf 7822239234749645635624) (lf 1417387) (lf 1417387)) (node (lf 128107132035269) (lf 950362886877184042) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241449) (lf 140751447654412) (lf 15638241449) (lf 15638241449)) (node (lf 3391821) (lf 8707664936990316838954) (lf 3391821) (lf 3391821)))) (node (node (node (lf 109962438189190) (lf 89620801880094) (lf 1153055656971763762) (lf 109962438189190)) (node (lf 7852236851) (lf 864791190456238134) (lf 7852236851) (lf 7852236851)) (node (lf 7583965257) (lf 140748226887688) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107217) (lf 9002812830075578630164) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3825377289) (lf 1080969474624847936) (lf 3825377289) (lf 3825377289)) (node (lf 16845791403) (lf 8855392028460266979400) (lf 16845791403) (lf 16845791403)) (node (lf 1777877) (lf 1153035862943596552) (lf 1777877) (lf 1777877)) (node (lf 8523833459) (lf 855785095008075832) (lf 8523833459) (lf 8523833459))) (node (node (lf 127005875314855) (lf 7379472335485979164702) (lf 127005875314855) (lf 127005875314855)) (node (lf 1597507) (lf 122608163454988) (lf 1597507) (lf 1597507)) (node (lf 7852630117) (lf 140748628738060) (lf 7852630117) (lf 7852630117)) (node (lf 3178789) (lf 8707691955289546227748) (lf 3178789) (lf 3178789))) (node (node (lf 33538124898317) (lf 8855337967672552390696) (lf 33538124898317) (lf 33538124898317)) (node (lf 7181279307) (lf 130856044576816) (lf 7181279307) (lf 7181279307)) (node (lf 16040943819) (lf 738668407435853838) (lf 16040943819) (lf 16040943819)) (node (lf 3318163) (lf 1153051258388316202) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548871) (lf 3490145) (lf 1044932977064558640) (lf 548871)) (node (lf 59926672416805) (lf 918826689403387944) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893197963) (lf 950360688390766642) (lf 13893197963) (lf 13893197963)) (node (lf 68726792478797) (lf 140747018207246) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 2885804043) (lf 878296496611885096) (lf 9002857885863061717048) (lf 2885804043)) (node (lf 4094107669) (lf 7822320307239519846454) (lf 4094107669) (lf 4094107669)) (node (lf 132505178579145) (lf 7674584199774221926408) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856721) (lf 1153022669609173012) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1261056277933637640) (lf 1144021520621748288) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 137451705614506) (lf 1144024264971386952) (lf 137451705614506) (lf 137451705614506)) (node (lf 1007691) (lf 1153052355618258952) (lf 1007691) (lf 1007691)) (node (lf 2056435) (lf 1098979474886524984) (lf 2056435) (lf 2056435))) (node (node (lf 1384489) (lf 774706005648179230) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 122606285078542) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 855777391849848844) (lf 6778560549) (lf 6778560549)) (node (lf 3162407) (lf 8707709969688055742500) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3309933) (lf 1044938474622779440) (lf 1089541)) (node (lf 129753983303844) (lf 819749696624312364) (lf 129753983303844) (lf 129753983303844)) (node (lf 130306960662733) (lf 140753462091886) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307497500845) (lf 87970862727188) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13892706439) (lf 878307491996762156) (lf 8707800054874742849596) (lf 13892706439)) (node (lf 34638307680295) (lf 9371900852629469298742) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632852) (lf 801715503818473480) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 765702107344224292) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777399830) (lf 112161125793868) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1432213955031851062) (lf 8855392031758801862734) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 6510321741) (lf 801722100888010764) (lf 6510321741) (lf 6510321741)) (node (lf 141304358985919) (lf 140751448309840) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 31339370061833) (lf 900806795214782494) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670170696942895236) (lf 122607493185586) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 17180262412) (lf 16040927463) (lf 16040927463)) (node (lf 3277107) (lf 828753594659766310) (lf 3277107) (lf 3277107)))) (node (node (node (lf 882795696851320965) (lf 3391869) (lf 140751447654448) (lf 882795696851320965)) (node (lf 130853293572238) (lf 8855337969871575646252) (lf 130853293572238) (lf 130853293572238)) (node (lf 131405666967695) (lf 1098953083653816328) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735783) (lf 8707601874500905631764) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1225023082331209736) (lf 864791194952532022) (lf 8707908152260916215888) (lf 1225023082331209736)) (node (lf 9076626847213796245654) (lf 918839883542921280) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974919) (lf 9002812823478508863496) (lf 974919) (lf 974919)) (node (lf 17114783987) (lf 1098969579281874982) (lf 17114783987) (lf 17114783987))) (node (node (lf 352291) (lf 131948912312355) (lf 352291) (lf 352291)) (node (lf 12819292319) (lf 139646433460320) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517712) (lf 107762877497356) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260675) (lf 6789167521225479897124) (lf 3260675) (lf 3260675))) (node (node (lf 1044936279962468516) (lf 6715389554328785485864) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535120437257) (lf 1098994318561935396) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960348811304) (lf 936852081955274764) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3506497) (lf 828755793683021866) (lf 3506497) (lf 3506497)))) (node (node (node (lf 73735) (lf 878301993499017246) (lf 1153024870645727282) (lf 73735)) (node (lf 12282388627) (lf 9371900847131911159852) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192783) (lf 87970057420808) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913457) (lf 1044916484390125588) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1237015) (lf 1144014371850010678) (lf 1237015) (lf 1237015)) (node (lf 12416639145) (lf 1080969472007602240) (lf 12416639145) (lf 12416639145)) (node (lf 1630359) (lf 8781496930589865377800) (lf 1630359) (lf 1630359)) (node (lf 17248755897) (lf 134151156957232) (lf 17248755897) (lf 17248755897))) (node (node (lf 1026913085091496068) (lf 139648916504700) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115691389089) (lf 14966587404) (lf 106115691389089) (lf 106115691389089)) (node (lf 1990891) (lf 1062939679260966924) (lf 1990891) (lf 1990891)) (node (lf 3408153) (lf 140748494602276) (lf 3408153) (lf 3408153))) (node (node (lf 1400971) (lf 7379562412976084877352) (lf 1400971) (lf 1400971)) (node (lf 128107668971721) (lf 140751649718314) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638012073) (lf 1099008059235991564) (lf 15638012073) (lf 15638012073)) (node (lf 3440975) (lf 9002839863767970807850) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1138821) (lf 3195235) (lf 140749434142768) (lf 1138821)) (node (lf 33538124849165) (lf 954855488301465640) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928820162573) (lf 140751649783858) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792429645) (lf 8707709957593427836942) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 111062084075659) (lf 918841537642201128) (lf 8707908139066776682552) (lf 111062084075659)) (node (lf 7852204053) (lf 9371846809433940754486) (lf 7852204053) (lf 7852204053)) (node (lf 131955422773448) (lf 747672308155727880) (lf 131955422773448) (lf 131955422773448)) (node (lf 1085498367919587536) (lf 8707718968091217477652) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1270031589404983306) (lf 109962102308936) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 68723839311917) (lf 7822347340931912024140) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827037) (lf 828740400519954444) (lf 1827037) (lf 1827037)) (node (lf 14020088513050675347548) (lf 936852087324147772) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 57727112241189) (lf 819742001921966110) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115943859833552900) (lf 116008409235476) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 1062942977795899404) (lf 15638241445) (lf 15638241445)) (node (lf 3424553) (lf 8707800041680603316260) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 140750105313328) (lf 1409392645)) (node (lf 12819194023) (lf 7379562415175108132908) (lf 12819194023) (lf 12819194023)) (node (lf 1062963875027697860) (lf 666607512983797768) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1080994218401956012) (lf 882793497827508244) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 3288457229) (lf 918841537910636588) (lf 8781695117560772362300) (lf 3288457229)) (node (lf 93696104730989123407757334) (lf 1080963974449463350) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470204565) (lf 936823494652854280) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566549) (lf 846766900637040676) (lf 8389566549) (lf 8389566549))) (node (node (lf 105014166282391) (lf 113262784675918) (lf 105014166282391) (lf 105014166282391)) (node (lf 12953575583) (lf 113258019946574) (lf 12953575583) (lf 12953575583)) (node (lf 8389369933) (lf 1044916484389896204) (lf 8389369933) (lf 8389369933)) (node (lf 9445881518900173848766) (lf 140753058922600) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 89462576903014139050622984) (lf 918821193724297246) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 6912811079) (lf 17181597856) (lf 6912811079) (lf 6912811079)) (node (lf 16577847527) (lf 1044932977064558604) (lf 16577847527) (lf 16577847527)) (node (lf 3424567) (lf 1062940778772693030) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617368583) (lf 3506557) (lf 140753058463792) (lf 2617368583)) (node (lf 3288703017) (lf 7822338316140471222316) (lf 3288703017) (lf 3288703017)) (node (lf 8191291231262545068174) (lf 6789041405042750504968) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114734831) (lf 765693303735009300) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013707411) (lf 927848737836482614) (lf 1153051260938453072) (lf 12013707411)) (node (lf 4362543159) (lf 7822347334334842257472) (lf 4362543159) (lf 4362543159)) (node (lf 1777875) (lf 7231952413996934955016) (lf 1777875) (lf 1777875)) (node (lf 16577781943) (lf 936842191719497770) (lf 16577781943) (lf 16577781943))) (node (node (lf 1400995) (lf 8322285603) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 1004393985495842824) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 130852622024716) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 8707628904894762926116) (lf 3350935) (lf 3350935))) (node (node (lf 1044936279962452104) (lf 7600833269868454576168) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 99135754527527676485877768) (lf 122606686961702) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257865) (lf 140750105313292) (lf 15638257865) (lf 15638257865)) (node (lf 3195205) (lf 936842186350526506) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4899282953) (lf 918841536971112478) (lf 1153035865762168882) (lf 4899282953)) (node (lf 1089971177395601554) (lf 1080958476891324460) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62127843418185) (lf 855771899257929736) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722499121) (lf 140747420860436) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671546515) (lf 918839888039215168) (lf 10671546515) (lf 10671546515)) (node (lf 12819341483) (lf 918844281589432392) (lf 12819341483) (lf 12819341483)) (node (lf 6510288981) (lf 9002866866674037407752) (lf 6510288981) (lf 6510288981)) (node (lf 1153056760913395896) (lf 882803394237464626) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10847144912192706764834) (lf 7822176178857304195102) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 141300197728441) (lf 122606955347980) (lf 141300197728441) (lf 141300197728441)) (node (lf 1597603) (lf 91262686642188) (lf 1597603) (lf 1597603)) (node (lf 3244315) (lf 7674647265562168016932) (lf 3244315) (lf 3244315))) (node (node (lf 26941055131685) (lf 864783493874843688) (lf 26941055131685) (lf 26941055131685)) (node (lf 7969930299079227113608) (lf 116011093688368) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315742763) (lf 8707529813608332689422) (lf 7315742763) (lf 7315742763)) (node (lf 3391829) (lf 8707709972986590625834) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 936849882931986480) (lf 1138823)) (node (lf 90673421238059478307651620) (lf 1144006672785342504) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827885064449117683724) (lf 1062972119954849848) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 110016824868412175078228012) (lf 1153029266276384782) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1171471) (lf 1080971124227833896) (lf 9003074058645175894072) (lf 1171471)) (node (lf 7852040213) (lf 918834387863830582) (lf 7852040213) (lf 7852040213)) (node (lf 1745107) (lf 1153012773199069192) (lf 1745107) (lf 1745107)) (node (lf 7852679219) (lf 1153035863748902932) (lf 7852679219) (lf 7852679219))) (node (node (lf 14832607381) (lf 1144024269602144328) (lf 14832607381) (lf 14832607381)) (node (lf 1581245) (lf 8855392030659290234956) (lf 1581245) (lf 1581245)) (node (lf 1827019) (lf 1062927584632881164) (lf 1827019) (lf 1827019)) (node (lf 14020088509751603462204) (lf 140750106132540) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 57728185999399) (lf 864777996316704798) (lf 57728185999399) (lf 57728185999399)) (node (lf 125908377215173) (lf 1004410478975811604) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547845) (lf 101158828245004) (lf 16443547845) (lf 16443547845)) (node (lf 3260715) (lf 9003074047650059616292) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630683653) (lf 3457393) (lf 1044942872669356080) (lf 4630683653)) (node (lf 16040583339) (lf 864785692898099244) (lf 16040583339) (lf 16040583339)) (node (lf 1695823) (lf 74770012012552) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 140748226986004) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5436219407) (lf 94568939520044) (lf 1153051259596275772) (lf 5436219407)) (node (lf 135802102669491) (lf 7600959383852160712768) (lf 135802102669491) (lf 135802102669491)) (node (lf 9002984002601856041108) (lf 1098953083654111240) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023543) (lf 1044925284241702948) (lf 2023543) (lf 2023543))) (node (node (lf 999903581619609750) (lf 116554675683363) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12953575583) (lf 1080980466318442580) (lf 12953575583) (lf 12953575583)) (node (lf 794719) (lf 90170691190796) (lf 794719) (lf 794719)) (node (lf 17248952513) (lf 140753461575790) (lf 17248952513) (lf 17248952513))) (node (node (lf 101716168335497) (lf 8855392005370522796062) (lf 101716168335497) (lf 101716168335497)) (node (lf 15503794375) (lf 116009482977316) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 846777889042399244) (lf 15503777959) (lf 15503777959)) (node (lf 3211583) (lf 8560118003799113007142) (lf 3211583) (lf 3211583)))) (node (node (node (lf 13355786375) (lf 3441023) (lf 140753461166128) (lf 13355786375)) (node (lf 4362477609) (lf 9371864818334892130348) (lf 4362477609) (lf 4362477609)) (node (lf 1712209) (lf 1152999579059339272) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 8707628896098669903892) (lf 16040911055) (lf 16040911055))) (node (node (lf 172051) (lf 100062001127478) (lf 9003074085033454960744) (lf 172051)) (node (lf 4362543159) (lf 9371873836529263165504) (lf 4362543159) (lf 4362543159)) (node (lf 1777815) (lf 8781478916191355863048) (lf 1777815) (lf 1777815)) (node (lf 17249001657) (lf 101165807632432) (lf 17249001657) (lf 17249001657))) (node (node (lf 3020201989) (lf 139648916504672) (lf 3020201989) (lf 3020201989)) (node (lf 35738222010417) (lf 1004400582565707784) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925349) (lf 90163174998028) (lf 1925349) (lf 1925349)) (node (lf 3293453) (lf 828752495148138532) (lf 3293453) (lf 3293453))) (node (node (lf 10994736873683535806474) (lf 774711503206318120) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 110514274869385) (lf 122606955397162) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388489) (lf 1098986069003108364) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375433) (lf 140748897255466) (lf 3375433) (lf 3375433)))) (node (node (node (lf 109960357789828) (lf 107212987695134) (lf 8781713126461723738162) (lf 109960357789828)) (node (lf 7852204083) (lf 7527136373262611120182) (lf 7852204083) (lf 7852204083)) (node (lf 7583965261) (lf 1062937482117349384) (lf 7583965261) (lf 7583965261)) (node (lf 13577312604388730732592) (lf 7674647256766074994708) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12282159239) (lf 954870336271843392) (lf 12282159239) (lf 12282159239)) (node (lf 12819259563) (lf 927851482723237960) (lf 12819259563) (lf 12819259563)) (node (lf 794713) (lf 8707800026287440527368) (lf 794713) (lf 794713)) (node (lf 2056315) (lf 1098976176351641650) (lf 2056315) (lf 2056315))) (node (node (lf 11342766215) (lf 9371702681051725103134) (lf 11342766215) (lf 11342766215)) (node (lf 1153027620231151800) (lf 116010825220108) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 1044926379994693644) (lf 7852597349) (lf 7852597349)) (node (lf 3473695) (lf 6936804524210208047140) (lf 3473695) (lf 3473695))) (node (node (lf 33538124898341) (lf 7600959370658021179432) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443753096) (lf 122609505796144) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726091) (lf 936836692953399310) (lf 15906726091) (lf 15906726091)) (node (lf 3359063) (lf 8707800044979138199594) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 1098979471933243440) (lf 1204363)) (node (lf 130304812884139) (lf 7379517379178834346028) (lf 130304812884139) (lf 130304812884139)) (node (lf 114912724082885) (lf 1062965524495695952) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307900154029) (lf 1153051256509267982) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113810124955787) (lf 878301994438541356) (lf 9002866895261339729980) (lf 113810124955787)) (node (lf 1499191) (lf 927841587118587958) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 6936741458422261956616) (lf 1744981) (lf 1744981)) (node (lf 16846348531) (lf 8781713109969049321492) (lf 16846348531) (lf 16846348531))) (node (node (lf 14765490336) (lf 954875276826345539) (lf 14765490336) (lf 14765490336)) (node (lf 35738356211743) (lf 112158508318796) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056395) (lf 738671705165299724) (lf 2056395) (lf 2056395)) (node (lf 14093884496544365527102) (lf 1044949473497514064) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 57727649128485) (lf 7600959365160463040542) (lf 57727649128485) (lf 57727649128485)) (node (lf 125907840311429) (lf 116009483894820) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 114354578391052) (lf 1892455) (lf 1892455)) (node (lf 3178801) (lf 765703199339659302) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 1044949469739221040) (lf 13221568645)) (node (lf 16040386703) (lf 7527172396562072010796) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644900102929432590) (lf 855758700151930888) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13503521126143666995278) (lf 6789140490831622602772) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 5436219401) (lf 94568939749420) (lf 1153035866970128452) (lf 5436219401)) (node (lf 135802505322675) (lf 900825486912454720) (lf 135802505322675) (lf 135802505322675)) (node (lf 729111) (lf 7674647250169005228040) (lf 729111) (lf 729111)) (node (lf 2023667) (lf 140748495519780) (lf 2023667) (lf 2023667))) (node (node (lf 12953329823) (lf 1080980471888609364) (lf 12953329823) (lf 12953329823)) (node (lf 17114325175) (lf 9372026969911710318676) (lf 17114325175) (lf 17114325175)) (node (lf 1827023) (lf 97867272699916) (lf 1827023) (lf 1827023)) (node (lf 3195139) (lf 8560036937906308562980) (lf 3195139) (lf 3195139))) (node (node (lf 128105521160357) (lf 86869740879902) (lf 128105521160357) (lf 128105521160357)) (node (lf 15503777927) (lf 1004403882979688484) (lf 15503777927) (lf 15503777927)) (node (lf 13282160193960349040712) (lf 1062950674377408524) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375425) (lf 1153024869840420902) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208417415) (lf 13087244323) (lf 9002839868166017318962) (lf 11208417415)) (node (lf 11216124835161333661736) (lf 9371873825534146887724) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 5436465229) (lf 8707529810309797806088) (lf 5436465229) (lf 5436465229)) (node (lf 62129856946281) (lf 828743699055116308) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 696341) (lf 1080963973643788342) (lf 1153052362329145452) (lf 696341)) (node (lf 466985) (lf 9371900858127027437632) (lf 466985) (lf 466985)) (node (lf 1827015) (lf 7231970428395444469768) (lf 1827015) (lf 1827015)) (node (lf 16443580601) (lf 114359947362352) (lf 16443580601) (lf 16443580601))) (node (node (lf 125905424130181) (lf 1144046255204073507) (lf 125905424130181) (lf 125905424130181)) (node (lf 1441187619047702576) (lf 950373879711924232) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925351) (lf 855774093314916364) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 936838887815643172) (lf 3457297) (lf 3457297))) (node (node (lf 11611234443) (lf 819747497601056808) (lf 11611234443) (lf 11611234443)) (node (lf 114912455598217) (lf 950367284923760682) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108474212521) (lf 1062977062656868364) (lf 128108474212521) (lf 128108474212521)) (node (lf 3440973) (lf 9002812842170206535722) (lf 3440973) (lf 3440973)))) (node (node (node (lf 109962438189188) (lf 107212987924510) (lf 7010609525898806263864) (lf 109962438189188)) (node (lf 3422855189) (lf 8855301946572114755638) (lf 3422855189) (lf 3422855189)) (node (lf 7584096337) (lf 6125057697579801018376) (lf 7584096337) (lf 7584096337)) (node (lf 141303419363561) (lf 1153019371074240532) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1261038683465875464) (lf 1080971125838446656) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 104466222563498) (lf 954873080487510088) (lf 104466222563498) (lf 104466222563498)) (node (lf 1777865) (lf 8707908112678497615880) (lf 1777865) (lf 1777865)) (node (lf 8523833451) (lf 882806692772347960) (lf 8523833451) (lf 8523833451))) (node (node (lf 15503646887) (lf 7527046288075924013086) (lf 15503646887) (lf 15503646887)) (node (lf 565315) (lf 116012436029452) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 93461709930508) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 9002839860469435924516) (lf 3195173) (lf 3195173))) (node (node (lf 59927477723179) (lf 900812292772921384) (lf 59927477723179) (lf 59927477723179)) (node (lf 13893214411) (lf 130856849883184) (lf 13893214411) (lf 13893214411)) (node (lf 16040943787) (lf 1153011674090078222) (lf 16040943787) (lf 16040943787)) (node (lf 3375457) (lf 1153055656434892842) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 548875) (lf 3514795) (lf 1062947375842476080) (lf 548875)) (node (lf 33538393350157) (lf 918826691282436136) (lf 33538393350157) (lf 33538393350157)) (node (lf 8634004080183119200394) (lf 950362887414054962) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930637) (lf 8707664921597154050062) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476787339) (lf 864783498371137576) (lf 1153024871048380472) (lf 11476787339)) (node (lf 7852236857) (lf 900819987475267638) (lf 7852236857) (lf 7852236857)) (node (lf 1080978823360118984) (lf 8560027915313891016712) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 141303419347153) (lf 8707709960891962720276) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1261056277933621256) (lf 918844288233209928) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1548349) (lf 1080973870054113352) (lf 1548349) (lf 1548349)) (node (lf 614427) (lf 1153055654153191432) (lf 614427) (lf 614427)) (node (lf 2056427) (lf 140749837697080) (lf 2056427) (lf 2056427))) (node (node (lf 26940786663461) (lf 9371720695450234617886) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734412161093) (lf 1004417075643023374) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 882798990016725004) (lf 15906709733) (lf 15906709733)) (node (lf 3211559) (lf 9002857874867945439268) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3342701) (lf 1062952873400696880) (lf 872488965)) (node (lf 129754989961386) (lf 8855256905078282829868) (lf 129754989961386) (lf 129754989961386)) (node (lf 130306960629957) (lf 140753864646772) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994218402152652) (lf 801728704534691860) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 13892837519) (lf 900827139401121836) (lf 9002947960054632546364) (lf 13892837519)) (node (lf 93694038668630720082395158) (lf 1080963973644025910) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771141) (lf 828737101985349640) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389566579) (lf 90170691289124) (lf 8389566579) (lf 8389566579))) (node (node (lf 10551960982613777399822) (lf 112163273277516) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1432213954964668446) (lf 954876379022393422) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 8389402717) (lf 828743699054886924) (lf 8389402717) (lf 8389402717)) (node (lf 9445881521099734106334) (lf 1062977066146562152) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 57728186064937) (lf 9371846796239801221150) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412670172895966150788) (lf 122607895838776) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 828760191729549324) (lf 16577798375) (lf 16577798375)) (node (lf 3391797) (lf 846767993437683750) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1105927) (lf 3416479) (lf 1062977062656868400) (lf 1105927)) (node (lf 130854635782286) (lf 900814491796176940) (lf 130854635782286) (lf 130854635782286)) (node (lf 113813078204559) (lf 140746615259144) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192058063) (lf 9002749779680795328532) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3422724115) (lf 878307492667850806) (lf 8781695128555888640080) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 8855355995265201438784) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 581655) (lf 1153019370268934152) (lf 581655) (lf 581655)) (node (lf 16577880247) (lf 140748629737510) (lf 16577880247) (lf 16577880247))) (node (node (lf 417827) (lf 131952334995552) (lf 417827) (lf 417827)) (node (lf 17114325175) (lf 1144046255204171888) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457348696) (lf 114359947362316) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3285391) (lf 6936741473815424745508) (lf 3285391) (lf 3285391))) (node (node (lf 1044928033423917192) (lf 7084324435803647606824) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259970569) (lf 140751649669156) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960214593576) (lf 1044938474622779404) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3522881) (lf 846770192460939306) (lf 3522881) (lf 3522881)))) (node (node (node (lf 73733) (lf 864780749256523806) (lf 9002866889763781591090) (lf 73733)) (node (lf 16308953267) (lf 1080958476085887020) (lf 16308953267) (lf 16308953267)) (node (lf 6510223439) (lf 801728703729385480) (lf 6510223439) (lf 6510223439)) (node (lf 62129856716849) (lf 1062930883168043028) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 253975) (lf 1144021519950659638) (lf 253975) (lf 253975)) (node (lf 12953526441) (lf 9372026958916594040896) (lf 12953526441) (lf 12953526441)) (node (lf 2023575) (lf 9002857859474782650376) (lf 2023575) (lf 2023575)) (node (lf 15638143161) (lf 17181179952) (lf 15638143161) (lf 15638143161))) (node (node (lf 1026915284114751620) (lf 139651063988348) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 141300197744825) (lf 116009482878988) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925315) (lf 1098968476816801804) (lf 1925315) (lf 1925315)) (node (lf 3424537) (lf 6789203550022498926628) (lf 3424537) (lf 3424537))) (node (node (lf 1925291) (lf 7527136365566029725736) (lf 1925291) (lf 1925291)) (node (lf 119311039013001) (lf 140752455024682) (lf 119311039013001) (lf 119311039013001)) (node (lf 8855486620552901755048) (lf 140753326931980) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3457359) (lf 1153022671085568042) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204357) (lf 3228003) (lf 846777889042399280) (lf 1204357)) (node (lf 59927477723173) (lf 9371900844932887904296) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928551661581) (lf 140752455090226) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 1153024868229808142) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5167489035) (lf 927848736896958504) (lf 8781695115361749106744) (lf 5167489035)) (node (lf 4093943829) (lf 7822338321638029361206) (lf 4093943829) (lf 4093943829)) (node (lf 131955422757064) (lf 6936723444023752441864) (lf 131955422757064) (lf 131955422757064)) (node (lf 1153054011731804368) (lf 8707745989688981749780) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12684894357) (lf 109964249792584) (lf 12684894357) (lf 12684894357)) (node (lf 8389107757) (lf 927853679867445324) (lf 8389107757) (lf 8389107757)) (node (lf 1810643) (lf 846754799297871884) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675347516) (lf 1044938478381236284) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 31339370061863) (lf 7379562407478526738462) (lf 31339370061863) (lf 31339370061863)) (node (lf 117111747322053) (lf 950357387842568212) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 1098971775351734284) (lf 16443613413) (lf 16443613413)) (node (lf 3162411) (lf 9002947946860493013028) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3342703) (lf 936853181466918960) (lf 2483134469)) (node (lf 11476983951) (lf 7527136367765052981292) (lf 11476983951) (lf 11476983951)) (node (lf 1062970472298815690) (lf 87970057125896) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1067481769849749676) (lf 1044923084413141012) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5435940877) (lf 927848737165393964) (lf 1153049060572987452) (lf 5435940877)) (node (lf 105015777091763) (lf 9372026953419035902006) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002018649834406084) (lf 1044909887320358920) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662549) (lf 855774099891798052) (lf 16443662549) (lf 16443662549))) (node (node (lf 105014166282383) (lf 1080977173353726030) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114341567) (lf 1144027563506270286) (lf 17114341567) (lf 17114341567)) (node (lf 14832804045) (lf 1062930883167813644) (lf 14832804045) (lf 14832804045)) (node (lf 9408965512754617893054) (lf 1071986464424575084) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 101716168335525) (lf 927828391100006430) (lf 101716168335525) (lf 101716168335525)) (node (lf 4899528711) (lf 1004393987374891044) (lf 4899528711) (lf 4899528711)) (node (lf 16040911047) (lf 1062947375842476044) (lf 16040911047) (lf 16040911047)) (node (lf 3506487) (lf 1098969576328527910) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9597689991) (lf 3359103) (lf 1071986461069115440) (lf 9597689991)) (node (lf 4362477613) (lf 918828888426643500) (lf 4362477613) (lf 4362477613)) (node (lf 8781650092566125297806) (lf 6936615357632695353352) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194319) (lf 6567806583544469602324) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 954870335600754742) (lf 1153052360450097232) (lf 12013723795)) (node (lf 3825655849) (lf 927847082797678656) (lf 3825655849) (lf 3825655849)) (node (lf 1827033) (lf 7674674271766769500168) (lf 1827033) (lf 1827033)) (node (lf 17249001717) (lf 1062942981286101034) (lf 17249001717) (lf 17249001717))) (node (node (lf 1466531) (lf 10939760736) (lf 1466531) (lf 1466531)) (node (lf 35738356260921) (lf 950352988990685192) (lf 35738356260921) (lf 35738356260921)) (node (lf 876647) (lf 134151156957196) (lf 876647) (lf 876647)) (node (lf 3547567) (lf 9002776810074652622884) (lf 3547567) (lf 3547567))) (node (node (lf 1400875) (lf 7822194198753371848744) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485861384) (lf 1004403883113906214) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257833) (lf 936853181466918924) (lf 15638257833) (lf 15638257833)) (node (lf 3227973) (lf 1044928579018031146) (lf 3227973) (lf 3227973)))) (node (node (node (lf 110512261111943) (lf 927848736225869854) (lf 8707908135768241799218) (lf 110512261111943)) (node (lf 4094107699) (lf 9372026947921477763116) (lf 4094107699) (lf 4094107699)) (node (lf 5436448841) (lf 882793497022201864) (lf 5436448841) (lf 5436448841)) (node (lf 62129454063665) (lf 6789203541226405904404) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12282159251) (lf 918841539252813888) (lf 12282159251) (lf 12282159251)) (node (lf 12685041835) (lf 8855355999663247949896) (lf 12685041835) (lf 12685041835)) (node (lf 5973385289) (lf 7674728314962298044424) (lf 5973385289) (lf 5973385289)) (node (lf 1108019664322756792) (lf 936846589766008882) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 10847144904496058220550) (lf 756691605259616286) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 141300197728417) (lf 14160363532) (lf 141300197728417) (lf 141300197728417)) (node (lf 8929278100447367282850) (lf 801731996492808204) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 8707664933691781955620) (lf 3359007) (lf 3359007))) (node (node (lf 33538393350187) (lf 8855301938875533361192) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560226109437932765320) (lf 122608163455024) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449960491) (lf 738678309348737038) (lf 7449960491) (lf 7449960491)) (node (lf 3424597) (lf 9002857878166480322602) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 1044936275599491120) (lf 1204359)) (node (lf 90673421238057828838834188) (lf 1080956277868068904) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114947084) (lf 1098994319904112696) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016824881924623227781164) (lf 8707800029585975410702) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 2080497675) (lf 107213659013160) (lf 1153051259327840312) (lf 2080497675)) (node (lf 11363716799950966112292) (lf 7822347328837284118582) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1728707) (lf 765686706665242632) (lf 1728707) (lf 1728707)) (node (lf 16577896691) (lf 8707908119275567382548) (lf 16577896691) (lf 16577896691))) (node (node (lf 12617777300) (lf 927853686511222860) (lf 12617777300) (lf 12617777300)) (node (lf 1548461) (lf 954875279510765644) (lf 1548461) (lf 1548461)) (node (lf 2056415) (lf 1098956382188716044) (lf 2056415) (lf 2056415)) (node (lf 2089087) (lf 936853186835775550) (lf 2089087) (lf 2089087))) (node (node (lf 57727112241161) (lf 8855301933377975222302) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111478853765) (lf 1044957719029415956) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 103358119936012) (lf 16443547813) (lf 16443547813)) (node (lf 3326251) (lf 1153051257985663012) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 1062957271447273520) (lf 4630814725)) (node (lf 16040419471) (lf 8855301941074556616748) (lf 16040419471) (lf 16040419471)) (node (lf 100949364644900102929465414) (lf 801715503818178568) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438324303) (lf 6272631656766815633428) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288440841) (lf 107213927219244) (lf 1153052359107919932) (lf 3288440841)) (node (lf 105015777091735) (lf 7822320312737077985344) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002017000365523092) (lf 140746615554056) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800691) (lf 1062939682751217700) (lf 8523800691) (lf 8523800691))) (node (node (lf 999903581619609742) (lf 116559172075604) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 17114341567) (lf 116556554829908) (lf 17114341567) (lf 17114341567)) (node (lf 778319) (lf 91270202834956) (lf 778319) (lf 778319)) (node (lf 141304291786944) (lf 140753864228980) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 128105521160359) (lf 954849990743326750) (lf 128105521160359) (lf 128105521160359)) (node (lf 13490512007) (lf 122606552743972) (lf 13490512007) (lf 13490512007)) (node (lf 9076870068535266164902) (lf 882806686598234124) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244351) (lf 9002839861568947552294) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10134610055) (lf 3473791) (lf 140753863868464) (lf 10134610055)) (node (lf 62126769446953) (lf 7822347323339725979692) (lf 62126769446953) (lf 62126769446953)) (node (lf 44535523156041) (lf 720657313366704136) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718415) (lf 9002776801278559600660) (lf 17114718415) (lf 17114718415))) (node (node (lf 5704425491) (lf 107214598307894) (lf 1153051262549065832) (lf 5704425491)) (node (lf 3825655849) (lf 954868680561950784) (lf 3825655849) (lf 3825655849)) (node (lf 1728711) (lf 9002839845076273135624) (lf 1728711) (lf 1728711)) (node (lf 17248985321) (lf 103364830920752) (lf 17248985321) (lf 17248985321))) (node (node (lf 88255274378863047984037892) (lf 139651063988320) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11806208975238779568176) (lf 950360685572194312) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990885) (lf 801730896981164044) (lf 1990885) (lf 1990885)) (node (lf 3326221) (lf 846766893926055972) (lf 3326221) (lf 3326221))) (node (node (lf 10994736873683535806474) (lf 9371720700947792756776) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128107132035271) (lf 950357389318963242) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789388457) (lf 140750642249740) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424585) (lf 6789203553321033809962) (lf 3424585) (lf 3424585)))) (node (node (node (lf 900812293645844612) (lf 1080953531370700830) (lf 9003074055346641010738) (lf 900812293645844612)) (node (lf 4094058533) (lf 7600923349557583544374) (lf 4094058533) (lf 4094058533)) (node (lf 62128917192777) (lf 1071944681372106760) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107241) (lf 8560090972305744085012) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 819742003734659206) (lf 105564055797824) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16845889715) (lf 9371873840927309676616) (lf 16845889715) (lf 16845889715)) (node (lf 729161) (lf 8781587002582412951560) (lf 729161) (lf 729161)) (node (lf 8523849851) (lf 140749435043890) (lf 8523849851) (lf 8523849851))) (node (node (lf 15503532199) (lf 6715389548831227346974) (lf 15503532199) (lf 15503532199)) (node (lf 1153027620231151776) (lf 122607894986764) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047258181) (lf 1062940778772611084) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 7674674287159932289060) (lf 3490079) (lf 3490079))) (node (node (lf 24741897609229) (lf 7822320299542938452008) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 127557509644336) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 1062937482520002574) (lf 15906726059) (lf 15906726059)) (node (lf 3424599) (lf 8707908131370195288106) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597579) (lf 3178861) (lf 140749836845104) (lf 1597579)) (node (lf 130304812884133) (lf 7527091331768779194412) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323595) (lf 140752455336016) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057823949) (lf 1153055654555844622) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13892706443) (lf 864785690750451747) (lf 1153025970828460092) (lf 13892706443)) (node (lf 34638441930803) (lf 954863183003811894) (lf 34638441930803) (lf 34638441930803)) (node (lf 64327135043605) (lf 7674611221371986198536) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 9003074038853966594068) (lf 16577880243) (lf 16577880243))) (node (node (lf 14765490324) (lf 954875284275494988) (lf 14765490324) (lf 14765490324)) (node (lf 69823350956087) (lf 1144026463994642508) (lf 69823350956087) (lf 69823350956087)) (node (lf 1126021967398977738) (lf 747678904554258444) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 14093884494345342271550) (lf 1062963872007028816) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 31338833158153) (lf 7822320294045380313118) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172896167502018) (lf 122606553661476) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 127550328537100) (lf 7449944167) (lf 7449944167)) (node (lf 3211569) (lf 6567806593440074252326) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 1062963868517138480) (lf 11074183301)) (node (lf 16040583311) (lf 7600959372857044434988) (lf 16040583311) (lf 16040583311)) (node (lf 114912858300559) (lf 936823494652559368) (lf 114912858300559) (lf 114912858300559)) (node (lf 13503584176538450182222) (lf 6936714443421567451156) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1225023080049508360) (lf 107213927448620) (lf 8707908145663846449220) (lf 1225023080049508360)) (node (lf 7010591510958326464662) (lf 9371846814931498893376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680007) (lf 8560090965708674318344) (lf 680007) (lf 680007)) (node (lf 2089207) (lf 91270202916902) (lf 2089207) (lf 2089207))) (node (node (lf 12886220958) (lf 116561319788628) (lf 12886220958) (lf 12886220958)) (node (lf 1564831) (lf 1144030862041382996) (lf 1564831) (lf 1564831)) (node (lf 2089183) (lf 101165807632396) (lf 2089183) (lf 2089183)) (node (lf 3219847) (lf 1153012775078117412) (lf 3219847) (lf 3219847))) (node (node (lf 128104447385737) (lf 1144001175227203614) (lf 128104447385737) (lf 128104447385737)) (node (lf 8486430125394151096454) (lf 950362886474530852) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282160193960349040680) (lf 1098979471933243404) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3408193) (lf 9003074048749571244070) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13356032135) (lf 774708756708950046) (lf 1153022671622438962) (lf 13356032135)) (node (lf 1466419) (lf 954857685445673004) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 738678308946083848) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946257) (lf 846758097833033748) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14295408787) (lf 1080971125167358006) (lf 1153055660864077932) (lf 14295408787)) (node (lf 4362543145) (lf 1080969471202164800) (lf 4362543145) (lf 4362543145)) (node (lf 2023647) (lf 7674692286165279014920) (lf 2023647) (lf 2023647)) (node (lf 16443449529) (lf 127554087092272) (lf 16443449529) (lf 16443449529))) (node (node (lf 774711505958748292) (lf 1144046257687216240) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1441187619047669808) (lf 1004417075240370184) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990887) (lf 882795691481792524) (lf 1990887) (lf 1990887)) (node (lf 3522833) (lf 1044925280483147812) (lf 3522833) (lf 3522833))) (node (node (lf 15772000427) (lf 8855256902879259574312) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906181) (lf 1044951123436044330) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175145161) (lf 1071984262045827084) (lf 16175145161) (lf 16175145161)) (node (lf 3457357) (lf 1153019372550635562) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1138699) (lf 1144003926154002462) (lf 7674692312553558081592) (lf 1138699)) (node (lf 7852154917) (lf 864791192335286326) (lf 7852154917) (lf 7852154917)) (node (lf 114912858317001) (lf 738665108900970504) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192074449) (lf 6936804515414115024916) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1261056275651919880) (lf 105564056027200) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 137451705696434) (lf 9371900862525073948744) (lf 137451705696434) (lf 137451705696434)) (node (lf 761931) (lf 1153049057083326472) (lf 761931) (lf 761931)) (node (lf 17114816755) (lf 936849888300892216) (lf 17114816755) (lf 17114816755))) (node (node (lf 15503515783) (lf 7822194193255813709854) (lf 15503515783) (lf 15503515783)) (node (lf 1614019) (lf 134154579509260) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 801734195516096524) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 1153022670682914852) (lf 3227941) (lf 3227941))) (node (node (lf 59926403964941) (lf 9371846801737359360040) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772262603) (lf 134154579509296) (lf 15772262603) (lf 15772262603)) (node (lf 16846250155) (lf 846754799298150414) (lf 16846250155) (lf 16846250155)) (node (lf 3408225) (lf 828760191729549360) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p34065 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d0c407878f0e761d441888cbd22de09840ac815b229e087c66f8c3f04f209ec62d8cf90bd233bc8858409012517a63a885770aa217a42f78cf71156024c2048626915719e467d4695a29e06f467981af192216841888cbd030a32b434a80250086057401f8c3f19de316c1be857704f2337c4558c9f22ba455c89382610f261024207874319ea203c2a885e90c5d22ae67785770b4222ac2fb862905da196c67582a522cb05b4894d1650f0922ae6778c3f19ea10b420788aa8d2b453c0de8cf3035e32442d08311197a05240b385710b2616642cb8cf519de33e41be869522aa44a464f47898e861e22894c14902ce1664677859319ea32b461f842d081e44a43185155a2f217b43cb88138aa21d34409514f995a453c8aa8c9ea29f07ac0de8cf3035e32442d08311197a0614656814922e633dc8bd81670ae2164c2cc859719ea33bc67c82090bd60df434a8cdf0aa20bb44068ceb0e7e0a948a7517ba2e607ac0de8311197a32b40ae803f187e316c105828119ea33e42fb86290db61a3a8b9c1eb035e32441888cbd030a052411b823518a633ac02682a502d61e143c3873b0e7e205439e917302ce0094021803f187e33bc62d808106fa031c0045173837a33cc0d78c910b42061465685710b2633d433585bea25b30fc2c9820b19e9446e0a4827304ea316c88d8cf8a23f1024207910b19dd08660a4826f04e609d466f8c5b19f2086488dc03f0b2e059a188ccad0292447c62d803f2236059c2c685930b2e33cc67a8cf90cd645cc18881f304121ec68968c9e8623061412e879d0f3e1cec39f878f0f6245e464f82ef19be1c2c18851798bda074a8b9d11f18b6052401f911b02ce155c872829d0b2e33e4656917319be0bbc1758c9f19d645741a98ccea2e70a1c1a88ccf055e33aa88dd11f18b606140a481db193e45cc66781af037a45bc6488cf3053a45642d090e50f221e4c349869b0e0a1cfc3a18cf90f0e203c2ba816f2236001462985510bde17b467b8cf5043e08fc180517383b6327c0ad81eb223e316c066803f030a32b45ae8b5f22b21e3c39d87510f3a45cc10f8cdf187e0a1c1aa808319f2097432d80e3095a12ac6778031012610248bbc62722eb17cc2fa851ea2e7076c64f91590f1e1cec3ce9173062e337a8b9ccf503d60614656828706aa33e412e915f8cd6457c6795159a2b232b28b8c1150a3d45be8ae8c9ea2db09748b5c785107e1e720c0c56f004606042b780230d9a45a607a82c6a23f0614656911f193e44ac0f582190436337c67a8285199e06bc0de8c9119e616842b9866b05ea33ac1a8916784ba1e843a188190b7d44ae8958ccf05de337c1498cf905ca45828adcc3f195a081c896511f995a447c8aac1f1187d447e8aa829d22b6458467c828d199e06f46798cad22ce164c2cc911f19ea33bc2078c3ea2cf05240b3800f004a010c1368c3f19de15948938409081e18bc67a51618292165c34d8167001e09b28adc185195a07ac8b08ccf035e06f46488cf30b42456c67a85ed0ae619ac0e9878f22cb1cec8b1c8150b7d456e10f8cdf052633e436d8cfaa2ab0614656915522c2456c667516183d606146568285051a337c67c821f187e33d404185ed03ae1e3c39d8815103e45840d98cf30ae619ac3098409081e33bc8a583c10b89458616581cb22bf1b5c67d5155a2ba333c146915519f145760c28cad22b706bc0de8c9119e616840b687870e7e1e448accc3f22af020c0f881d0a2ab061465681490b2e1a6c0b3800f00260094021826d187e33bc04181f103a21e3c3c8873b0e7e1e1c89181731921448e0b6859d0b46448c2b78cf7081e17c467a51538f0e1e9642087908e8f1d1c3d251518292059a8a7c78702d945368a18750a2970dfc0218599074545261bf80430b320e9225ac4fb0969451e0a1816ca28b05242c68160a28720fc3c751418bee18aa219c6c3058a1354377442d8866144421646158c2a44fe04988250eab1fec3aa513d89f244ee29884b2a273075c3c7873b224544de3a9883b0f9d44d60a4815ea2670524021859902c544c6411912f90761dfa455c8ab04e609f46678c8502ce058465681bd035e22a4679512d85de337a895c28504e6337c1778cbca25316e445581670b2633d411b866b0d1a2942454cc910b72064c4e588a9004a057461f8631224e327c11b8cf70cca294434685f70c5d449e0419123224b1cec3c781d0a2471d4404951218e86203c2a8511f8ae2164c67a85ed0cd6074c88ec6130f1e20fc40f4631987e02b4629462d8c5a1554318511b828a01340b7511990a21dba88bcc8519be0a3c62d5115809616840b751138116147a888c0890a3d321e0c98187190d443e29e90fe87bf0f7c1e984e8a21b0c0c1fac7070e0a15ba1f7c3f509a20fba885c37f095a16541d35109829216640b351078bf617e428f51058ffe171e42387ec8b8b171c2a685c4a207211c3ff441387f2104a880c40508a51c8629f84e90e42147a261c4c909861c6a87fc3b308a143f6381872a854331a463082a118cd43ee29f86cb0e061cbc87cc237060143de3b788510ec543d638d8777100e2162879c6010a3d43c6076813a820703a406e8102a1df14d427685230a8d43b60758124a1d714d423e84f50a9543a6292853508e6150e27a8542a1cf00fc0b350e5819a09b2871c14102ad) (ReplayFast.packedGroup 6 0x214e190853b0a4e327c42988450976211c3ff8546a2e7194c67a516f8d760c7c429516581ba12928b1d1030e21457e4238844a29f13c42488523229d45764ea852b09221a944e884ed229f03748a7515b8fe2201c4268710a2b31c4488190ee8fdf20f43f75155892213b48a7c4a5220a43ba429c5390dee327c38d8845108e214a89cc4a5020244ce3f688470ec944b609284c90e3544961a08728a2471c0c35f853f0e660cbc3945103a206211288bc6bf0a7e17242b787010c821c9a67ac4950d62441c2b74cf3900e1dda677c35b19bf1dbc65ec8510f79327e37b8710992313ec3764157806e055a62dc4f90a6212c22dac52f071e12c22d9c5b50b6613a2629c7030d961ca261fc14b0b6a448a3b4c8070ed120b641681b7836e337a416c007197a057c13b8c84836f001c65e815f190a09f40db47b98b1e18ba3cac7b9105a1e52003c00716bf333c3e8c15f190a0a0c66f8c7102be321414487d096bb159431447d1821e316a3d8c05709d11e3e361878589fa1794377477f81c61cee298811c8de70df4207838c8dcf053c34d826c8c63053c350826c8c231fec3e8458382ce1dea2a6c14f0aae09b21efc291052a337c0dbcc5b021e31c20b6c65d0c21033e1db802280bf0df424f838a800f32b40af8c85000e061c64881850562053c0ce8cf30b56060c02e805f002e2d745af86e704d9001e656814f02be32140a0816d0562033c64f81ed0b0618c40c181b70a9a33cc39d869307be1dec41f878f101644b400380850de633da1efc15f190a05041ef473b82be32140f6814f028243943bf8c5b19ee00cc11e815718a61dec04291248c63057c642855f0b6216ac67b8cf30af21dfa2c1c0590c62314c34d858319f1033e656816d0562053c0af8c8516ba2d7c118822d05de33dc6758cdf0402033c3328cf319f606dc39d477f829e057c642814103da17bc0e9879310761dfc0ab803321ca316a318c2b1029e005c136458382be32142c1814103da02140e8879310761dfc1ef40078bde167c00340cf819e0d443be863104b905b6656815f190a05040b6883f0ef61e141ef854d82be32142c1854d19f11e160af8c85040630fa2a6c15f190a15e42a640cf82be32140a0830704020a4467c80cf19ea15fc1efc78502ad033e0a7869b019e057c642814116ba2d7c2c787b102ae445c2c2857921ca33bc67982b506fe010425683df07491ec60af8c850f0b00bc61f416d992232b40b687b08c2317ac308416d8f1e1e140af8c8502820a740b6816b0a9e168c001804d19ee314c89c81d5226544e60af8c8503da44ce11b8c9e8f633244656814f02be3214899826d0d3633e43d8815f190a050489c8c9f05de0a4466f51398f1e1e140e981d10a9e000c0b751338f1e32b4066913902be321489987b1840207b43d8513382be32140a081d3226544e60af8c85019a1e3c3c28c91195a05042a7816f000644b4899cc9f05de445a896c14103da0742159c65b0c4d05b60af8c8502820a741588c91030e05b2067c2b3019e09b2895c4f909d11b9e34f86e709d1449e1ef85e6a247017c0c1510b8082442a379c23d18a51bae37584d30de5001e0ea80070aa1206641d8818a23f17c4314511d86560bf288dc6790c51439e1aa825c8e731ce4004473d8e7a0022528c5930c5122a62cf88278cca16fa3c8c83b10451dae0a490e6884f109c210851e8ea304143a7c74f0ed51d3628e842e82cb05242c681648e87164c39fc14902c91cee2d5818300ba017c37086d309d11a5602d84e8874f0dfc1d341d78bda05140eb463190821e7a10cc59702c305240b0415f82be0862188c74d104d059e41f878482bf051464f81db028632440af81af199e051c65e8145193e05248958c5b007e059c2cb8cf905de0a1c66f415f828a327c0a4831102be164c10d81608623051c65e814522b6327a0afc1db02bd0866656814904320c440f5912d02c10c4610c85e919de32b40a483110b2605840b2821f0436003c0098025007e337c61f8c9f18b6020c149828504f233e46678cbd0d3609b414e82b122b232443c787910e761cfc3c391230326153636e8cf2862308642f48cef029233d42a6815f03b6327c1888165004a30fc041840f22710c4610c831119f2057c0ed8c9f0a9a33d42bd85e919de32b42c68cf30cd630fc0ebc083081e44740eb45e98292010c2cc816482bf33d46568149226605840af8cef0b1a33cc61f842d0cd6103c5288631115208f4346454d99ea32b42f585ed19ee327c11b8630862333d40a4859702c205940128043007e30fc6778c5b0a9a0c442f681db193d153634a8cf4862333d42be840f06fa184c41187430f9e03741c64219995a06141888cbd0bd2333c137827304ea086488d8cdf18b633e464f81eb02b2087c8ac8c3f19ea1e3c3c885ed0e761cfc3ce881f0f0e447c34a825d0c260b342a6857302da33cc0d98c908d2b457c65645e9862232f434a85e904361d42407c81f0c251d4665681bd19e633d43358573035e32442d0818522ca32b40de8cf319ea19ac2b981af192216840c282a519d6458c39d8785046605bc0268c528bd3453c0de8cf3035e32442d08311197a061464f916f22b209843c8873f0f0e05bc00285e919ea15cc8aa45e9835e32440de8cf30b42061434a8c9f22b21e4439f878702de001400180010f26)) (q (ReplayFast.packedGroup 6 0x3fc26283cb093e0cec676518185b60d6a817c4990a3d201619c82ff0602099c8c0476f938e01f44eb8bad10a6475c4e286c30dde20144b483210b7245cc29c89d50e6e1bdc29386890bbe46e44e487fd100213cc23c8851107a1dbc42787d70e36130c2628129079a02c419c902e900b16e48b9880513a61a242ef89c900f6273623c806b105920168eb89c501e615044e3807d13ae096c875847d100a201c41c86730c6a27341a291e6a3af475c4e351d580d631928d7c09b004545ce5d688530dd616e48ea89d123de04f44b484f501ce45cc4e286c30dda13ec27e91af139e272403d880100d611e441e8d070fae1d9c1e7849f01fd45ce8ea91ef027a45ca8f7cbad10a63cdc8f789c50d861bb427d89cf0d5a27528f7d1ef22e725a44e8807d22e6275a8f7d1d5175a0ccc4e282d11e0d47564e889c713aa47544e28853175a1b0c37684fd139201ec03582db19b147b636186eca3d71bdc8c151e980d603fa8f2c5410a721aec38d8719063618d48f251e7814e04ea8d4c7bd0f8a2144403876f100a46a4092517da2fa039c40481250ef31f243bc512d9df23c4c1458eac975b01f44eb8539225a0b8c4e286bb13a22eb41b8873506ce274c4ea86f70a4e46e43fe8851109e460c38c89690c6a15048f2c137014e27325d6d12d13a20b8c4e2807d13ae2eb409e896922e70c8c8b94bada25a274427a82e3138a03a416588531e6e2eb44ea85270d5a46e44e7880109f614c4259883d01a61d9c08051e385223dca3d6c83d0f59478608091df9002477641e8766a3b71b0435e856ea2e701f44eb853922e6460c427885910a2201c3fe87772372140c876512d938e01f44eb91db12d20c8416589d50dee0c2c1ad87bd0f8a2144403912d100a140c8dc89d0a3b7271c16589d123ae271407989d523b301f44eb854110a6220c44286f70a4e0c2c8dc87ff100a211c40388450f8a1c441ad86ad0636273c09d849509f614c425980e10136028406f8022a3af27548eac07d13ae1bdc2939187231a46e2677ccef0249474e42388450e254746265876310a21fd28e7c2ab067e097c17f51cd8f7a1f1442888070ede201409285030a8d45ce03e89d70a72142428090ed22e646e28bcc31f22f2461a65eccbd109d472e2a0833f026901f603e9123138d470e06980dd238545ce8b9876ea3931c0437f856ea38f126437f86a2896b125425a51c58eee46541ae51c3a37e273a8e0c53f0e060d0c39751bf892a14bc25951bd8d5a453a8ddc495096512be1c784aea37314d48be51b78b0e18a277dcefb06aa3b628dac6070e29469e24a84aea1ef201c4024549a1ee040203ed1a712d21afc29f885300fa1cc44ea89d313a2149c12d853508fa15244028809100e1f243e288390ebe0d0c381872f0c6619cc2dc91b50dde0b2c1858360a36b135427e89c900d6030c04a813a80fb469c4b486bf00fa46c629f834b23571934396407d8d7e469c4b491ab0a7e214c4e98ee7180246c437491b709d246d403e51b78a7e04b43818728a36b0f5c1d9904508d227328d9c0f1076e13a28d8c4fd00fb27240358cb700f701ec005807ca35f13ec27e89cf13a2272429a8523235b11e42a151ab8a7e46b41a5872ca34f1c0c8d351178ba6445a8d3c0e70a761afc29f91af0e62274c4e890eb08fa1ff4428876f0fc646ac18d91a70e5e048c31986570a0e10ec4e651af81ce1afc29f87290e4e0c6c8d691ab0ede21443de833d138a0b541af51ad84b619344e951ab8a76469c09451a9897a151a8d3c53f013227341a086570e5d469616586f0a3431abc35891658ca2194c2b7485393a2214c29389d490a713d429a85470ffe20144238807108a1f148d2885313a94576248916490a71a9442989d72342271c381853f0d7e274c1a087290db61b5c8ae82db06161c541b0866b2101469642989d723471afc29f87310e06193439351a190a6448c4eb519f9df246761a98ed6a3371904322856ea2b30c2c8ac517390a21ff2896c53922590cce2a0833322e544b63b7884f22591fb616d87eca27313c42489138a3330d6c8cbc805232b201c3e251938616327a3f6c49109e2039c06e81010ec61d9442888470ede1fb409285030949464627e85df0de1463e37b90ef230646363fe918b90a2213a429c9d110a6273c8c4c6a5229d461e29c86bb063e1c6a8b7c0d30235214e298885293970ddc36d837290a7214c8ae811c90a7214c4ea89d10a4e1bdc35886af0a724574352916f027a25a427a80e70a8e1ff43ff880110a2211c41e884f108a1d9c3869183138a461403589cb13914616082828501fd460e29c86bb06461c6a4e5c883110a0ca436182e31396138428b82c7060205f48c0c1e70add272e1948495110622148c082e30d8613ec24a85cd076a1bc4274873501ea274c30389cb0b6a0e3c070807307e145be2938711108a211c3ff917c90a727544e885270d621abc27d84950a7245743528883110a271c1858c9f22de214c42289c512d2211c3618541067603cc3ff84e90a8e13cc4e483b523030fd42b7851f0c020c028bfc33b22e703cc09a515d93a213d48ae89cf0a62275429385350d5e0c1c3528883110a151c3ff8805108e201c42287c50e221bd437b89d70a7e1afc18a89c705b60d6c18d9172a2fb13d42a3517b8e3645e642788510f7a0d6a8b9d1730e5d) (q (ReplayFast.packedGroup 6 0x10da21dc53708751d0641d87408e9721043a5473d90821cf23e6c8410f991df6420877c8ff3210441047df906e1f7a3aec8370eb9132e41e84ca8f1b20f43c647db908e1f6a3d3c8470f4d1e6642387988a17214428540c990a203223ddc7bb105d1fde3dd881c8fa71eec3e94551907e154239cc83f0e711ece41f88288edb20fc3d94551901615423b0c8110aa11d2e40685508a171fe428544cb8fee132a086c76d021903263b080c880131d2c00447458e8a00223a0c741001144062d08171828605c287fc0eb024b14ec09250fd89ea151629a8544895f13e429784ae8e3f14e438f50f1890643fa62dc49518b51e3e172878e8267150409950e58a7e43f2642c53d22010e7e1bf839e874b0dfc1d246a389321a8a068c49b01a1058e0a481628307052c0c144b7892a12da258c4950961101e1c1840687430dfc1d043a386fe0e8a226c53d08990efe1c083be889f14f4227444b8a7a112a228c53d08a1114e29e84528e5f14fc39747278a7e1c9a395c53f0e55213e0af8c8484db053c1364845829e439209cc541027104d62a08134826f150409b47298a7e1ca2396c53f0e590cce09e83328faf1b148e347c98a8243c23b3d2450de112ce27e85df0ddd041e259807d05ba041a3afc0f30b770d1409dc5410275151e3018385081e47e451741d7812a14fc0eb8979069245ca0ebc53f012a026451883470766195c229851d0e5d041e03e8069146a13d429a810703ae336403d84fd0bbe1bc43618a1b01d2490c08241d7946a041c32d807d00d213d429a8731147228ec29386f70a8e1ff43ff880110122144423883d0f92213c42287d70ece1d7c08280fd01ca131c26480e701d20b0438c897914360c6c31985410d8604ec1638095248e28b403d8479079a333c1e580bf0b761a1c66981d7045e326a923c6c301a628e43988a3b0dee28d429384fd0bbe1bbc352870d0c06037451984950a6212c427483d10d19041e03e806909ea28dc875825908fa20045f58107202a329c5f4883d09fa0f643b3810501ca03a427492458d86286a921c767107a20042a38527147146ae29f831b23551f3e3e78100a483039c06e8100900f14fc4035231876a13a2917c387079516d62998118896728d49188a390a4e0b2c27a853500fa151c400883d0fae1d9c17486c3245e28cc24a8531096628b403680fd020a034c26384b1070a11e41e544b38a62125451a84f51472149c29a8547100220f43b39231059601f403480fd020a034c07280e7096616d462d89790db628bc1cb8541236611cc274807307a233ea91fc4710c0e433291ec1230a0e10e291dc3f9082148e600b80e2a46f286c91ac0e90a8713d429a810523be150a919c4f50ea243ba918c4fb146601f4165922e8ea31d44404522fa1de0374400883d0ece48b603480fca45705f42db52298a7a0ecc27452278d4a1bba912c5b9079d488e14682951ee9488637b8a3aa24b14fc35f9124a43f0cec07982c2a43b0b5c0749138a437127c5ff47cf81d2286a3c8c7910f9d48663f8884ca42f1a9437552158b1a179a892c7032249484e29a8546a42314ec0738124a41f47740824cbd997a0d7a1acccbd06b1483641e87d6a417477c07e519585d2421a3bbc777232a0d5a87fc64f21fd482622b8a4ea40f1f8c3ea50ff8a82029c87f44a38922128a902d1f706c1337e29d8cdea4070b4c12b835e8ff71bc42d484e88ddb1afc376474980121fec3a4517d8a7645f2900c0e7020143b6034810498a714ec19190ec90a714fc629480788aa119c2398a3110a628ba3f8c8070fe147fe06291fd8f921d7a3add1dd0eb51f8e42887e2a3f7169432c410780fa01ec0348ca681fb041c25e80fca22f1ba48e39116a3f3121421651f7820247d68ee87c0895f125425751f3892a16d28f8c80923df1f1c1b04835906e20d28f3c4d509ce1bb28f2c6c10b921ba28ecc7bd06bd470e241910e99df14ec677518da2be1efa87dc33d21f645fa87ac53921e945ee29c917aa2ff15048b9c0f302751fb61fe851e858314d429386f70fd90afe15f84e7058143d687a8124a27b144c17f513b8a8245fa629c33d18a5337e0928cdf06bd2eb665e835c93af125489e47ab90a21eaa4eac65113a1274e1d587f590a21fd426549d18d8a1b242b749cfa32e0d7a4e4c4952275271628491828f8f1f243e3496990ae1f9e41b87e6910b01ac082488389c60fc2429c64b07660ff422547ed8e3646342a3476f8a820d0c09a407d93a2275429391b9100220f43b387ed12d213d4073807d09f613f44e789c900d6037407f407d80fa275c3b789d50dee214c29391b90ffa214442787ed12d20c548c189c50d862eb444188850dde274c4e485d90b9a20161fa880493a745cc429876f13aa149c8dc87ed12d2039c27a873513a611f4400883d0ece0f04035807b01fe20b48e1848ea3af0a3407f4ced8a6604724e3c329062a0dca3f6d1730ede275429391b90ffa2144427807d13ae1bdc39a89d3027a479419989c48edf01f44eb8539138e1dbc27d89cf13aa33b44b483210d5a1fb2676c9d50ede13ec4e790ef10121f243af84fd1392135426789c708f201ac676831b02760254061835323b133b63b784fd139201ac23c807b00fa275c4ea86f709f6273c8778801107a1d9c3eb87fd10a2213c27591d7138a14e442984c30e36) (ReplayFast.packedGroup 6 0x11cc2a2880123ba075c09f80d71466125429884fb247a041c2f0852709ea11cc2a2880123ba1ffc3ed87fd0fc6150406d9293067e04ec04a83cf14361b0c91443cf81d20b4408243af8d6a1afc60e40db820e018c92383f3070a0ea41d98a3107f2104c055843881af041c2f0852709ea28bc2398545101247f4400920d0ffe171c32d81851146227c9338807145a01ac1c384a309420f3c1e580d701b61a9435483af075a1bac2df84cb102a025439c808f017d201e517847324ce127408385e10a4e13d42a287ff0b8e1ff43f184fd10a201c4403833f027602548e683eb07520ecc94e51cd8bc20e9c2c885990d1a08f40e24c1d858228ea403c4fd09ca139c1f586ef0b2a0e9a2a3c1d7146a28e429384f5020e2284452854708f2119c5168a310bc6307440383fd076628cc51d844b0dee18cc90987fd0ffe462c2e387190d76286c27e92910f1d46a6352928e983b14cc2f1838f09f230741f74cf5880210aa2a3c13f03ae151c5198a351472149c27a85451002477429981071142229467a923ca2bb041c16582e5246d33d627d8533071e493460ed1f300e201bc9114547946a28e429384f50a8a1ff43f18533020e17849338c1d012a151c516806b19ea013c03a803d08560fdc1fe8a3121770eac21c4cf582be07322a3d267020e178429384f50a8a20248fe87ff22be171c27e928d10a228ec03186f7017e33d41c2854707d61c34271922699eb1ffc2e391cc983b499c08385e10a4e13d42a287ff0b8e307451684cb22ba1baa265c4910a4e151440087fd231614d43988a3b0dee46a419f813b01ca03cc26586bb14351d2e2df874b102d307608385e10ffe457c2e387fd2316149c27a84fd251a28ec37b8cf50c660cfc346813b0c06139c913870c90a313f492383f3070a138c91384a083af28d451c8527027e150427a8a3708fa15143fe87e310a228bc3168607219a307439b86bf217628cc27d929b03ae385c095922989d248a41d4929da4de28c294dc531146a28e429384f5146e11f42a2880123ba48f6516806b253620b20ebc52709ea11f42a2880123ba075c50d80e905a2490c080838501a6316a85dc6bf146a28dc23e8a2f0c0e307429384f50a8a1ffc8af85c70ffa1f8c09f8541020e499c85d85e509fa48f4377809502561a9427492290e1a0ea45188505087142ee24e8a2f145a01ac1c3882d21760e8601e83a0a47b1afc2f284fd0dde1a94250838507d6139494b4851946a28e429384f5146e11f42a2880123ba04fc2998851145a01ac416923d14664a6e19f9299945a01ac27d92930276013c8b98074a5270394079810524ab0b4450d523d90a228b40358a351472149c27a8a3708fa151440491fd100248343fe87e3027e48f404a80a7018628c41d5843d0cca0f3291ec13f067e48f426a813aa47b4a4c51a8a3708fa499c4288a2d00d628e429384f50a8a200490687fd231604fc91e8a3b0dee46a41e685b90de2139c35a925502754a4e51a8a3708fa499c4288a2d00d620b4299813f020e1cdc35f923d09aa1b841a5813b009e01d401d803d0856071428e823d0e5d48f635f8a35146e11f493385331472149c27a85450ffe171c083923d25254a5e1a5813aa52710ac21683ff0c52176c2c786ee90a34a4c4288a32a52b163c3145293946a28e429384f5146e11f42a287ff0b8e041c2f284fd24ce4a3439b86f10dd6138c948c6a507d64a3e1c284a0a51b13f4945c6bf0dde4576352915c990f0ffc28f40f581ea321a944c85919e604a2943c64f089d4a1688284a0a507171c3ff9212a50305a40e3527f8946171c3ff8544a4fb03b4011527b8dee1c6a93cc6070ce149de27a854aa4af13f42f2925707e104ce07280e7026625e293ac06301fd49ce2ca83a2a4e30ff4225526f87f210e2936c507087149ae2a29105094949a607680d0a4cf13d429180dd0a8a477c3e74761863604ea3a4c7490ec149962c583a2a4c744cc07f526182e609228b4c173058d05e60bc9168a4bf05cc0e5525da4ba0412884c043221149768ee88010a95496e1fc8436a4b316e40e6525789c61bba92ac31b05811f3e08382cb05ca1f3a929c5050e25494602083a2a49f45440e6524d871e491a925c173057d492620f851ea48f17941f752458db61a2a921c52521fa20048ee87ff22be1f6c27a860708221414386871305260a1c080523d870a4732911c42b01be100401151f98d861bba8e6c0dd0945471e1d983eaa3670b5c91a51ad8d4a1c328d4c3a9098a0eac38c8a310c6611428b9c039007a12c28acc0f522af015427451558732469a88ac58f0b221ba427183ea99eb1c7438c831b0d7604ec0798a1a990f03bc01148518a5e211e1c784af085a10ac2c783ff0c511f663f187d890831abc67a483f8a6e48f241ec52722b120ee29a91cc906f14d48d4482f8a464552081c4f1020520a61499222904314d48d641578b0a055a40ec541236505b62b9816c8de715f437948118322321a406c1972229202e0a29156824f14ec093416b828605aa2a5c5350a95098e0a3826282df050c0b741d5828a07520e8c14503a1074e0a281d283b305140ec438986fa0e221c5c37d07150e361be838c887314dc21c44a589221292250c49109411c6e29c871a824714ec09141298a7604a238ec5390e391c6629c8718887b14dc21e44378a6e)))) (q (q (ReplayFast.packedGroup 6 0x1a40738542a43b14ac06e921ca46728a453480e900d248ca948c06923654a3e3e98782a517298c5118a5f00d2149c8d952898bc21baa943c591074542ee04c90ba945f28bc0915283880210c2933d0f72425498e04c8df4a4ab1c0c397524d8766112a923c505082d490e35e86a2a44f0eac92d52258a4613b4235838724fd488694184a4a43304ec90bc09b0142008a8dac48107fa4a1a41fc3ab107d203e2a8880e80c305d4030515d8d7e1c9a5d5c2670d4528e6053813a946f1aec93d4a358bb615ba519c599074d28c63f38802945f131c21c4a2d8c6a286e21e843b098e25e6283812292d30ecc24548a38b72179433a825900f9227e1c284a28f9f462c3f186f70c6a1c64262843c8c1b014c0e245358d422112099d2190e1900260048133146e28d422a847908e6119c5168a2f14620ecc1fe864f089504ce23e8a348013002427a8a34820f10dc4b48718801328e429a8a330266183451a85270a8a20048ee87ff22be041c2f084fb22ba0f3c0048a1b0d861bbc37886a50e6248843884009879e286c004918501ce44ec4bc460d947214d4519806b145a04cc51a85270a8a20048ee81070bc6018c298928d0f9e1832099ca390266149c51a46a981ce026407f91dd0d5118362988009023104ce30688a3146e14d45198531092a28e40048a350a8a20048ee83cf143613ec44f8a2d17560e1425880d301fe039c09989792536029c2464bab8a8a20048ee920d0ffe457c1e584c70756490c8c28a31145e1c4429e83fd0dea147a44fca350a62041c94685e522ba05cc0e281cb00764542306c8a30a6a28cc29886a5113e28b427d91a7070a28d42a2915d100218349069224914728e451a852700d628b444f8535147228d42a2880123ba1ffc8af806b145a018c51981070bca14c49468a370012228c3e7c0d301c21f3c92748a389f214c48f9811b145e0c1c8da489f8a6a28cc27c8a370a62125451c8009020e1a948dd91a7095e034c0708385072a28bc316878f22a214b43038a1b1d6e2eac07482d1052209fc0808f111de61d9417887db0a3e0fdc2084767a4c612923a0c0e70df3037493183b08c1b1bac37786bf0e6d14d629a8a348c0b010408c4535947214ac92644bf8ffe104e2e383b18a56491a086c0f30d960d2416140099472002451a40db870a034c2584009a4ce28cc293800881af131c0824009801228b427b80d708aa151440091dd00d64a2406d81070bc213ec08640d58a3a10c2033c17b0d9a16da004ca3901b6035c51a84f508aa121451785250a8a20048ee87ff0fb61ff409f81210a6a120c51881070bc64a24451889f09fa485c51983b100c600243e792270dd61bc488586c324aa3a12004c06707f2034c06a8c5b070a104c208808f0c1a181400443b189fa036c06b8a3509ea11542428a2f0a4a151440091dd020e178c944810d879e45743b340658d861bc2004c7e300ca02ac3a080090872043425f83b10a161be4409521781b6035c51a84f508aa121451785250a8a200408385e32512037490b5289a51628b403580d7146a28e42939289146614c424a845509ea152c40091dd241a04fc2a080db0d12041c27d915d079e4a4c50d86c309d21bbc1d486b107960e14258833f01c24a64927528ba51228cc27c80d70a62125422a8a3509ea152c40091dd027e150406d8689020e4a2c06980e10f9e4a348a881cd00c60f641ee9293234e1b3c274528d89f21ac41ca91a6a51713e42988c5b237616541cb83dd0db6493a944ca3924cf035c51a852308aa13d4926c54b0ffe171c923c0dd0d5a129291ec5e50bb60e8a90bc4f123ba1fbc3e79217094948de0278074907f026441f4a3b8696229638187288ec312741c383a1218516ee3f38774875f037489c40db827e28dc06b8a3901b6122c517862d091e181c91b85bb014e340c1f483e7146a149c09f84f501ae11548ae86f109ce1d841d745bb89fa0ecc0318607146a13d406b84550a4e151440188350ffe457c3ed813f020e17942dd88a507e228ec51986f7072a0e5c386871322a20a447cb523781b6035c245813f0e6e48a635f88a18cae47022ddc6bf020e179427e860700c60fc41c2841b016e19c431991c081b7035c51c80db091a035c22a813f146a13d42938545145a01ac053880123ba0f3c94985bb1435075e37b871881b714cc51a84f501ae115451c85270a8a20048ee8107114228cc27c91f3095e0e3c06981d70bca1f3c91386f100c61b0c06d5227820e17943e791a907e1075e27c8495146a13d406b84551472149c2a2880123ba1ff43f1813f0a8228dc08387370d9e179435881d709d20fc40319292914328d427a80d708aa28e429385450ffe171c08388a101ba129435292670bca1baa452c0d708aa041c93385e5114a46a627186f0914b13d406b84550a8a1ffc2e3810724ce179437591a907e1228651a84f501ae115451c85270a8a1ffc2e381070e6e13f493385e52515075e45088a5076a47240eb5133a26603f28b4c34522d1488e2828718a39b142438d4c1d83ca0c024e2d119231621464e28c52900f1fe440b47e5807201d239cc657089d1aa63b987e5107d151e19192892305132e26383ca8943441c224840683af150427283a909ae0ecc28f8a3107ee10dc21c8635012a4a5c51d40db879e286a06bca351472149c27a8547145e) (ReplayFast.packedGroup 6 0xa2473d5339a0ba39bc14a8f66a66f4cdc6ab81ed1b254cde0fb81f11ea54cd66bf8fc304063d0a999c59302c14cc609e811ca65f10ec27f8544a65b14942a2532b8a4a11c42a253298146027401153278d2211143455325807e010c25853238a62469a949d29324254b5e96b87fea64314c497b531f8a4e151298ec505086d4c6e01c81c6a35f4c1c9888135026e038407891aea633144c180531782ee16da98ac3b3088a0fca989c45109ca04ea8f9c4f923e514d6180853505f91cb64e8872ca62314c408c49d58e52275439552dd88f24b72987c70d0122491a986c31506ed4bd626a84e507e1160e2bc90e30b0605ba775ceeb25ea09f413c8eac9dd7389c775828f1d514c2e356882ea443148c91053098d760aaa983c0ed02694c16222848aa6071164980c3f9087544e606e9138a5ff076c17e527d81e249f297ec06b01f91f563ea83ca93a714dc4e952cf86264b3a97dc0a7026d0fb603183eca563037495852f9880e147a97bc31502354bd671582771c4144e629591388a9303ac2a490fe8d530eac354515ba2b612923d4c7010e5d0a6625287a905314bce6d181f71fa54bc6868906d04fe3e42977c60f0e254bb697692f125de3f1c1068d7ca5e307b410182011b054bbe0fa81f71b2d4bb69768f571aaa07ec7a052eda5da354c1038f46a5db07c40f78d5aa5d707b41018d8e81ef032c07b52e9a056368c0fd8fd2a473002c91c52e7807e4b962cb9150a5c7003400e80e2a58b4b1408052e181ce152490852df80820e9a96ec06b0a851aa603586a8a5b7140490945a98a5212921ebc3e507ae13a22d3c5a90b4e13a296cc52309494b5e3ed8416a5a311fc21551e3a5a24b5c8f19064a5af09ec13f8f88a5a33e6c96890b8a3c3478487452d581d20402251c38709451a7e34f8844a5a71a6c42252b18a564ac2042c08503a14b4613b907aa59f0cac966c1db06011fc60ed830283c7078c2b747a98fe21ea23d2c7a50f3d4b2e6848c49016e37c2964c47d21f9316e18e80eb10760d6a1cbc39701c2316a963c3110c2522e617186c311714b168ee880121dd4b0e27e85df07d54ac607486ad25614b0613386b2a57f003403a51ed85c647b295ec06901854aee0438022a573179452452b78c660ff495ac0a708a529462fb8a50a5630b4489c52af81ba4ab61688100a52727143fe444f8902113a919c845023d228e1c1851e8e830b841ba46f98c9a1cb225fc64d21c9104e004813d2526104c37c898112fe26144bd8523097e208237cc74125264aa420988a300121be48c78a608df300243a092932552104c37c88a2a3670b8c94b46f98df2463e39a82e30bb129164048a41a3fa030a37cc0e714da1be452248a3801204f445192af01ce2904004813d0a46463c956873508f246ca2ecc3152545104e00492930e82104c17186c3117229842ec8a6691731cd48c845d98d860b8c27e831524661bc48c885d90b9a22e445d8804a4671cd487784bf14d9104e004813d2526104c4c0897f24662612209d2a92526104c957ca6314be288c53286bb06460b02209d2a900124a4c3a092af14ce2894535832314d214ac07392932562120c52c8099082604a2957c0e70e820024291918f255e1154958c5df0e6a13f418a92b123221bac27186a507d60fcc2ca803d00c60e9c3b385332567034c08f52b18bbe1cd427e836505ce1a3c34885f1222a18bc95886e923ca138c35e83eb07e60dfc1c9856f003201ca958c6b30d321a6c17f52af80121cd429191b3a366002418a800925470cac1ba518f94de29b48c78a26948329a437c8a42914725fc4c292a312f603a437cc06b0df11dc629185448827104c3b84741948200249498a5f14d2228c521806b027a1d044c052ad92f62874523918f149129064519293148146160b98179057e09940114a41801204f495492ad14c625fc5208a650a4e11f487580e700d61ffc400854322be477407f828d230a327a956c009027a43bc3ff85c7255a43bc3ff85c71002477407380dd076203fc0358a46a55b0ec44c252a9a24600228d9c2cb05ce46cc03e48a389fa228a629c0e701ba0b4408091390ec6140c88c8c5290a31ebc3d68cf310aa214294ec17303894a6603880228bbb17442ee856ea51705d40e1521d8b1e17c42b748a380124a4c90e929d14c6297c875813d08fa1ff4401897f231620d4451929925154a9e034807ca533298c29390eb0ffe457c073880123ba448c53286f70e2246140318069254e01f2451c13d12fe1a9494c8a6523d6288c18a88a2a5331ccc376528b94c6288c94591eb00fa4a64532529d80124a4c90e92a914d2148c877813d0ffe20044c285c723ba039c06e84a5020203fc35282dd253a01f2954c0092526487495452ab8a66047a954c52b001248cc09e86ad01ba260407391390ece0b74168806300fa2894953c5e524bd4a662f29298872317741c883eaa54b1c0c17f4979813225e421d48a38d861a943c786ef00fa228c12c80690e1632a41f49022a36701a42a191b301ce4a8e09e8976a543079c180529f8132048a94ec06301f6227c92b529b8a66147a94cc6bf0e661bc294bc33106e94a4e27884f514bd48ce25f90eea43b0b8c173807d243a11f45128a5f14d21ab403480e901ba14ac3b3521d85ce01f417182cb251648cc356852b059604f490e8977144a)) (q (ReplayFast.packedGroup 6 0x503aa17c3bb08a50d961b28f14a85b14c428f542b83b6091aa14c53d076644aaa13c1db0485029605280228c1b18340e6542580d62a2a887c483221d1b1636286f8a847186c2b7460d8c1a01d2a10c3370df1507e1988372a83b183c0488416a83703a48f0496987e225a41f754198b224b7a8ffc80908e647fa942c46b070e4a142a254178b1e1ea69b487a90c4d505629f870322260c02a09c385096d5046307870e93f701ac4fd530fa2be1f6c296860f261d503e8a584b6a81b0b8492f540ba2fa1c6aa04d201280f477c8dc540589a613549da5403862e0472a00c255049e01f29ffc25704a201f29fec309049e0d828c1c32119de14248bd454981d204042a487630a12462c8c152478a02491a9fdc0df01c2008a9fcc6070e1d4fde2079032a7eb19341a38248a7e70d0438193eea7e305cc07a81dd04814fbe18b92cca7db0e0424b84e8a5f3007424d92f8a7d7182c3385345a68a4fac10281ed1ff14fae82881f91fa54fa66d1849f1a454f9e9f3820b03e23fca9f3d03703fe3f2a9f2c51302311016202808ca7c734bc68e82051a453216810902b093e397a432c09f1909218e431886500454f8643d887d00454f3619f8136a21f193c887537b8c0e183c4c144a38a52128a898c211226144e6356913889431444250454781d6151a88ac587222920f6356883ca6f30b9c9e6537383e24dca935c52324d54d962fb937889270a349bd40c989260322081c2d102054c7637b9186a4ff014407b4cf5880a4d921d8c53319e9055e27883b0828305040ab46f380621bca8cdc4ed0a4649fa395c635263a1c72362c6c90d8a47248cd872aa257125489553df88be0eac21b44a1811212829b8c3f926e14f7635f84e89df73bec1a783511da94f6e27a84f112754f5e9eb93db050e0a447bd53dba10642cc1458f84a7b34f4c45f89270c16256a9ebd0951f2a0a0c859515b8d5a456a9eac4fb26454f4e9e986070c1e22ea9e9c9230c1222b29e2c53321890cbe18a832f2549431e45788c30c6a22ea862c37f070610c2649d0c5207a19848634c7da6723a0c1388e46902331f49e288111e7a066c64953d18e364f3e2648124a79b17840e553cb80d2150a9e4c1511e8e083c0fa53c79b2a36f40f98d80a78b31f46578f5f03163eaa961c37f07024b0a9e1c4fb278314c425853bf89f612c29dec0f3058d4eee713827f1c414ee6477838711e91296398915c826714ac09984a4a4f311d493c53b78906471a9dac17306720b1a51ac5cf146917e62d285f90add1c5612993b28e1f1c3c2808714a767182433853b1846207129d7c53d275e29642318a42a75f119c23c8a3ea2fb1404284917c92d727cc4b5832313b14eb632486430add4eae0a7814d060520360a1880ca753014c0394c15a3e243ba5f3cbe703ee2e0a5f7cbeb041630525e0c2330605074e2f781d296f72f045b88b7b04022da25e0cbef176e081c5e04bef840608345f753a78a8204fa9d2cc03170607c45f353a38bc21cda9d0c58d037e00ec0b1539f83724e7a9cbc51725992f360ef81dd179a4e5c0c14bbd8b62060a5a5c3f90dee4d6a0cfcbbd16962edc0cf8b52969706940cc8b4a977b2fac5de819b16b12f3e1f48076979b15840bf8022970b02645c24baf975e2fac5db818917992ebe9d08baf03322f3a9d0c18f030e2ef29cfc5ab00a6060a5a6cb4d179a2d4c0c58bb6969b2d340c3819116952d365a6819b175d2f462f5861297874e7c5e18baf033a2f425e1c193030e2f0a9cfcbb717f206345e6539d8cca0972243c3c1090d4e6e2798ab6a73314fc39b47f18a2e1fc29cbc01b0add4e560259388a7270a8c8a35391809605c29c7c5ef03a94e36332859f0b814e2e02693898b4605ba9c3c65b26d14e1630e856ea70701349c0c5a102dd2806233847314014dfe3fe877189da1dc29bec5c10fee1e2a608c04f01510aa61548c1117d606745de537b850a0a247c342a985522fe40d08bb6855306640d38bc2854f0aa426482a6a6f3164c10d862ea26315fc9bb91310c254dde01790e2a6eb0f748a5537381060752737d3731cde0a3c7b3537384f209dc71e53718756117c21c536f814e1d7a9b6c28904e63d4a9b5d36b051209cc7b7536b9ef609f482d53698be2189a323c6470772112a9b3c52f07fa120430f839908514d9604e808ca6c70f8c2c5803d07494d862c3858f0dd14d7e279931ea6bb13cc2a5535b88ca18d49ac8719097613142a28a31086d4d6642b88590fce43dc21b84b90a894d5e8cc9212a6ab365c7ab8211204d3cbe01e858b07c60e8a794cf2f1dc619ac794535384364cca99dc835100531f699d819d032606a463e533ba676068c0c68c8ca6a34d449a9902ca6774cec63f53539eca08346d25351a6a23e241018dcca6a308041038d68a69f00e403c4f47a69e3d1c6c181f91ab53d1e0ff8f46a69f37247c281f71fd907d60fa81fb041a3d320facd8d03ea3592019c033006e00bc695526b89da49aa9a6d1fd10114d2e7c18dc50406408a7a3c2111e8d4d260f88da6a68f403480f827504e609c482b8e6d25ce3d929a2cf4f1f2a07cc7b153439ace3e541058f62a68309fc751533f9eca35a41058f96a67b09c475e533b832e3ce27a1cf432676401c0f68f6ea67707cc0fc8f529e873f6c7e182051e854ce699c933b1ee20a3471d533b8516) (q (ReplayFast.packedGroup 6 0xc5495552b389ea52fc3ff915f0a4e43d437b95611541475e37b87129a27475c0824b339a2602dc7004647824204fc18a8533065653b4323956f2aae0c5427a873525460b9c599809908ce152c3fe92b30a0a28642a389e096672ccc87a8a9caadf13d42998121027e0c5408f80d328120b2c39a92a2aadb126c24c826caad700ec97254ff861a53fa169c2d306bd1cae38f84c50e551bb639886bf0dda1ba4ab4c5e105d1497e2f0925eaacf13d4ab2c2d518b5543e3b191dd22322004ab2542f87fa50baa82d50f2a0a2aeaa87c4772a1d5566034955899e743dc6799565a372140c90850f589ea039c19186bb252645f428190f4aac71aec87a55618c121c4aaafc6c30bc25014377555d89ea50222edc3fd0a7a1b0c1718329062a14cca02817302f2176c15f81c503961bbc133803b0b2e01d4a9686b2aab74a5421845dba9da173c2ed83f5254240baaacc2d70209555e39a91b2a56713d4073880123ba01a4959526d8fc6446404c8129024e131c93654c981ce04a2323c64f0c8e5322aaac4f5297d191e28e848124e2191c1c083f50c3e10a42c5868ca99314f41fe8481299249c28cbc4650bab465c2a545cb8baa172aaa9c4d5059155469f780088b97172c2b7554f88020232451c497114555360fd8fd4aa9743bc2a5847d1675552623e854aaa8f11f45835545861642a2aa1c4671569550623c847d157554fe218842d07fa1232a9ecf511f2e07fc6b4553b8a4e327aa9cc467087154de2ca8430a9f752fca7d8a8aaa6b149ca5f91030e2554ce1fe94c908a554c612d824f144d54be127830d06c14d9e233883e889f0ff42274a2f892a14f41fe84810c8e4d9a3f6c53d0fd9141623380990fc644642848505145d54b61fe847f29bd497623c806b24b954ae04c8a2caa53076c11451bf84ce14c48df80e1234e0e6420d47418e822832a93d0a90e164332052c09f014954963198670aa3f547c4bc55238b820e24a90c7cd102d25e623389789437026450d53eb84a64faaa8fc4c708794ace95980feaa3b14cc312822b0b3210c23a0c3310e81546e03580c2a93701ac584526b81ba49aa9b3d367293540be2b783f5205d54662818544aa2f0fe4a8ac099145d537e29994deaa271f8ca88c7fd21f94cbe3ba91190fce1ff499740d184ca0342a82c4772a09543e2328ab4aa1b0ee4274550b83c21cfc1104c1d983a008aa84d1dd2401541e0b981c2aa0b117c56855038b220e9aa03d4071e0d54063199260a9ff09441ae54fd84223b82a7dc4770a95501e77383551e294b8697092010a06501a939c4b124e646eaa7cc3392855499e93387c4a9ef00fc89a54f581d60c7409454e9819a53a2a79c14f02960b2299dd33b0ce553c60c89394a33b0d3c8ce54ef9df63c22a76c14f029a0bf2a75c03f281d1ce604a8738a9d31b2c19e9255059208c418254e78756115c1e554e58b22163c8d347e98fd21de409154e38aba18a2036c06d1485538630193c703fe082c7e254cf861e533a8adc52b22b5537e1c7842a8f63016c3d854098a4e5022a6ec1e10441536e18e80eb19bd4ffe9ff8a17049629b2a6cc70329795256a4a87fea88b181ca2254d78c1e181c51354d5861a093c1ae54d3a3ea0d82a68c37f0c5210c2a66c39b2999533e304870ea99b45cc9928044a38b03941634125a38a0492913c457244d532e91c87e4a993135c28f54c7871e0fbaa62c38f23e60ec4a2e54c383823c72a2ec39728ba4feaa60c623085d52fe2939212a97b1934a4453b384a24ecaa5dc6572911491e3078091248e4bba12bc25706c152e622c926ea96f19e492a54b584b649e2a59c3f9292d527ea4f851ea963193432b8b2aa95f093c53554ad9b4a32dc0558e04a4c30ce493054ab862e047aa54c6cb067a4952a53c591073d529619c93eea5df14b418692eea94709449f547e188ea02443f08416a923452ca4883a2a9430c1c0759182a93f1c0ca0a83010c031804203549d84b60d82a4dc3f50a3d52663199254a92f117421c50bb88de0fe485d44bf868212fa067c381019d52568af870ea92709441848360a92316441115411861a50423f0c0c123fa1f82a47c0911bcd523612d8b06a9171f041af54898d960d1c39746f98d960d1c37c441788ea02443058416a4eb034c93a53f582e64fd2a43c5e30d19456e06e915aa90b0c8418e8aaaa907144c08f548184960d82a3fc35b19de474e3df850923a551f61de85b6a8f718842cb8224a8bb03d4a2e5479a10a0a3c7be54779cde3dd482c827d1cfd51d628c8452a8e716cc0c1544b8aa6512aa38c4530d0211325cdcbc9173609f46074a33808628caa37c06b18f551b603d8c7aa8d7214419182aaa8d303ec63c5467807e50d2a32c60d00de0732a31c60b04a651860488da0a8bf09dc7bf545d876e44aaa2dc149029a0882a2cc2771ef9106e0a782650301105620a84ff0835515e13c905ea8ab403c13c8ffea4cb0f6c932545385ce0dcaa28c7030601513e2c885f50c4d51362fb8626a89715743135449807e038aa23c70b21ad51163078a6ea88713541615441813210e2a1fc04f00e5424e80c908d0cca424a9b5d36b1d0239141388e78a87b133c28f543b8b1e164425b54398aae1594313543788b24cb2a1ac59322a115261918548a867078418054318c1e0c3c387540f8b2e1cfa4ebc53113ae) (ReplayFast.packedGroup 6 0x29fa946c4fb09d14a2e1a09254a4af11949d944a58c9a129204bc0970242448c09f40978242025c8bcc34d027d306688c918b0e3a1c7c28493ce970f1a6c592c5970d65286619087bd0f8a20ec8c590f725b6130a50bc6f7061625e6166917892bb0b94aaf4847844e1d0c1104741861e5582323d1ad019114161058d5a873343dc96442178042004c07141e9819a512204bd56f01a6025c3238121027e07a427a80e7168e43ac40091dd240203fc16882dd00c601ac5588a19237e2c2a0f4d56f012e191c0f4884721ea048409f810f01a613d4073954b0ffe20042e391dd24020b2c16e82170e824b6435292970a09085e07384f501a6552c40091dd01fe018c90082dd05961ffc2e392e321ea048409f810f0a660da4a7683990a0a1b0c967851d0e0e1c14a8e821712ba088417d82bf0586135407786ef01c616ac009856e92bb00fc10d80e304ca0bf24a1ca3503990e6606986a50d9e0e6496c803f281e056c49f8aa301ea4b041614847882643d4090813f021e034c27a80e72a961ffc40085c723ba480416582dd108e1d0496c86a5050e0a2c3758f89113f16343b547418e822a8a423c4f501a6552c40091dd01fe018c16e82cb0ffe171c087853306d253b4423851d0e0e250c28286c3042e519c31492ed0b0e0beca2186ee8a0b13d4aa5880123ba03fc03187ff0b8e2a8c2828523113d250e06992e70731211ea7684f501a6552c40091dd01fe018c16e82cb0ffe171c17f8301019a038c009803f0082079c1cc850504ce211c5068a1704a64b64143828b1ead211e51a940c8a0b278492b894287331a9436b92d9039a28320f4c121027e043c06984f501ce14cc07080df03d213ec1cc810125c2477418d880129da152c22a850529be4a341c784af070610041ff86af0ade033c2e683ea873343d408780d309ea039c29982cb05ba0e644ae84ad0d621abc967851d0e0e10ac22a854b1002477407f8063252e43d407388e113c2238c4a1856f0bca1ed60bb81ca873313ec06f80e121ea043c06980e70a660da4a7687b5095e4f541bf839912864b3c38387050192542c0c047b5a9da43d406984f501ce12b435886af0dae4b3c28e8707086210ac22a854b1002477407f80630f6a503444b874329ba06023dac9e10a6a086c0e641e9a1ea048409f80d309ea039c29981e902024774400854b08aa211c28241e985ba0b2c08780d301ce14cc0f4895d0f6a1474383883e8f6b4eac3da495d89f612bc8f6894392f22ab23dac2cb09f6125425686b10d5e4b9c3da88a30a3e0ffc94a856f2a7e1b042e686f083d313ec070810f01a6039c299836929da07a44a185170a3a1c1c41f84af27aa25e41bf83990d8640bc8a880c90dde16ac03e82bf05f64bb24a1d4ed01be038424a80d301ce14cc17f830112ba12bc9ea839922a225e436182671286138429e8b7b058e296c24693af045e02645c3497989ea5094a7d8961a3be03fa4aec495095a1ac435786e71286145421885f70c51250e451851f08020ffc0c041e9a9da13ec24a853314da2ab450b895b0d8605e49fd840103d21c1c3828a350dde20fe256955a83d31b0ca7682ff0602147c13381e916f628d497386ee8f6b30641418bc88e13037459f45db8b1e1aca282c4f524ba551a20dcf5506e23d9210bd2e3218a10c402080e301ea099416140c98e0a1c1c51a83f50d821bba04bc121027e0c5427a94bf0ffe171c0ab915f0a4e191cab780d328120b4416e80c9012e4b8c91c8413061e085c20d8943154a283c2ed8b2888370c3c090813f09ea52fc3ff85c702ae457c29386f725661c4c304893d164a176c505421789ea52fc3ff915f0ffa149c09084350152085c59e85052ac1085e27a94bf0ffe457c3fe87e32232149c07386f725661c4c3048a0b2a0225e204bc52709ea52fc3ff915f024204fc18a956f01a65024064864706560b7416880e71002477407f841b107e025c95c40c9a59e076c37a928a812f13d4a0482d101ce52fc40091dd01fe1ffc8af87a70f321ff488c8527061e4d9c28486f522fa048c17f8301064a012412f81cf0f6a032404b821685370dfc9ea4097861e1c24304829b12ba25840aa80970e79085e187870f051602ac10b53678e221c4c3528609095e526a95cca5d118628ac2ed807c907f0c5437b94d10dee038416e82d105960c5495c8c9f0e261a94145860327aa0dfc1cc91511ab63d5c105883f00f94ae616e82d1059614cc187828700fa1c3430190c5107f13ec031832b062a20fc95c85db2a5a01ac50e52b9944212348dfc5e5281920fe299842f085a147420083ff07fa12b417f91bf1441106e29384f5297e1ffc8af831501a6502416e80e71002477407f806305a21ff43f191190836141495c94d1107d4ae618785270e221c4c3528609095e4d9c584483f8fc644645378a2b00fa119441f92b92819106e18a84f5297e1ffc8af85270dee106ca68c1db2517089c301924f8e1a0a1c389441b8a66106c2ac856713f70e0ca68441b8dee10d4070806305ba0b441658315065653b427a94bf0ffe457c2938533249e327c38986a50c0612bc9ea848d073210bc20d9151080218249fd928b13f5493e37b843505960cac293830f050e01f438686030836123494685e5249d106e217842d07ee147420083ff07324d6c17f8a2704ce106aab7c121027e))))) (q (q (q (ReplayFast.packedGroup 6 0x14f461f8f872b0a11324efd5cf13160dcc553809715261bdc87487fd0a4a0c543ff87db231611cc0738507283a289c96781db0a2608849e586330e321ad44ef53cbab9e262c1b98aa7012e4b3c383851d0a260c549cb81db01ce236c46f8247284e01649e581830d82277e4ef811ea79705dc97bc15b205d0dce18a8aa72b9e262c27a8aad0a4e4f2c549853325ee034ca0482cb06e54f2eae7898b01ce0d34239837305964f2cae655d18aa6169435986e8ab9f2ab418a8a89154246f45534a898a624cc24efcaa7152643a440091dd09ea034c8f080ff0596018c03580691512277c27e87850bca442c4b455cdab9a29f417389deab9b0b8c17289eeab9714cca0155c9a6320472ae3c14f02960afaab7c5772add571638183430601563e2d185ef2b1d44a6894816eab87161c31355c18a5e0e3c21455338a7a14cca9953a399224e8c377520ba416484aadfc27120ed56f60a7814d060956eea008009049a094c4f755b99daa09d476955b79dca3b4c13f8ea6ab6b34ec0558c64ab6714b4a0e55b184de402a89bd137012556b6ad68ea6ab5f07fc7a054e38aa6538aad6cec903ee34eaa3cc4f725a9511e27d83a49cff511c86d48299cfe20a4a3c55ab85223d9aad4c27b20b9416682c827505163da282ccf7504fe4162842c49310524212ad3c3291089183601c860cab4b11a450d55a3aa42170aad0c63508d21bdc93c883124b71f8c8c5925b098a1c62acfc60f0c0e2982acec4f50581566e35986ee86ef0cd41bb556b82e64a74ab581caab33149c19088372ac1565e16d8360a9df321c2b7425785b2095a50cc23d0ebd20de3de8a19106e462c8e6c4bb2399175616d84f50baa0d6a87fc0cb01c51dde166877721fd467e30f856e9e27161c3754efba9de3bec8cf4e2bab2e38ac789828d1df1565eacb8e29050e38caacbc28505263c12315c1eb0c550aee26a82bb1f0d418e13e82811d7516ae2d58f87987e060c02e84e89ee32ae42318ace9cf73dc48319597052209dc73d4f71ab323dc47c382811ed13dc613c82931ee1566671d8e3f04f6391aacbd0631ce209fc7445063852a0a3c13e9062ab2b02bc69d4df99dce37e40568d509e8f0054006807283eb3d1c0fa821303fa354aac9c66117a156463c587972b1f05bc00181d4a5ab0b5496a558d81d604a2442c4f7110951b6035946ca5f70cd497d513381ba44cc0ab546b8d7651aaac5d58b051209f482f558b9d0a09c473e418b8316066c7d85589ab0a25a42475065a0ca562472482791ee5562614782771cf941967c48e8b04fa4192ac3cce9078e428aac2c4fd091d100e2018452a1bb199433590dcaa2b0caca8a55738c6a55ea96bc3f908b2181c96b90fca69b4d340604f019e0255caac1c1d122a6451aac0c743044e44d2abfd57f209a198c822557f8cce199486454c18a660ff424094c0a93f15dc40683890f9a1e1a9aac4672abd14169aa8504a8b31c0c29f949e897b12f426383cca1f31c0c87c91c081f313dc26380f907994e4e0c79392a0bb51647b8906305064172a2cd4591f0e09c4842545984de5162abec54111453036ab68c0ca76b1b0c17293b4aaf71f8c8c5843aaaf30b6c89c5577a77e1acaabac03b02c94dde0ce93769c83014c0d88078806700cc7208d1d006a357a720c02d006239027bccf551ef2064c79d55739d4e3aac0d38eb49c7b38f41408f7ca6ab55cc9aa8201040637229aad5731b4208349aa5573841e08441028d968a0b55cc2828d5504264d52282c2090a0955ce7b08d65040e3e12780d573033a066478055739dbe068476a42ad8d760ab2a8dd3ad0d1554561898372a38f1f8c88c9514907311fc8e34437906220e43f190f721fa152c27f84b9086d53ee751909905123e6aa6fc49509321aca9b3c4792a35488e18a811c887710f421d84c524454cbe2338a1b0ffa537ca7d412788ce4d9c99787fd024d1c9e3818726aae30a3c14882771c963ebc9698fa28e7b003c005826d0abe060a047c37d0f0e1f3439e808f071155be1e38388aac7086ca1a4e7f9cfe3a0c1488e3c975b0c7c5d6931ca593096c8f892c8aac30c2ca8cc3212301130e19084c286af0b341ab44c3a316446426141278252049c25e951894371f8c88c8a1aa65f1dd499787e7097210f2a7dd0fd0a9613fca7d555f8a4e43f2aadc4670b7749b43fe85baa2ab1ac427d9154a22b13f488a4bab8d8e2eaaa27c421289d128e27784a2979b052c5e65185867246123b0c3c10ec1314e2788c528ecf13c43b3554b908212baa10c6bf0e665082aa3c2dd27950fb634784230d15033e1c7839723e613e41d880d301be033c1f680feaa5b17941f8551f8d361aca389c52709ea20048ee87ff22be1c34389924f05264802a88c2dd21d946a626891a8aa17140c64f55018ffe171c0ab544181d6558a9bfc46726ce4dfa960c31d06422a922ddc09908ce4b042a5850309fe12e409385bb28812f065e082fea9f712f43f454df8a0643f23f4c0990fd210eaa6ec6bf2515534635f949b8cae4a2aa21c09908ce4b0487e831b0ffa1cbc88c87e30c66547a910c4ed050a0a1c9105425938a54429e7c62308614ebe9b1803d074a165437744c3824e04a428484c2a6bb11e49ae536788ce49b296cc2d906c14b0623390fd24da1ff295cc31725554ace31181db062e089a94bc2db05a2) (ReplayFast.packedGroup 6 0x4f549df80d3281221bc4e5c32d027a272aa11c92d1262448c49986f7062a149c27d8567003e158400d86c3284621bcaab892f0cb246e438980a90c1253e445754e78d86508e2a080f327d93f2628d851709d136166c2820303ee3f226c2cd9903da3612a07c31505f94ffe1088f548f771884a114795864a1e540ec47978f761e5a9b9d175236d00d62ba83c700694a060dd940ea40f17b49b9463f8bde18fa8ecc0ad1c1d307618d959c94e3034c536c0e9255929a60568c2e94c736546ac81ed1b01296e1d5838707f2539c903843894a752fc25d927a948f1b743454a418c6a496a4c2c0e9130928a62d09582930b01ac27b82d50a17142c08248bf84b60c7c39591d890a3039c4e282d510a122f68ac917300e506260c490168c9b4eac60e444f8d86178417286f0854f29a4067c0cf001222f403e82df054e28a4940864d117a033c004844f27fe29b41538a2900fa0b7c94084f501e611f41a4854b027620240348095148122f60678009054e28a416d928105ca45a4326c64d1309033e1538a29117e22f41a68333130a039c194831505c61b0c8918a71019e44643f1955714da11f4a958a5b148e294c292954700fa05e44e38413013f14c408f93fb03ca027c2024a47862a1ebe04b8cec819f0a9c5148333130a039c27a88bd0ec61ff487490ef0a964d745298a6308aa033c52342a7aa4229a43d7898505a20a9aa90c7af130a29a487a8a71063a4aa23d7ca6905a222fc45e84f50f5e002409e92232a4214cc5318a5301ba506a3d7c2d10f5e29c435d831f2bb611f42278a6c8f5f13d445f88bd089e1afc53691c121d620048ee87af25a957860318968abbf1b1c13382c2a5b31afc92a51ab8a62047a878c25525b121463b18884855b03ac42882ac889f29a416d844f0d7e1cc48d582a723622612227ca7114d20b6c9408a2921ea261418f86bb2bb6119c52d90f10c9e029c523844f08d6294aaedc0e909ea152c2ea87fd10021eac8ee82ab04f24b52940ca7114d213d4940898501e60d1409d936f012a296c233854b101247f4aed93b5254e030a940ca6906420a9a395d18b0fc618d4234872a8c9b039c27a88bf117a1afc945864d0cae29b452d84650a9620048ee81010f5f0374aef91a114c50a9e27a92e101ba298c29880e72a1e041403195df09f6575c15387af00fa221452390ed8bca07323d7c4f501ce543c87642a789ea4b84073950f020a018c67987af10761b7495382e705ca0024514835b04f24a0415355df81a6037453195dd89f62722aedc25b280229b4172895d0bc255aaaecc0a7279945a607986c322d1490616d9240a3d313dc8f455d7a64a4b92879d0f306094876348921d0d1d57560698116aadf00acab74fb589f61bc27d2cfb5033a3e92ae9c2db2265573e0698766ab9b00e4071555989ea29760749558945f29742978a2ea61b04f49865521827a0cd48d7551788e64a4246dc0dd11b54826a8b845f2411545e52184591479477e8ef92d4a917161c33b862880bf15dc1e1866300be0e22a0ec0fb18dd4f2e3d9863c80bf184402f537d832e16841e3802b0afa527c406860b26f94d360f5913480bf206c2de4035806a017a947c1eb221105c602585a1032e05c28fac603153544a60f5803b2269445e028807295432a842de4ea5893e3c6a712c5a1225135162b2858f0d6614c48ba44e389c61ba268dc6bd04d930fe0f59467022d30662cb81eb09f645442989324805b00b469c8e25007630640f880b718c530660168d391c4a00ec02180251536164c0f58d45185e30fc6a782190c5a18bc0c2865b0aca1acc2f0849d1832352261fc02d1a72389401d8c2f008635140f58a9b0b261dac68d849f26663a941278253017a351c61f8ad905ce0a3469f4ea58d4a275e2c9876b13ad34e67528d3903da34d2752c20303e23a927c3c1ef1a7138960f59435153530fe3438d50805b2a6c7648d3b03d607dc75385930ed63894016862d0c5e30fc772856522a24ccc0078281051a3b4c76a82e504d930fe2b2865b04324b943598185008600ec2f0849d1db6319476f8c198aee0f1c1c58aafaa421712556c5650c5d129e3b592e50d6655dc2539324954f0f0403a4aa190321e4a54dca9b1542082c0ff8ec895433b3c0f88ee0953734ec6a581f31a710b4e12a82d2952713c48ad47758642306221dc77910b61dd43f380990c6a10ea53ec5850716289e947814093bf12ec08248db91b6128a4c5d27d09d11056048860f082910f61d584630879237e1fc941c91bb1afc88b48db8fd61f8c91348d98d7e2292409d1f501f917ee35f8a3a8aa30954061453b899249ea1fdd34d21f90216556808514fa14ec18582cb154e55541fd87ff1012171c3e3815727fa0d6c5508a27063613ec18b81db27e614d455789c90d4a54ea29dcaa7010a29f416d830b2aaa20243e393fd144e0c5c9f98737210d101e2fd84068a174774a4544c181ca0c6c90c43fb909a0dce87b9554810b0cac0429123155d021655686f72b9e262c1b98aa7012e2a4c29290e90ffa1f8c88c80e708e614ec4ef951702462a6c04294d70e25021629e809523162a4c1a688db11ba237c46c81eb259e076c289851b0a3a1c1c3828247048218cc32a8719205e1ad426086b70d7215c428583fb0aa2204c3ce88150f2e021461f8185146a09742df8fce987f)) (q (ReplayFast.packedGroup 6 0x26443c42d38916006c00f80a910de159c2b091230cb20b4c04c886d10f22204395887c85a715642b3862708ce385c70c93d905a621e44b1895b0dee151ca7c808485a7198470040cf841e21bc44c88ad05a60de42338967124e256c1fc85250c6a4d6c21b93eb0dea4b3c06743799132249c44c8735065a149444588e32a2e0de444b42d3841e2264480820f115a2264437846706f6259c42e892707f2149487e87fd0ffe20248c587db0f8e22ec32d888b11c61aec18f91870e3e0b4c37a86fb0dfa18e444b833f0bc22324818824f27de033a464c74b0aee15cc20848bb92ce1cdc71e895a915b2264437846706fe0e0489186bf11e24704245895b1202249c319825b09ea497c21b8673122616e427e83ea913315642b388990c4e122c4378467115a44ec78f93d311764ce439b8f2491770c4c786870b2a2a3c9436d8f22915b04f445688990a4e21bc47788fd0e564b5c48280910e060d2caa848ad8ace2264245886f08ce15841a693550ffe200c3ed915f106a22b492388bb0cb21cdc86790c7062e551245dc6bf23824fcc31994b5117522b649188c70d7e47049f986330e2a22b2463c9230e6e38f44944899939621bc478852708ce158400d90fd0ffa1ffc40087e323161f6c8ee888b1132231c4778905146e0fe446f86f724b60c6c004863303b6091c12180950306525c25c915b079d2266437852708ce23c487e87fd111620048ee918b06fe0e044fd84f51192239c07482d52a2e22140828899122a018c2f08b4b89fa0fc2464c4670a4e43f43ff87db11be0fe440491fd0ffa462c3f1837f0702158400d86f7263a496c44e863303b60cfc1238243012a060c9b894970bc2232426384c509fa56741f8806301860d4c2a149fb92524c74465488b90de119c009856b0ab2006ca7384fb09fa1acc244807512ba222c416437985ce0de24e5c315027a0dda467c24911131cd42b0801b062a1764aab87f585ce060a395c525169514de418871486ef1cd41bb420f90de119c1bf8013003613d4107872b00ea14cc94d957d0dea14dc27d91a72766539c06988890a961ff43fa918b122a23248c388ea91130c544e547f580d6008437386a50dea0e043ff880122be47748f480fd01ca03a47e488e30d9e149c388826f198d14de107801309ea21bc233802113f614dc19980f30ebe038c04a854b25724ed440491fd26ce5004444824d001114de43783ab041e14dc9ae87ff0b8e4a6c29984f5170a1fd44718157119d1fd640091dd0ffa03a444287f505aa124447a47f581d20b543fa86bb12092e1618a933093f7119c48589132a021dc2395c20f09fa4b0ca73872b09ea21bc23385670ab214cc94d957d027a1bd42a587fd1002200c8c591dd106a2e1495c89fa970b14cc1bf838301a610c43018b8517fa4f3c31a867104b6231a5fec08525aa23f25c2c8e725aa2412395d2c30ace156429995cb13f5083e00d801f015221bc23380132536083c03a872b2b962e14246926327d92e1627a8b8501324cbc624863300d6222c48989150a4e4a4c93088c8970b21ac430806b18f61cd4434824f18c91cae009801b00ea4a6c4378467012e04fc435831500d61cac8b4873510c23d641878ce88e57220443785670ac2196424688790c6a33da107d29b0036007c05484f510de119c2b38561258619641078097027e220443c83152a9218d43fe843723161cac18d8b85272e21841298bfc970b4a6c04b88810c6a14cc23380130706125c010801f0036147c7ac86f50e2a4f3c43094f910c5083e2b3929b258614cc00d801f015221bc0098383092e1564ae593ed01324cbc5c290c70a3e18a46fb91f505e637cc10791511bdd4fb6233888110f2218431a84370e2a21f29f0c2db01f94f3e31a86bb0e314b0e24292c2a7930b2c37553b38a5e4efa99cc1db06821c0c2b5802126714a6e381853f0706125c94d455180d2154299cc26d06094cae09e837686f304f41bc52858dea233292fd32b1462489a8d8cf971bce07dc7fd517183e235428b4c53306fe0e0c9e7515b80d6456c27e88eaa2b70dfc1c0806300d654b4475488b80d601a44454f59812e21f27a4c4ed25093a4603589129c7b21bc2b385610cb618d432c848b219d31f663e933904ea09fc71e4e838ffa50da6c2c52d12a50cde19b837483eb4f240fa4d5d9b0a3d647a481f11ab928ee82e8a3b2b56416251dd05d050e4162499c383092e45c2498c2891dd124be0098021003e006c9f0492d85ca497a495c4fd29cd245e172916888530dfc1c18533085123c635f87312361233627888af8616456a447c4fb0d864fb2437c8af126624c444788f1125a13d4a5f87fd23164c7446688090f8e1ffc2e381572ac224ac43784fb29cd22be457893110de039c381853f111e23c445185312af224aa457c92d0e061afcabe8a3b0686470439889310c6624bc27a888f11e214849098803106a4fbc29988af122e11c49d94c7da67231f4139827d1ef9223ea048217111d24260df9574911f548446685590ad65024359892b12621ab4171837f002603747418e9105ba223c3c78909070e245caed8e4722a20c6495555dbaa4223341719409125624c435685590ad61acc06e8e8305060c547445521a81224ac9588930a84713b4962c0dd01d20b449625409a8462334496837f12620c5416884f50a62) (q (ReplayFast.packedGroup 6 0x168c8a34743834e4e72218cba117622d3c4848ba117622d3c01d8bd30a32126424a849b0a1e2f7c5f28bdd16d63ca45f18f3b1d0606ec5c58743093e2f84218840f1406064c1408bcb17ae0ac41364f3b97422ec479484cd09b21bba794c499092a2c92793c03b037601ca5f2c49517422ec48a48b4f07ba28cc5f285190a1e10bc10f9108969f2dac7948b4e97cb2f4c5d08bb116d62f9479380b7169d05960de81649e5302dc5e94f278076125424d80e29d1300f4a814bdb8af206342d085c097b30f0403d4ba197b20a545c5829117422f6a741c495093657324b1c3c712c52f665ec8be297cb143c08f4bd99d062f6436d8be49d070a0c1448bdb17162e860878ba09c8f1334a1e4e418a6610ba71ec1ef1b9138660f581f30ed6348270bce171c3235f40fe8d969c33084c0ff8fc69c2f36847e881fb204d384ea7093c703e23f8a700d4e1203137de6fb8203041607c47a64df79aa635940f68d8c9aa707cc1028d529be70a2cadf413389e204ca6c2c58f29bd34e623c847d15dd349e24a942c9a2b130c3fe4aed88ea11f457644478a7a135c223851e99ef422c854828721a120a623795b2892720a462484931c7e0a2c7444cc7957a0e1c56d4a3b9476416482e4a3bab5228ea624c82909260a0c1438e4697fb0f0494341d58bde07525d5c5ef010607569ca915303a90be617c851e94fb4fa46cd4a6394c629f47aa81f11e8929f610181f71f89294669c95ac9463025409d438b878e0e2a4fdc1531421201e2b9859f02da201c2e04837864220da15dc4e70575272e1a190f892c700aca4f493189ee497237ec52d0df9083e27b820e92571494a8b4929806e29f2473c20326ed237e2928f48871b16141c648cf84362942465c5251b0923262f8948a918f00ec72044a18a321282300c03b2501022e0458600917f14bc8aa4181ab8e060245dc0cb29d122be234952a8fc3094c3f048ad89ea4782453c4f52835229600594648ec310243b0489989ea4b82449c0eb28d5223e27a9200871b00dc1c6488b8aa6157c36085cf1f6a1aca1ccc25b29b60d7c28183990f8922260be82c690f31c145d5486f9c9a07dc69147918a6614c41d346178aee103c379866b0f22185a431c57f21c52176102820b1a69212e13e82811f35065629794cc831f3dec1058d588313212c0c48f79031e06547af484b90963e940cc81a11f55212e79d8f39034e3cf20c4c187031a062241fc5410a3e136c09a48338bee1ee2418d3411c911fd62b285550d651f7e04381368e4f349c69882751a491bf622e88de8df73ca437d86610cca3c9a37dcee10cba3b7a354c27d126116ee12e916b228d15863b784e723811516232843724ad10ee297883e841f118c35440cf8672235a00fc0cf003e255c1a080cf003e255c89188f90d7e21bc46c92550e6218cc4a589530e0614fc1c1849725364fbc28f8921116e14c422d893b294620cc8af86ad2821007e067820f10ea21bc2b3801f0ac2006c38b85450b761bec4a58659087602640548e130646235c23495a510621c54a7c88b68877033c21d832b11f11bee067843b11f20cac067843b11f2083c43a886f003e006c0548099062a1cd4009801b0bb2555c17388d700e6224c191806918a116ee067843b11f2083c437801f003618cc31a894b0656222405482488a8b033c4a9443b819e083c43a895306fe0c2c21d893b0a624efc06980e705b655848c187c10976542221dc6f711990b4e234843a841f083c067895305a623c44ab86f70a8a285c46b45458a82539c079888f09d622bc49d42d3819e083c1a6886f0ace15844a584690a8a255c39b86590c6a0b4c86788d7125612322a2c0cf10de252c23489530ace156494d89210916189c9f98607116e0dee0488dd885a70b5445f420f819e23e409e80cf2246255c43782d3041e18d41bd42d3865a448c2b385610cb21cd4986420f865a04dc04a913b2246255c10788b705a60dee4a5831506ed0b4e234957b10621c544a9420f8ac2006ca8a87f5284d049e27992270fc63a0a067c20f10de007c00d80cf01520b4c37d837b0c6621bc23385450d7e1cc4452831b024e21b443e930114624d522a2c63310de119c997886d10fa220437b854486f7119c1bd887d0e3e259c3ef88cf12020c842dd437b86f61bf4440871f8d7e1cc439346fd8e3e149c233955b2abe1ffc3ed86fc8fbf119c18d85ba8e3f468c49446fd8636237c37e871f063a468c46194f911cd1c7e00493f312091bf6a10824703b6230a1bdc5270df6119c37b837b0b76557c2a3831b06421ff43ff87e30fb61bf4a1590bb11be229c44e88b900111bf623385bb0642232c8c788ee86f7159c2ac886d06f62184317860f0122345237dc467013221b443e91a30a4a220437b86fb0a8a18cc1bd886111be183c04887df1bce212c39a92ef10d1151629283f926b2496c38c87fd0976151237dc09910fa119c2b385590c5e0de41bdc1db0026008400f801b29f2091c431831b146e216487b935486f319ec33c8ddb015a4112169c2d30916006c00f80a910de119c2b385590c4e0de435f870306f6385c37d887912461494a2146fb88ce1bec2dd932f0636526237dc86d0c0e21f21bdc467013221b443c887d10d24a2c12d8633086e49e21bcc5590ace189c245801b003e02a44378467118e22ec39b923f1c36) (ReplayFast.packedGroup 6 0x65c632405f8b3e017a784d163297d376e32b801f22c91dde18e877681f347a423d80f89a2711c4338446380d6118c0614cf781ce460a58ccda51a3202d46ed4b178c160a9a58ad59f0c162cea589cb27244e2bf2586c2dd24592bae6da83711b992b0e28e82fe866f1ccc19b4a8f8dd61af43594a4d8a3a4b3a501c3711e110fee12983fa935318648cf491f88a6007a48ec485290d246e30e81df044d1f3e311868a8e831afc39746b9a05a0dc476b457b863e13d41ad87cf12f10e4e1c992f48a4313d48c382d5197a03a442a885923ba43dc08280bd0a9510de35c857b086e2c6458983150e8226a489d9223151e148458b84f50d761bdc90987fd23160ddc97d871925ae2c523a0cb13086e2c642bd90f5151e1a9e17189c68af715ec561891d05ba280c589813d13521a9c1948315086e2c6448f891b2aae4ed40b98b1509c243ac58b87fd0ffe1bdc88c87e322be1c4c3a088af0c06293458693ef03b6509c289851d0e0e088c32a92f6923b2c4c2bd8ac3027a26a427a80e7062a1a9caab8b1521d624c44008aeb23ba04140318069237e280a2bdc57b0d4d246667b90a921160a0c1428f9129d63a523e7c50124cd1a9e547843716322c4c3538ac3027a43d44d44437886e448c56146b98d722b0a3a4c25b23e11ae63538a8f0af710dc2bd8b188d4f10dc3538b18886f2c5c35f8b1323462c5494586330cae2c34232843724ae4fcc52646ab86362362353ca17162d15ee2bd8b168c730b6c677457b8af62c4a014c0e706421bdcab086a70d560b6c3de87bf0f8245ec67791190eea457c8ee84bb0d72042408594c923ae344c90085eb009200a43a4457b8af656644d44637861646022bdc527068a03cc185936f02762c3404a846726aa1ff43ff957b0f9e457c31b86392a76475c2bd824f1eb115ee48c891d0d4e15ea96bc63516193d667ac831b063e0c8496b8a8f13522c34079813b012a2c4c2339355101247f40618069276a280a7acc30b1eb22c4a96bc31f06422a3c9b789a8a30313d4a5f88090f8e460265ed18705aa32f2907c25505be01a41ae917b0f82132425d920ea58708ac11094e52899289e179808b0a3d0e36513838ca23b05340a7911ca23715a42ad911a8d431504136956d0d42147a94dc33f25354a9616d82d113b14a6e32793129cbb397480e82811ffd482e27a920a9147007c29e88a29be74a6c92f82051be54a6e138827526854a0614a900aa4c72e245dc82811789497e6ab8f5304163dba92ed337266948266f282811b5d47860f881ff200e0a048284e3d9c7a40b4aa68da49c7b38f47f882071b213fbe6c7824288970e041c1844b003d2dae5b58fef1b2a08246de4fef8426081c80c4b6ba01e36d4105908289c713442714a4b9b1e1a3a51fd3b10d1516c62d88b6a88d7482452c8a4b08d628fa6c7c64f003e4eb2620d2e91882372c0f88fee9883081c0f78d8e986330c40c98191188130c661881a91ae9456e61a8d6d032e367a89ad15b226a39728add455226b44d41428273200144d672f826f1cb538f60f881ef1b99385e70b913522b607c471e515ba26a3fb41038d8ca26b082410581f31b053f968ad8e3884d309a41644f67ab8e23927b0cfff1ece081482d4ecfa42e04da75bd1f51d9d21767b0885d1d6e080c6a54f619d4e53f469d4df79bee3d827eec03b27424b943754fd783e2396c73582751cb9395e01d81b1226939461058fc29c9f393c7288fe505023f5a727ce4f1cae09cc7ee4e4f851a09d4727518f9c9a082c6904fd39fa6363c1058ff89c27384c0f881ff1ccd384e69181f31a5d38067098e00a2d7575c8d3516983da080c6c85153a2a63d927b0cf611afb35f410895ae9afb35540fc8d7c9e9f359c0f88f4ea2b742ec0f98e4497bb562c5ee8e48a2ab45548ad8e5d04fa3ffa8adc28904e2396a8aacf5526da38e28a9cfd503ee3692896d0530422369287cc2751771438e6b48f6503e23d425f4c20b17d1063e0c78f549ef7082c7bd4f7fa9f63dfc145828d1c913dfe74282951efd3f9e9a38fe703e23702863c1f91ccd42ee72a8e4d040a38da82ec1f11a65416605e80b1166540c699f82050406379a7fac59908464da2364c6530d924a2a522c47d148a43aa7e8c47d0ce918c617e863106013f1e7e38eab051e38a27e3c283050a38827dad12d1f6a0a441438eaa9f6b3c141418eba9f4b3acc77f82711ddd3e3635f8728901f14bc27d91a68af715ec40747418a4e1d027bcc70306093d866fb8f611fa207dc6d04f5986ba1ef43e28a53a31643dc5294f499b663dcc0fb8fde9e8b043c09a4f3b9e763d1480582711ec53d1614582751ea53cf66c982751b453cee80e8f5504fe3ffa1e5c0f3068a486206bc4f7241a477406b83ca9e530d0c9524bd18cba2f42741c57d00620e225f2cedd18e202dc6a34be3a9be1ba25f0d1f51a963b3c0fb8eb697bf14bc3f645478dee151a15bc2b709d11cb67fa8dd903ee3e3210fc593043e1daa380c6ff0e0245943964bdd9efe09cc7b94bd78c0e2b7a0bdc17b058d162627d85890d621ba241cc38f10710b86170929c8b13162c2c491a697a7088497682a69797065c812435986b228da1d0c3dd07412ec62be8ba18cc217ac20786129717064c9c14b6b838a062403e4827892a135c2669503294e00f41f945758b3e15d40d38826969f)))) (q (q (ReplayFast.packedGroup 6 0xf3203bc46b205a3734279807693f307aca1a44f380760f3605683ada46e383a03bc9f90cb601dc6e6846b205a3e249a8858504461e0c3fb80bb21521a1433d90af216e06742cf85be84473e240a085790332061c85790871f7a4e7c15886dd23c501de6e6846b17b642a44fc8223205a12248ec803b009e4c9c0df8076844727e45ed8dcd08d6018c111822b216a103c816820b147a13cc32d90a90afa1224056935d086a383c4008445264e483485b85b90bd62e841e6881f075a4f2a4fccbdb091e42a22d2c5a513f12f6e6e68a99817640b24fcc1bf242917660f5862c881b103420790a90b970f7485144bf846e383a235cce9205a02dc6e642b58b16494408f4223a77a176425f875f06664dbc050943d044627e415a940120590ad619d94ed11ce489c0ed87050e0e40b417e85cb237e0ad427e82b10dd251ec7f74223a6de0cec14e865b030a05cc8168fbd044611ac1e085e3215e16848a3878b0fee2f6c2e08f890aee4424851446b891242a4127846a844753b4473922703b6509c38286491b1e1eec11144bfa77a17649958a99097e463254cd32b0cb6061481685e1215e12fc562946d158a07ac920825d159e1e8422e881921521714368c3c1091112fe816833f213e12fc8df940f067e427c25f922703b6490428986f50a6a18c4076941115222aa454c8a9308ba1b4454f54118dea144c18f8b1f168a2cbc549845d16721b4685484fb139212c424486d107a23f22a07d4af063e093c51253bd8bb24ef49b7942aa77b1764a16942b24830cfc05381db0f9218c22ecc5d9281d46562789240a31b29ec4f682d723292ef60148c9f231a558238fc35b0eea1ef22ecd411097e40b419585d9213e1c7caab82e713f2177c8578bbd1c1e51ac19193bd13b951ae50a93bd80d206746748f891e4f00eca1f4bbd813202d48548483165e0c8c54c471faaae176481682e712de27e49de80690bbe3ef46748053177a3c9c347464b8c961c7aa07d411236650b40ed832b259f503c9678705263248caa20d48515c60c8c53d4f2780d233a41f48f27288150f614e865b158a2b3c22e90a9091240b4a1e818502e6178c7de90af0b4251ac2dd543d93da01a467483e900e642bc01d943c93f301ec674806913f151b6004946b81223732111c15b0445519611b868aa8ab561c857542b891642a4a158b1b08ba2caaa15c48b215211d4a155441a15e50f60ce8f88a77b064c0c38191215e4ef47c449f980d627e2a1bc0dd09e216a2a16c62d162e42d2a15c48b161e11a485454218a5a475aa0dc9910c0e266285dc04f1e4d2c5e85d8b41162e2c72a08c13f1e294fb6119909ea29b45349c74bd797ae2b12863c66b1c4b15cc71250bba7da299c3038a4e96bb155c5ae4fe59fca42ec0f690c6a4b7116c92d44cb80d613dc90691dd099550261958ac29d5b080c7564f7585ba3dd29f6c6090c1e2c6a9f5d4e509dd4fa637b8a92a7a7082c69f4f3f83223cfa94fcd33041639b27bdc2031ef5280e0f58a02955b155c556488982a6093475346cd8d9a22228a0cd6504fe36ba83ecd351a9e2f8413f82ef1a7933e667c86090c162b2267ccae50c1e2b1a501c50525da53948a043678c1e379a1b2ccf914060d9c1b24cf99df2421c1b4907c915f0c8ca2044c985a618d494f88af09921f9c42b81d693cb01ac03489e487bf213c1ef8cf8a3d30ff4ae04a039406427a0f1c3f503c5113e39a844e8997132c8f453c78e6a0dd29dec90919d14ede80782031ee905ee366817aa76303d4a1453ada01a09f47b253a3813252c29cecca9015637fa9cac1f11a814b2e943822aa56b05dc7f741e383c60c02403c65d100d4a6e18582a6855b0c8c156508b814e4a6a5e8c57317a135f66be8d538416354a624c30718910e2e2bb838a9d07143c08e42bb89b60aea473c381256920ce381908a8c83103c741421d843a20ca2bcc57911cd128628a84a0811f1914320864b003e15ba013c027011d488e1e0946c9287488c4a148dd8e62237245dc7031175185e1058616894f165c2534a69a59656d40588a6898ab02b462a5339a4fa4ce28c2c173230a45cc99281c2a70b0b6ca4e53838a7a1b34a865377888613a295ac5590ad64ad24ead1c90e5d247e1c08383123d1c0638089d4a2b3456403a50f387ea43cc2b7537185b6223a9b6c2d507330c741cc463981ce18e29adc31d1561376e6ed928a962b2c54acf82a6997b0c7c65e48bd892a22f29acc7e329654d5603482df02094ce619f9338a68347cc59047d78fae376a8ccd19921d14ce6ade9218a66f0fd4a774a5b890a296a643c6c123b60fd4643533588b2544c98153318fda1c1c1fa91db2a194c4e297954aa3ef1b0c27d82e5274545ee8bd835b099212ec8fb530d85be52028e7c7ab239d4bde24a94e522ed1136226801e9a27181c6894a5b8bbe531a277d1750c51115e277845714b54ba6119909aa5c31eeca8d52d785da0bbc16152cd8d821af43dd52b59b1e0e0c95a801ea4cf135427386e8a4af177c27e93b6a45b0b94944457b85aa15ea913c33f25991a7e34f84e8a447052c0a481c28c4b18949c251bfa13e0d4c843519f85aa534c96a518380e2071a8b2c2db23e13b3e3e4826c91431b2c1a493bc82730d2c09c9307003e3b3a09cc34b1142029c2738138a2c70d2c124508b86860c127accebf1dbe) (ReplayFast.packedGroup 6 0x218e14188629763082c5d84e718d7a39c22d2c6bd0b490aee27082ba91cf15b44734fe78a7a4cc2643c4d9190d00a618580289c3307ac7f34be3899a2f8a6a9ce191aa51fee36087fa9a8b36146a252eb8a4a4cd28adcc3122b53d3e9758f4ea58f28d43775217814e007c90b52a18e0e4a828b4c0d7100120de1908836a2a7119c560512da06244b499f50e3a2a645a48714a539086294c4264f519b2208447a848378f7a20dc88c918b0a0614049e852bf89ea0b548f894bea51b399c81b849f20a149b6276939aa48f053c0a688329e13149c78451f589f61ba2881d0e9220643a423987ff0fb6491a8e3c47908e62aca8bfc34922fd44c68fa8f32a03f07c47fd47e19b82407c10590968fb311743ec40c184a6024404c83f901821f843ac8503238d1f6637e87d926013b3e3af8ece98ab31546234ea599e2311c2078d0286cf02441b344c98992026415c91308e3f0b6c190871e9c6b38d47528f36a45f13dc035846f245d44be897952e9c3f387c0569056a14f14ac8534405a7fe36520eec1dd0809496e5b781f7176944be89787bea483195498b52378dea0c1290aca7505ae279a895c3d522550b3e1678a7ea40f0b445405063845a08bc09b4ed9a0c63bd414a8ea88347319476f81a31d4d350e76c8d43016e31b28ecc999064629fa69fc49527d531a66348ed5016e34fa8e9c237026d46368c6863524b6210a092c60904a253fc092850323a546fe36d8c78a323183c1279460977b0c845de518d8c0e50828b6c2db24092ef65de85030c71455e234926ca29b0d047bc513f863e0c844c642b988d255ca15bc2b9056d0dee23a860b06f5128638183430ac220fc2508136a26f02ec65351319086542a897d15f25dd429e2968436985702d405d8c2a9a1702e4685438b9742476c8c8402b80560e2a84fc45d08e62b3a83fc28920fd1c0632b801f029a1c02789c07b287e13f401e83ea9a7335c46e38c3b12c6370a687cd0f1a723c4a840c03b0e7d3da60f88dc49ce313ec35786e8889b0e041c1844c9a1f39c46874f139bfe02bc8114e719b2e02d46e24e3f802a4afa21fc43f0115382e2f093529a7302ec0568e0a989f2efc5f6820316f12f6e6948dc3093e372a206c40d1952365c05c902297a304f408b4ba18b1e3c4a3c0c47313cd06ae23a8b1e834b0694812900f035632a21e6c3cd0f012d3e2d0800302dd19fe1e3867e95db0f0424742238cc2088a557c05122ad2a860258e248e9b144c3a640d58a26035254cc5330fd928f614590a6931711ec57648c9a27e2f42463c8631ed209cc71f486384e20a247384825892a4a32380c2350e011e0e58a84368f034e746cb45a58d5e3242206c5a5081916160a485848eaf157c2d695d08eab1794246475391161baa34acae114f64ac456b464181ce55e22f6c5411315172e93e813a8b4b02f405b8dc480cb0b94032457f8d860ba21d1c0a907461a5225fcad925622b92235c24f11f9103661d80bb02bd0f361e68c3b015a313a1e6c0b1016e343a1d6c193191d0e8e02b80a8862304bc09f4223a2da53c20d2c22319c2069484042238352069c66441b985a202120ccc3c10745058e0a683f4812707ac46440778c8211ac0dc8199007627e40cc81b908d600ec03b8dcd0846428c018902d0812058c85b84bf215e15dc1118ff10106024c3e9875307821e244638fbd17160eb2111c163216e37342e5902c82c706640dc859308d600ec03b8dcd0846428c018902d0812088c7f8821b02c606ec2d2823323b1088e041914d012506e60cc80771b9a108c851846b205a4d440dc8753225e088a0dcc311216e066403b93511b9a108c8518031205a102405680931c1e020c0dc4311833201dc9a88f891b9a108c851803108d640b420482230ef61e040b38755015a024c707800301063fc41178fbd030e4e220ccd02d033210320dcc2371fe1066685a857f215e15cc816866b033211ac03b84091b9a082c1e68311216e231c7de81930b4206e47f885cb846e4762188d0b500ee11ac0cc857f1b9a0f34816820b215e19ac20485eb0b3e2f4440f831102ce450c3d987a3118e3ef40c98b8b2b1e2d3c31d825d1c1e3fc418f93ec879b11ac81683cd0b9516162cb8d8e8aff0664484846a897f0fa42c241b98bda4b1cac84199a05a103485a902d1f1201dc2048dcd045606e47de8199215e19ac0ce91310bd617b485b82311fe106e6017902d040a15fc03b8409030e218c3bd878322860c4490384be833311ac1f48f89205a0814029939f037201f40cc908705624d3c83244bf815a564c25f467f955e55ba2d2d02d237e0dd400445858cfe1692279c4731a7101de2c290a300ee373423583dd09e5161603b8dcd08d6161401d902d079a42d44fc807708d60f042c28dcd205a0f3485a864107d242bc2bb87571fe2020c0568e0f147a42dc332859f15424e3a3abc03b2ac51906816840d9b9a02ec85443cd878210342be86410416184405d87d3015a209485480831c1e0f347f844bfa16e12fc7f8458588d6373403b83c11f1216143ab90b5205a02ec85483e9215e15e40ce87830fee02b49c68e0f216e28f633d93048fa700c489b83888eaf3e2401883c1081a190410886110fa620943ab8093010602047f88e0f079a13ce54c90a8879b0fa411b90af17a242da03bcdcd205a11ac03b90a3007a)) (q (ReplayFast.packedGroup 6 0xa2474345f994ce0e6e39a8076856b0c5417184fb0a621b0c15a86ef095a047a15ac31509f614c424a88b5116e162c15a8fe707362f7c27280f50e0a17e44324561aac20a9a280c06b26ba11e48b4439983ca4ce2196ca5f073225fc2808a230ebe025427a832d00124dbc52b84670a9620248fe89170d4d14061cc897f09ea0cb400480e905aa158453286bb063e15ec29083070a021bd490991cf0ff915861538527065a00241cc897f05aa0c2c96488f114c10cb61cc897f09ea04f41968137012a0c542b08a65054e52fc97d87fd14ae0ae41bb8a608d4f01f4a0092bc87330e6453286a721ea288a3f4ca17054d1a9e15387e90012104c35347e989ea52fc40487c7073255845324399a5521fa451182a70a4e0c7407588b311620c2c1668c5b06b633bc27584bb0f7a1efc28487ab22be0aac388825f0d4a23741cc8a608fd352a43198657265e295a3bcc7790f691f9e1ea83e109d11936195864c8cd355fc82a90d90cde433a32fc669207a411c32f90488cd31f9c3348663209d1f9e820903e8f6b324c333866d21a51de6332866f21951dce3b980ad016a36e23b9ce09017634323b4cbe717911c660f78d21093e361a32ac20703f6393424f8fca8c8f45c476845dd84fe3aaa2e7c21320a513fe69d8d41040234d2279c1ff1fa912e629f8d3e88ff44248b5444f9d7a3ccc1088d50866f13d42938961273e0a141468f08830f3edc80e81870322064c7be8cd712124242198c51102390c662e787b4862751dc431828504de38ea091c5dd039a229494c41078a0222ba052c47f23d1027e279812280cf0c4c18c93eb020e0c4c199809f00ce26f418c93eb138243ac400878d23ba0cc419b871906260ccc033809f137a13d443e887b014a1b0c9f5833102e60b1c07285e5281a49d495c433788fa1b0c4b9806904b20b743238b0d194e405429180d300f60f749e189b6853713ec227409f8626027c9f58319020f0cc49e3409f86261c64189833300ce027c4dd83130d864fac198806706660c643b9896f02e60b1c27080e509aa492c48d8337137e1bdc299887510e6076c52693ef2572509c13382270482547481780c90bf2034c31985db012a1954a069185135e018c71f84692ae61da414d876309fe03fc25c84bb020d1dce12c887510e6061403482dd22662fac65392b9136601ec7a3945c813f027c189871986320cc4a15464784b23254aa3816923890b4e0ab89b4813f14cc27a85270626484c3ff915f0b8e503c0338333013e0dfc44090c50dee180c0ab870d10e21a94407409f89ea149c18992130ffe457c9f583312b8e027c9f7429b917e0c6448d93eb0662571c25791f3072e1abc06f81812866027e37a83310a660c649f581db149a4fbc11388472a3a180ca02864680cf027ca16831306620c6403393eb278e253c4a9942b014b0c6448d831306621b0c9f581db25fe4ae45e992cf04ce00fc0bc8a3500ea5032033c09f285a0c4c198831927d64f1ca1584fd06620c6407393eb278e2d0419b8b450d86253c4a981db149a4fbc9cb92b917a64b3ca8e86f507ea034c01f93b50bca4b841da806727e2503405294c50c6602540318b2d08aa0b4cab98a2d0ec61f9c07f885709761c620eec3290601048e4c58b0108de2c6a052d42901de0e5c09180a503b9027e9f5831906260cc49e3809f2855048e1cb93b0813f0c4ca16809f27d60c6419895c723661b0c0ed8a4d25fe4fbc95c92cf044e0884a8e826701a64ed40b981790c0600fc87f9427048218cc04a81230fca503436b829b0bf1048e257838f0bca1a9497a80630dee039c3b4870d0a06048c3b9877923ba216c3f44769908621348c587690fd3075c25d80fe813f039c18c833712ae246c9f583312b8e1b0c0ed8a4d25fe4fbc95c92cf044e0884a8e826504ce1bd41fa8173280a03240bc8603007e060497094270d4a12b404f83b10c662cbc22a8a1b10861c3428184ff0fd150d645e8ca6a85b4fac18c83130662507c9e380972857076c9509319044e211c110815b0c4d504e0448d26a8231c2c66b41338d5a0374099540f86320cda9ffc0e905a2421ca2b810098ab52b462a80b1016e3462970c55f0b9e1b04acd4a8f951e1bc2918c2851d45078e98083f500460bfc13581e28b4b169435892e0943313f49184337a7d60cda450ca1911413cfe1ce842c992b01a416e8b0d201e0a3c0d64a19943252a2645c5250a4610da0d1c0dd2415066e0d1819b18be06a475a418b99164ffc0c58f3e99174ffc645818719294ffe65b818b1ec94fb6211822aa60300749804f39aae23ce29f5c2e30625211e42394aaa59f4aac423c847007e0882189c32b0626076c967419d9bce1c2c6f5419b834606740cd8c72a7a3025cae553cb98d631e43858c74a77b3c7476181931db94e7e27a80e70ea246e24b0c4f501ce25848dc539d9d5209cc755539b8416408a99dd33b24250fee23e83faa7130ceca76534f88f2550a99fc6e310214cf699e8ef6a66b071436b8a3aa083197482052318d8248c2998cc7b1dce02dc6a8532b86e20732993c06904b22912982c06314894c060f08630a5df11e42654bdf892a2f7a965d14b2595474e069941293ab05dc11889d48ac315848e995c49483116c52040c188b60302111c19104451d4e2e787528a430c7c2904be389b22f8a6a9c20b1aa5) (q (ReplayFast.packedGroup 6 0x4dec14d8008895f01b404e839712f64d743ff915f04ae0cb427d839b09810e3604e897d00da13d41cb897b00d64d7440091dd079e25dc23c80c904ae0cb4298849509962c341c2838d101e4efc27d86c325ce038462f8b9f22b10e5e03684f5013a032412b832d072e14ac4be84af23e61a9415380df0dee3c24183877e8a57027412b832d09f201b4064852521d21ffc400915f23ba13040698b0d00fa13244bb878f05ca1a941539193138e0022264c2d1114d13060648257065a14c48dd86a5054e464c990800881930a9c036809d098213d412b832d0a6252fc40091dd09f611fc06484c90d4a46ec8d380d3021e0e145868a3b25de01f44bd878f0f0a1af491944c98192095c1968531013a130403684f5297e200427d847f23ba1bdc784852b1892469c0698385161a4bbc03e897b095e1e1435e84c88a570274260806d09ea1bdc78483070192095c196853109f611fc293813f10be218435886af0a56260c23e85f903020c8c03e80e52a8d17e6260809d04ae0cb403684f5297e200435786f71e120c1c064853109f611fc8ee813f10c225dc1958a5d079e01f403192a11285032604e84c100da13d4a5f880123ba04fc17182e7019225da295c257065a0274260806d09ea52fc35786b10dee1ffc8af85270e1a180c7848307027e217c39a8d8f148e4a8a264c06d013a130427a86f71e120c1ca5f87ff22be149c386813f12fa4dec39a9557098202744be806d09ea52fc40091dd027e095c196853112ee48cc49593ff05ce01f2260c2a700da130400484c9012e01b437b833700d201f435284f51e120c1c29391b90e2643d412b832d0a6213ec23f811f01a65574141826f0a564b4c50f94d70e6a3dca295c2e704ae0cb4357853109f611fc194829b2b8e4f640c044c980da130404b8257065a14c427d91bb01a64f54020847f00121bdc03683372aba018c03482cb00fa48f499586ea898302748bc4413a97e0a9a1cdc527054d0dde165955d054d027612b832d013a0c54544409d854e002403684f50a4e52fc3ff915f013a095c19684fb001214c49ea91bb06fe010406980df06ee03cc89d833b021e53b490c437780da13d4a5f87fd23164c7440091dd11360b6c1859181098204021b2c879280a4b1a191c3390d9a201215cc07d05be01b4a00955900d20d7c082831b01ca04ec04a80a70d4e119c51042b585b6037497e428989da148c909880123ba465212bc06d041f43bc3ff85c702ae0a9a0bcc0dd244904ce9839217026d0436a4d8a208193297403e40a5a67e062a04ec6a5232501b6036809d224629aa04ec315013a260407380c9144a0c8c16889c511260ab41b2876302d209e413d88850a9203f45868c53148613ac031807d065a0b9c2f2853108fe072204ec315027a2e1415385310a661bdc196813306ee2c5a036c8b5116e002403689810a82027451282db01d2029453585fb11e21afc1a18a6723820a9c12d863325620c2c1968361092a14c427d87c10f8634fc8ee8835110a49e45218a4f095e47cc40e86db05110296004806d130202743f48a24813b0a9c3af809d065a0374199800905b613c4185852b2ba61ab49f48069053229ac03e825f05ca043204ec0f30a8222d445b84950a621b0c27d882500b60a9c0528a59013a4e0c22393fb07ea1ac44e440a5812a22d445b809b01424fec2988333001203cc2a088b50d8613ec41293b5277e272445e83a92802165416d830b0d5e0d846ed87bd0f8629ac3f182b90eba52cc5338463149e296c521406d80da0d340908a25041e0a9a036c0a50a7e039c09088b5116e52a416d94d914ce0a9c3299579061605e4196807d092a14c427d884104ae441c8dd8879234e1f04069856f23ba03f41ca806c814b0d340908a6b014a0a9a0bcc98101ce0b6c1a688b5116e0294107957914d62894196853f0d7e0b9419e94a929b214c427d81791a7e0a248d089c885131c0c29f8d270a6212549fd94150802043c58b8f02841f0294535898101ce002414e82d5063a44e4185832d06b633bc27d87bf0f82140c284915f23ba51fc38886a50dda272458b80d3095e51e452140a58012029450b8a24814b1bdc4c08009119a029419640c9814a0cb406493e9054d0326052834d08260b8c183941e814b1b0c45a88b70a6213ec052830725360024171832901921ac4357820f00fa0b74aab880514ce1b34034825909c250d2107c4fb0a6211fc45a88b703030ca417192a1146a4a72064c0a52536002419482e3060e13ec29886c3116a22dc4e491a70dde037c070858b03020b7403e80c902f219320c0c53109f6469c052929b00120b8c36186ef0b1647b439a89c901c2037c153887906520c1c23f88b5116e4a844028629030228d42e693d71c7e4a9ca0840a589f6039c052800906420b6c677835b0a0614243df917b22be034c4e486a523260a9a052c31505124f0c9ea86a5041e0e6c18a80a50a7a13ec2988d3f2a7e299c5218315149e2c5c236848f2149029629e82e309f614c423f849d078222e469f80a5162e3e1484190a105ba24a2107c0d3054e296410788b90992299a107ca59041e290a144c315070a0a2452c82b5148617e41d584f70c6a11840358a1b0fa90ad615386f711720e3c533918d149d0a2618a82e309f614c423f853d056a22e41c78d3f162e4f5c7c29083095a) (ReplayFast.packedGroup 6 0x14c435282db061652743df915f0e1e4fe430190c512410d9614d84f52a921ffc400915f23ba114c9e284130c06125c47a825b06c9125e14d837f2766034c21d89011d224f8221dc5270875114e14d845311de249c235c52705b60c2c964445389ea552440091dd00420a6c1bf8453120224fc9e182db01a6223c453892f29ce238a229c8cb09ea55244018835101247f43ff915f08fa008414d837f0c0e10ec47a825b1fa219c42dc8633123e025406195e106c910ee00f853d06fe0e0c9ea86a50e1a1bd46934413803e0dfc1c1853325a1008627e84fb0536008447c88f511d6148c41087ff0b8e0cb60ab8900804313f4010891109f624f44a5852310421ffc2e3815712b5008627e84fb0536007c1c0825b065a04fc1b28413121e11f48778803106a00849e28603256e19c2010c013004215b4ac292170899104e27d84fd04b60d9414d832d027e004c00d807509aa01ac23d84132b0a33ec3728b5e882715b412d801300424f143018413242e04ec18d8985019d104e23d806b04b6007c1c1838121de29144018095106a54942294365803e0e0c1c0890b127601ac23d90eb148a200c04a883508a61134319848f0ce2180c9e2432d84b6004c00d84fd00ea13ec19691d512150cb6009801b09fa01d419686a50db21b7ca378c7b1e0e243c07d882e865b13ec10b8013003613f403a837f1c6a1b9419682db1c510cb6196849f283a3bf2196d4691e090a9e37b8cbc821b0cb414d810d11ea23e406e930b120104361538307065a0a6c004810d003e14f424b838106ca24ec9ed80dd05b6467c1b0920511ae1f0407286c323ba13a407e84fd00d6243a1b2c32d054e0c1c14d8009021a104c1b2893c88270a9c1cbc30721d620243e3938486cb148c27882db23e2484a153c5670ab218a42ac8013054d0cce11b820e865b0a6c1bf80130ace156431493c327aa454411385670ab218a4004801f0a7a0e0c499870308760bcc39b93d923610a6e03380130ab20a6c18a82a7a2a2089a14dc0670ace156431780c90c5101b62ac856b0ada01b2114d3f30011089e2828008841f385c113800883eb3d4c7b182811c710436129846a8193007c240864f0895027676593951dad01f611481f5001101b635f8dda80130324183809d00da0c5400482a70a4e083c14d898705b6559c073939f259224c4515810d00d229bc524807d0bbe0b94ab5429b841e01b406482a70a4e0c540048307053613d416d94bf259220244c187c70e621aac1ad429b81920c54107813f054e002403682db01ce5574abc80d326220cb2107c29b06861afc92a88d90e060324153806d09ea52fc40091dd0ffe171cade8541062a002416d8157065a14c427d88a308fe083c0698f4501ca040214dc06d01920a9c293831500120c1c04e88c3118213d416d94bf25921ffc400880914de171c8af91dd0f8e055c1ad8361065a0c6ca008531235e043c27d89170bc24efc23f89c91456165435286af079e363c38780630c0649140e6420f89f6272415c86db0dae16c20c0c2e506c9043603680c9054e149c8dc880123ba039c18a80092af24dc419680d32bb90326086880123ba043440491fd01920e5c0c0820f065a14c4004809d1182230c03683330ebe0a6c04a807d0d4e4c9c239846714de28bc52a4333801202740368987027e45bc9b8429b922e0322107c009013a01b429190ef1002477416d80dd241620bc586806b0d4a01f43c78a48830301b41078531023a14c404e839701920ccc4c380e71182230c03684f5012e295415390e909f60b8c400847f23ba544403e829b288a18b49eb86af03010e5e891806d072e083e107832c872f032487d813f0e75043603684f50825032603680c9072e04fc004810d09ea0a9ca5f880123ba575496a4397821a01b427a80c900120a9ca5f880123ba4b5406987ff0b8e12bc1a594ed0d9248a400f853f0d7e272c8e0813b09aa0e5c15cc53110822722086c2a7095e1c0c0368527057225dc35f944302190ae603684f5297e200c41a880923fa1f1c40091dd0ffa1f8c25787031136227429f80c900120d0cae286bf11e2272c8e080852a621f2409d8633046211f426d8d130ce6287c2dc85330fda147c51083f707324f7c15c8a1d023e00fc8c144af81920274515809d00120b5403680e90982295445680d3023e14c425744c1813a002416a806d01d224c452484f5054e52fc40091dd25aa034c8f992b1065912be03684f5258a0cb21cdc80106ef477412bc0e9255d032604e8257019204f48918986819301b427a80c9054e52fc3ff88010b8e47741bb839782ae0cb21bbc0e900da13d499080d32559095e153806d09ea52fc3ff85c702ae0cb406482d12aba034c8d540c9813a448c515409d80da095c19685310192027427d847f07361a948dd80d3072e0ddc7da4397862a0e5a1cdc09d00da12bc260807d05ba01a41cd939e89830a9c1cb82e7013a01b487a8257065a14c427d847f0dee0cdc031806b21da2872257c06d09ea0e5c12b832d0a6213ec23f809d01920b8c15386f7066e52fc784806910020c1c7e3807d23ba3ed4069920105063af436b82e0872f02740368009106e15821c6c83706420d6a04ec09d04ae0cb403684f5072e25ec035935d0ffe20048af91dd079e25dc25782a701a6149c37b80fd161a0e3492782db00fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc6c29d810081f3006c06780c911fe149c0a4814b0536034c8dc955d12c2200416582dd00c648348ee8887039216e42f085e511f603e4474429b91fe0a6c073913911e613ec4e486a509ea149c19688c52526240c226838106360c1c18b432d8a4e46e43ff915f0d4a05240a7832d0db6419442983072a76240a196c4f50292053c737832c853713d447f8149029e0b2c168829b18fa231418386a5065b571c18d8317a2fa3c2200dc01b06ca043c18b832d0011006e1b98365060e0324229848106360d8c37b8527060e05340a484f524263c243ff86a522be475c301801b044b089400443638a4e13d490987ff0b8e055c4a08363029a053c91b8f08890303242408372892f13d416d935688a703241b9845309030d94183918088a70c6c226c14d029e3de2209c30708a50e0e09f931086e70b6c0648365060e0e0c1b9887b2ace2384a6c838d12c90dce1b283070192052c0a784130af6238419d80f30d860b221b2c0c906ca0dcc9d586f529da0c6c0a68149089a21ec24b8009061225e42404497a7a224942928473284a120619c88e0889b0c2c2264373870253b418d8965090221fc9c488e5059a0c2c1ad83730f891206185845385b6114a226ca530a4e475c301807c872f4f440044383872e03241c1844d12be120416582cd1ece0ce447244818616149c964445386b633cc3e2444d819e03241c18737072e0c2c16d838d0dee11341858527259221da226c30b0ad205342ad814f067e0bf418b80090c5213d478491310d4a043c226439781920e5c43d84530706259441b951888a7256418394ed06724db4470439792b205340a7833f072e0bf2226c14d0292053c1898f4888973af477b827f1e6d10a63a49548882705340a7883312c903260648383829a053c8a643498d96052c0a7834901e60b221c0c70327550a6e0a4814f05350dfe06788f685370a6ca3b4365867e53b21b1c6a52bb9032610b802101920cb60a6814914a10c4e4258830803705340a4814f0035032606482d9821e085a064c955129e1bdc06788f7142e0c2c06482d91526577449b42d991a60524008814b00321b6c172889100e6062a15ad0650db639ea14dc149029e043618988c68193033c47b814905360024064810d05b2054c1258f548537033c47b894f06160a6c16d8317210d0a6e0a681490296043439b81890d06089210bc14d0292516c9768008821b05240a58891021a1cda067d11d019e0d8c033814d0296085c88d8242842f019c004814d029237da086c5e10389033e0338009019305340a490e2817f4fbc004408f8f8247743de918b223248448e692008103004c0a692ba80db4ccc1074021862e002200fce1f1bd5006e7f28f4305024d12009c06d0042007c009864b12ad004e036829b00420cb44878013003601d447c806b11ce21d409f832110a2033c636406d8042239c010832d053601b4475847900d6023c2938013003601d400f837f027e21a46378c7112c2120406993c3277101b6036829b0026006c010832d00ea020405f88e7027e51bc43540bf89ea023c03694bf010220248fe8021065a0a6c473801f07060e04a3880950026006c03a837f027e21ac03584790192273405f8c6f10da1a1c2078c7480db023c14d806d0a4e0084196801f07060e0448a890500d611e49af87fd101244648fe810d28e202549b388e711024e7c1a994c8821b0a6c0368021065a2454009801b00ea104ca37408f821a004c00d8021065a01d414d856b0ada15644b389130e62023ca37891f06224392086c013003600841968075003e043424089131d22112c214847911550436086837f042e13ec497892729ce4f0c47180d30991085e10b84f51916484c40091dd00420cb41b28907056a10da1b2c10d00420d94473887086cb004c00d8021065a01d414d837f06ca01ac1c38c6f0827239c09f43658042244c196c01f06fe495a10bc10d00420a6c4738868821b0a6c480808189ea0c84679917d10b21c74319844b123e115404a8d150a95008614d837f0042020447e894b042e043412a8895065a248c874880123ba0d942f2896900c6104c49e843b81ba4f82209c37f2786034c9f043659296004c00d8075091e2734488432d81020a6c47e894b042e104c9e289110c06256c035955f0ffe457c21d95d31279085e23984791246104c488410d8102252c14d88fd12b6557c062c80905b60c2c8f7408186ca13c410b847d2a921ffc40185c7106a043430180c5010219c42098633123e025452281571d21031610b836509e255243ff85c705360312086c21706ca13c4aa487ff0b8e0a6c9e28081018b096c1964081842e0d942789549101247f4291847d021a07ac22984970c664cec2b984af018a030c04a8081089a123c1e084cb0fa61302265c40f098303748cd44af842e11f41b284f10a46125c319933b0b72114c010837f00c601ac4b489070c0e244a24bc453042e00841bf844b123e123c04a8a45264e018c4b485e5111a181c44b4453842e0d942789549100620d423e837f1fa219c42dc86330896247cac480952609085e10b85590ace254c31384970a66228a10bc453053623e412d8365093a00844a984af29ce04fc10b80dd1c6112be46b806d054e255a24bc29b11f24a141b244538c064f14490860712a50d9614d837f06ca23e449d895327aa) (ReplayFast.packedGroup 6 0x2d041268b430dee004c091808506520b8c3618b4100ce00244a392a1061e2a4c59a853109f611fc15682e10dae0602156c01300ce00245a0830f142227ec7ba424d8e66004a091c2d100260934508835d055a0474091811e855b019c004853305ce18b45b54123849a284400982e706ba004c19a89bb06564a841268a1100ce00244a3837516d62d748db86290b26071499588a514c605a43f281e5055a048c5a180cd065d09361ae801300ce002412684630a66047400980670012093416b835d0ca61ae4033800916d6403c10681fb0836233c7e246b986ba2d04009806700120c3c35c46538026019c004824d0ca60dc46d2465385ae004c0338009049a3652231c01300ce002458d862d162e518219ac35d0026019c0048947027a0cd40998bd128a633b401f8b1b0c5a2c5c4fd80911ac90d7618a8012825321044e4401382522d0c009822882531c5c5a0873715be04a41858076868f529400441298042004e56f812906ba0c1c0098b43068e194c4dd80f3068a3d1409d936f012a093c9fe8b2b0f7e1f0c3ed875d08c62c045a093e90dfa2cd48f98b1a8ca70d1c0098b4306ba0c1c56f894512920c8431c835b0a0614243df8b4122be10f60148710868f0b6c56f401395be004c16d843c80270d74094834716821c0c36587292912194c29f8adf128e26ec07989171e8a284445080690dca574c0098b34887b04a45a087032912194ca5886330a7e2b7c4a393fd27461ef43e087d90fc6477458d843d160221ac8ca8b3486bb2b7c1ae824f061204fc76b435d95be04a487d8b410e6e0c3403b412995be0c240944359863e4c22094cadf025226ec19f824f010a0b541ae894706c21efc3ed83592452571459581e50d7e2d044e586fd0b962c6c299811f00720f321accadf16860c7c1ac435d860e04a44dd8541010a2b7c4a3833f1682093c5d692b116862cd4364883109f6043c35f8013238104a60948b2b010a2b7c18e824f110e0d743de89c529a22d0a443c30915bd04a604280eb15be0c741278099025244643de835786120d5a1accb4315be0d645a04881a086398c14a8f5c90ff2164377487d90ea09e472681fb1a4521ee13c8d2090ef34ec1048d4a90eb21d46c981ef1afd21d610381fb1f8521ce6238dd71af6258c6f147199a56347c61689631a590ae615c8719040e08246e88de5093e34ba32acc410caa32145ed81f11ca6127c7f44719a51a084c53e46558caa1c6453e42b9990a2f6c1058e872142127c859401380260ae20c0c01303010c8e00983228733004c1cc41238026048a438c0132671078e00981e28b4b004c2d2486d80264ca2435c013262521a600989d48717004c1c541638026058a2f6c0130bd9172e00985ca90cf004c99b4865802643ca431c01325991896009862490c3004c643485f802626a242cc01323b50f2e00983ca90af004c90c46c580261b123ddc0130f752146009921c9097004c93e484180264fea07ac01301e920de0098a349063004c8d748218026210240ec01313a1201600991c887eb004c1fa47e9802644322b7c0130add008e00980228fab46c4a9e81f91ea11e3e82390250426367a1b1c3632685089e115822683b7076c00442f58f1e0bd4113478f85ea54a233bc677147a3e0a33bc283050e3e3a270c2dd25490bd6009801b092628ec06688450e0a038c298805709c2349c26a93230aca157c2ab84e509b6109c943862f2872088417a808b03c6470c24180510cee0fca2f3c3c10bcd015e00984e109b6015c88880228f0b0c3c18489f08ed3541455c8acf08c22b7a3b1c7c90ebe1b9a3a4c01309d217b4095808c8d531d24354939c8e93389c71482711c411c762c7951e8e271c4c5dd8c1704fe3012389c71321f22f12389c2710516302a326c64d16d10cb6727832d0c691b36983913b04da20ca355cbf124362e32353cbc91706080c60146478c8e3b9a339c431180207c45c04671a9ca34fc31485f70ed119360f88bb6865b0a34140832c8c6b3f5c393436d86da0ba2302c0130aca006c2ed93fb0ab517e65b68bb304062f522d8ce3703e234722b6d3d31da915ae1408f048ad315a47e98101093e463a2b4c1f303fe29f22b3c5670ad209cc6a98e4c8ad339446bf45679c2607cc0ff82731b2503ee94f80fb188e082c65b45619c02156413985048ab715949e186b28997132c2ad905b050242522adc4cb051a09cc83b4559a00e36bc0f88fda8a774f5407144af895e3a82295c2731b5d14167098e5489973a7c73c82751d01130644f8ea105de12be13990788903497c80382031b5d114e042860b0c122a52226c4fb278644ac939438197de2dda1b1c36304224144101836286e7391410593e286cb0d94101821120a209fc803436586c6450413f82051b250d8e6f282051b450d2679d8df31ec23dec6df827f1ab10cb69a48ffe858b0c5c162845d08ce2c6a18bc46908ea11f458742c5965611cc588429b9a8a1ee20e4cf9d041635aa080d3e71b0d03e67d6903712c6411a067cf4f25e63d8a064c6050859006e067801b01f2219c06484f511fe149c0a4814f039252fc08087ff01ba457c47984fb13921a949238903193e0c1c14282b51cdd072600d80cf01f2219c06488ff01a6040627a94bf0ffa20048c591dd020229b446241018296053c361834901e6240c16294f30596)) (q (ReplayFast.packedGroup 6 0x6ec89448298c024a3c61a937d1b3520862e4856e851728ec63e810f051620841458a3b18fa043c75d428b947631f4087828b04e23bd2410c2751d511f9e7868d47041a3aca3d3cb9f174e09c45d24777a67a3c1a3a3c7470eee406480382731ccd1dde3bb87a704e639a432e8e648f4f405c32e901a8eef402432e90048e8f1d1c330866b1d3241c4139908e8e8f424c3a382731d2e199474e4747a0de199483a46c5a96e1b123a2c2e90dd501e61e080788e3f0c1c4fb89fd27d227fa205c40b00bd1c46079833b05911bb6402872e8d6f3bb41388efc8ca306d41f746459aaa02bc6fd4639886e11cc22e8b228bbb02d40578c34897702cc469447f966602f468541f583ea11fc72d827f1cd511fe13e928088ef3b649dd8e3288cb1194606437789ea0c1c877878310020ddc53f4469899a36143744465978e09fc61344619e0a1774774439b873643f222fcc250cca3082227cc0f179209fc6144425884a4922225c69b2aed10f615882af0485104e9d68e6c870704fc22543138d960b2214bc3131ee60a5c83d418183023e3c7b682811c8506060c0906b04fa3a4a1adceb31dde09fc791434d9f223a5413e906c852f0a5473e42639dba351c0568df4830309fc14a8e748217146cab6830482132074945410588e611d400940eb92de00a44f640d98ed200a406c80131346117c4d840d981d6036423089a081d711dc232899c81b326bc0148ace813315b478140498d061cda014c099060e00a4024802101b20b6c209838d063603ac5518aa52aaa1c0c40488d90f8e524c04240eb860e012416d838d09ea036401080eb167e214c365873129362cec5939197292503ae183804905b60e3406c80210036149caaa939f1012018c3e3930d292603aca5488530d961cc43288a0b030205cc17288c72a0d03ae507892d16790366144804981d600840828b3701b20124a5486330d865364a4d801308d22c8a06cc32101b1041601080eb060e039c16d919501ba13c48ee92050f8209441ad80130642536402440eb81322a7c07395791551036618382db0c720d6c28185090f7e023c8af80dd127224d421e8b3680932ce40739579168900a602483210052113c1c18121069a04fc16d94d9004214c427d81e3049e222476a82e514290126014844f07060c1c16d835b0f7a4464a6480950f8247743df87a70c72042408580e7013213eca6c80eb12a225345a280210a621c7c67b808f0c6612ec35b80d301b204148dd80490d4a1d143a38263052e054c9308a1281d70c1c16d835b0f7e457c31c85090a06039ca3f87110d4a180c01085311392078c087907d17c208441768eae8053113c1c18099069a0c1c46a88d105b62aa423f863906b6140c3df80eb22be00a4555447f869a468ca20444f82420d3409f80210a6213ec0f1847f0e6e12e4227447f804214c40f1847f10b90e0e0108383060e0b6c07384f501a6093c902438382420d341c1450796ca2e7c1018ba286af45d42c882d681d714c439894d901d5049627a84288133026401040eb89f6006c29f870322ba1bb432288208133026418e824f06ae1ef488c94f50f8a43dc3e091dd060e1ddc28184f521fa02cc1e7409981321f9c075831d060e04948d1801281331f9c075831d060e049450b8013049e0d5c3bb87bd0f7e141c88c87db29ea025404c8b2f236a443c58f882916091f9e46e801304a21f9c5a28703063a0c1c1ab87770f7a1efc28185072232455c3ed841729ea2cb458e80950cae54ca46ec7e723462d1246cc7311f191f9e35d82cd294116562ca93af29be1f9a29bc55325c111a6ad284690a6d0656070819491af15cc2d081970b81234e82c8b3301563672465c5930499231e2cb86db0dae072c01d83288f6b164c45847799fa641440ff8da28ab33f0c2ac81ff1b2515a62b4928c8cbf197c3bc866b0f6923162f0868c9187163434648c18b6e15ba45ed013202e19fc65348b98aee0f0c2cf9522916f36cc69982811bd522d6736900d0502415a459c1e10119215635d80e923a2040a3d6cf4b1ac207c47ae4783a1de1ab4a4a435990aa1eb41ac41eb83d61e0a260c1eb098122c60f5911e8ce307ac556406d83d601b214dc1eb053512e60f5867088ff07ac25c41e383d611fa004c1e3001116962d28008915f4bfc0044847908e0022456d3ed001122ae980800880cf019c00448a5a5960022451c1eb29c522860f58b16913f07ac5ae47cf8f9e0022431c86300111896312800889df07ac277489da44e002244dc1eb1629225e48d8008912b07ac44f489383d6395a448c1eb1fb922360f591b6910f07acadd486b83d64dca3ddc7bb00111fc60f594f68fb307ac8a244a783d6129a3dcc1eb13ad1dae0f587b8843307ac10c4733a9820022364d42700111ae60f592e48ca707ac94a462fa5660022316d4ab001118a6a4880088c4707aca334621a806002230ec1eb2741186e3f8800888c72f34004441b83d64d1a1bac1eb26650d760f592e6866b07ac3b5432f83d64582195c61d001105660ac8008865307ac8a8421b843600220efc1df001105860f5816085c7186c00442e18c46002216bc1eb0c5d08ae115800882b7056c00442ad8c420022110c221001109360f5862883c30784004412394064b0c00440298052464a009c01302460d745a0806700120c3c03b412386ba) (q (ReplayFast.packedGroup 6 0xff49388723107d21b6983886d026d234e84181ff1b691f7e09a87df1095231e2fb824c8cc72abc03941a1807e045a01bc0370342198a461c5f71173164c16b48919b0236540f78db483fb07f46de487f8ce209b2430c861040e3e1a430cec903f634ea2a6d34d02c2003c2a64829866a155c42245cfa05a173c6d2406d80da08823dec685044d116622c923a86bf0c7c1af87bd0f8a462c87b92db230d204e22583f48fa313d48ef95548ed7045c3f880868e8f013c07d462b8bee18aa366c5310c5919fe409835e8a13039c190835f19be1ef43e08509231647744ef871a8327064c86346638cc622e22eec01b10fd032629980c88ab715542ad456786861b321ccc14d0731158eac082208897158c225429b8536008212bc4f104ad15964298890844b37dc11245618ca60082295c76b00410886976822084cf0ce4a7683f505fe4a84133856e89ff053c34d856e89bf137c430407d82e6112c7f787bb02b601f2260c513060512ee1858bbc895f131c9ac408f8642023a23fd1371871112e2af85532569023eab082db011d0c660f28022860b083c31192ec853f33a4683870b1a05098e0278080816b098c05a8d09017637c205ac0b52b2909a6084815f06321774625422b82b208aa006c00d037a0b5c3464219821220b42ee88d51895042625d847e81f71f9408f4087810e13fc1038eac810f13fc76b820d1d4d009e043814d010203d413440259bb208246ce400d8b26230a005c35d0b2e1ae410c928f0076009ca6f802518322c9434c80fb0212003462e8b49001504260c28e6711a619c432d85e1081212ba006c35d04324a3c0138c19170e2c9407d81090aca003416586b900760c14329856105da3a34925829f010a13040e582310e8d0c1660c8b25170e009c006835d060a102429543058432178432d80fb004e0614947835d060a3a3c33f8e96860b08642f0865b01f630645928699004a165ca6f8185251e0d74182867f172a002a182c0fb18322c9434c80250b2e537c1ae8b97001504260c28e791ce6234c338865b0bc2102433f8e7681f730645928565170e009c0068219251e0d741398109060a112c32980fa89831b5c260444b86ba0864947802718322e1c592800d04e60424182844b0a5719c407dc0b701f5112e10c800d0bc24a3c60c8b8704e604240c2852a860b0614803900311a619c432d85e1081219fc8024109983200942cb94df004e1ae401d8b87164a33045aa86990017002c28f4025801a0b2c10c81850d7200ec012928f06ba165c288844b094e042446986710bc2102420f81cb060a09cc29587d1194a32fc65d8c3700be07c46618231193114ae13984090cb614ac802867f200514ae32d8409016e36b433f8daa895f399462c867f1cc10c1694786b9007608640848511094e19c420f800d05960d7446985e10396165c225851d0a560c1411c84ae8a5708bc257c3191a46398c05c8c588633235482c815e821314442cb835d251e112c013800d05961ae401d82190ac212bc463822f021209cc7338c5d016237b2084ccc1200e02c470340fb8a5634ba013c0fb004e1ae400682cb0462086401d859702920c640b981e70ade04243578315060e0dae16882db252e481c9f48a7881f7180c006835d0b2e159c1ae869b251e2342013c6b9043200ec00682cb03960d7436b80fa801b08640c286b900764a3c1ae836b001a06f4468869b004e0bb441486db11b223741058de30cd615cc2d090c70b7e012c40a8c3d186e059c152914691bb413465b88bd207523660068219035e1b6c4148fb1041635ea013c35d251e234434d800d0db6009a414c219001a06bc1b586db1f82003436d86b906d600ec4148d0291a34f0c59248299052086400681bd06d6234405b8ddc91a34a3c414836b0432061445e80b71ba122f6406878b0fee16842bb83c712c6518c2e04829843200340de81af06d61ae401d928f10521f8665880f9812203e23b9ce611c964df47324605a6fa35ea1c0cb5316a2147a063cbf717f2147a013c36b070220a42ac84f306d64a3c41493e7028e086400681bd035e1ae401d835d0a0a32c47d69047018e0f1c0258577004e20321c0c36f0416407a1b7cd9103e6379a04cc4d32aa50036006877306de0dac04c400d8d720dac70083810d2e08640c2803b251e0d743b987e10e6e196c2f093c303960034118822f081202640898a272386181480c8cd3016e36f23f0c59706ba4a3c2ad82ed0432052440e8869118d1dce1b587e08d2f2dd45f48c128c0b0dac94786052026082c6db46058c1e103c663824f1051003645e800d041630e46db867f1b75003666990890cfe4232005d28f0d72003400585970c090dae6c288d10226129c34c86710d724a3c01d821906ba234c2cb844b0d2e0dac3b98305067e04fa3b9c2190d7200ec1ae928f11a6234408984a70d323614338859708961a5c1b588dd0bc21dcc46388d891bb4e9c21248d98bc21a3c11b8c5491ab416461547738812196c0c2928f035e08bc45e813f0a8210943b9436b8bc21cd41b593790de2133c212868f04623862468d28f0d72003400585970c0a2342469c5d9113e4ecc2ed46058a66181416b48d186ba0462080c1f3039204046c5937d186520a61ae8d2304323684468869b1b2609cc6ca81bd035e367c4148d6c91a3129c2988b2490a7) (ReplayFast.packedGroup 6 0x3e8c652937d200905c6019810f0016044c94784b7006a0bbc265885301f2221c07c84cb030a06f40d781f302e2340486a8fbf117a43020f9c0b718b905c6140906920de3ecc45e8cc081f341447338281200d00d6947800b02a2033c3bc81f302e2141401a91e1051a406442981d9196207b407c4171a51e4f9c00580cf0ef215a40ff86f31c9a1f2c140828d02ce3f0c700885303b2325c0e482110fb215347e7829d02e108464298c97251e4f9c0c281bd117a3f3a0f9c00b019e1de494785691b42348c6cd889b05020a346c98e0110a6076461a8d6d12c607b46cf40cfa51e002c06380cf1c2607cc9048dd11bca0a347008853188607646bb8191117a37740f6c1bd0fb1076615881af0a99033e00580c7251e36347e98d2105020a346bf8e0110a6033c3ec854d05620402067c1bd035e0402063c1f10416247a019c3150066043c08988cf1196164c3da89f900160dd494787070bea00ec0c280cf065a06f40ec91750c9a18d421881f1018e2fec1c086ab0b3e00aa0ecc53f0e6e4e92067c2eb25b21cdc33993a509dd00ce2ec8409021e044c108872d0722033c483886b09de15c42c8943b006616c417882eb084a1fb46ae83b103da22043b48d551ebe38e47a08f5b0c8a0a3404183c30712298c05c87cb0c2231fc8a1876d103630440908f6503b21cdc2a787170b860c9c0c2829d06d91da614a886e83db043c3b4820303da0a546904769821e00cc3d680bb1a3a357c6b1849f07860e24337861115b2206c12585c48b63033c0fa925d04fe0a042d843918226084408782ef03ea0e4493182030c990e460878113042224441778c7d0dca0bb43c392d9046e17dc12681f505e61cb42ec84250fda060409f813b110e13941c8824f0ed1244617782968f0f1cdc14b472d8a7e07dc39b82ef173508462ec89110b1e158427785f703ed07f66f38e1d0156340a0fcc72d03f208443c340359ff23d3401a8e55123e1fc47f6891b050e07f248fcff9006a39540878eb692374a3c7f988531236328201ad28f1fe60a341408fe31fb6214c650891b0fb215347fb829d056200d47d087cb0b42065c0b39390923706140de81af1fee22f47d043938036029c09a8133091a0e4c24541f99ac237640fc8d88922b002c107402b878e15dcad1802a8d8b163c40e865306821b12189c0f50625244e36d8f8d046a4572488c51929be3614a9b490f85e608dc212868e897308bc53441939dce3ccc7968ec7032631ea10ec021021e045436e86db0dbe0d74871912d0d4e0bcc10e8d850972109434782371bf112e62c7889f09721aca485c0f50591241e218925b03da07c45b349058bee008416b821d05de164c089811508ed240e2c9844e84ef09dc7c5827b1ed509de148827720cd24064808c83191209ec6404901920233141488cb8920309dc13f8ce691fb23f41438275200123f67ff827b201d236646c8d9c8e53439439485f1103923e617291f880af1c0c1a1876f00ae04da47bc30715564fa454f47b98036026c05083150042093c3dc8ad691074bd404c8883059123d61a0945091e7134c268922a91df520c17f48eba3b22ba2473cf970522437a469d0b5215e428c7de937d19d107f646981fd1fc6084c6c041fd83f607f2469c8d31fc10b3e184830f059e1e12472c31f063a25d2471c33f2631235e89d82e88347148c0d148b995ae4fa4570457f8dd215fc3754891a69e3dc23c0c78113d921f67ef8e5905023ff243dc2c9027e4bd44f28c7918ce0a0462b47cd81ba2c323c3cf4b03fe3582305c78b0fee1e1c3e683c72ade182c46b410d821a51da43ac87510f62e3c1478bb890f709e413b8b88841b4084654902512c63e9a0a3c147189e081c1068bb490eb301c5df827d172120fe8ee82568f732104aee46978bfa1a2a31cc495086e18e40488b7c8327012c0c942e785ce1a5c94780208d2f0b9c02184951466126c07192aa834f069c87342e783ba20fc01d82e70d7227e442986558d2e1ee432a8b61051a2dfa41fc4cd09ae0fc417385e50fb11ee634b8b99051a308a32ac60304161a5c5c6828d17fd19365b08b7f05022dca31acc1b17260a0460442e78a1e18b40eec49b092a5122036c31500d9051e4718c4e80db051c03685f700ce19c42ec82d70b26163c9e3883f0925051e0a3806726a2019c0a38371010d051e03685f71172019a036c315044201b4033835d290607741738875028e21ec03382e700da0c54110835d29060774103887c85cf051c18a822100da019c1ae948303ba045c6c18ff11fb223ac1b882731fc1051e18a822100da019c1ae948303ba045c0a382e711ce07bc694827315d50b9e0a38315044201b4033835d2906077443e8d9683bb019c0ee832e828f0c54033822100da0d7408b948303f607c481683690601050e0a18145028e3e7a036c067062a0c1418a8067188208843dc8a330caa10dc048806700da0b9c44882870bf30a34694432d865a393c31a85f903e2402c139901c8bf30cb44728dbe83ef17e432681f703da2dc2205c031081523ae72981f11cbd239e43a8da891cb0cb439382731b61238e5b7820116cd237646e93b7041a081c7aa48dd9b2a36d41008d5891b3408c1068f5c88c3353c69a827f1a790a2e145846091ab3fac7b4902290c30c54110483fab4e28ea04ec86101390ff609a84e50a66)))) (q (q (ReplayFast.packedGroup 6 0x4c40a8809f042a1e6c3cc90f70f7e0d8434a926d269e152a04fc30702661ee41278a7915ba027c56d4133849e0ddc34a413183ea106c0c0400d8d1a0bbc513800d104e18e432686ab0406498a064c0450db61b5401a8021067e150400d8049239657649e688310266136c2728131019219e409c82f305de08bc92185b710be24145134139867e090c0d78a5081931a340648237005904c627286db0daa012434386810202090c0d782248203006c17982ef03ce08bc92185b70ade05742cd839d0742071a044c0df2bb901ee26b84991181015e84f8ac4808b011402b808902022ba4540807b25622b7203dc07b0261040601a807b01120404098c53109f600840f184950a82006c19f8831021e4f0c53182f305de03b40c74101860e22e40808a7f28462b6a080c30727d229e4010809f8d7603a429384f525ba52fc55b87fd0ffe20048c5915f23ba075c8eb95590c66180c30789eb123a10da044c07b00ae0124044809f168a2ac40809423167d04065a2802101d213d418393fd049e24c43e2919f161643dc06990e92681027e0808aab01d2008404f952f049e1efc3e0915f23ba22145828131021e3b52098d5dd23e61a94a188b1e813f2aac9588b388113022404f8101aaaa20243e3817a813f285c47b853109f61bdc00d8307004254bc89781e3049e1efc548915f117e137c37786a5080a1c3a044c0891552008418f824f067e4042044c3070af602245518c15049e0082044c3070af6006c27d853101120c6c010883103c6093c087915505de298a044c5d52332119c23c8a95153a20e4545407b80ae012402282db252e481c37b830706d60b4427d8a7b09ea3c2435286ef2bba139c35a8c1d1e8901161a286c301e600d42a0801b00920b0c16381351e8a04ec02c811300424b5c13282f1013e0894483851f0112008c48b80ed2786011438e84b300f503b62138356813f577c36192d7094e47e42668381003645d41ba85930201015e3988035806a1cdc0108343006604da01ac7370e06015c0e4813101da03cc09584d50e6e012401086bf0e5e150400d823710661b9c37782e9013e21b422484451a4e00d204fc01b027220c401a839300e2123201ac567113e03242508115006a07e202bc1c9026203b409584e509aa1cdc35f801b08aa0c9c397809f058a0084299823700ae159c44f80c8813f115400d804907fa21b404f81ff26290c9e381873683ff01c478941d9886e055c56441c98e6e0084019876e82f754bc010410182f615ba063c29d251e214c0ec80c702020e240ff93e703923f3c64b8197064d0e266b6915b1b3e366c61a83278096182c880410184160402063d28f064e031c6188ddd1ba2310c45e8d76864f1f846d041eb9afa07ac177820b03e9033e06787790ab20a0419343499e560a04778432d9dd215ac7144211a6fa3c620f6c2111b5907ae6b38d7d1a3a0a041778d56820f041c0f5907704fa3a7a0f5c29504fe39e2083cf951c8a0a047b74093a84a140c08340498042024c02481ed001622540f5832d0712082c2658683119d012618a809300360d2402485870d06227c451853f0dc6176436b87130a66219a1a4c6e301261b5c1a44093862a024a203c58b224d024e049802087af016c1eb8443077d058620385e88127058437182ef05d64b6404984310449058602482ef00421cdc2e985e102c20892218c8950701106e1278890880f17948a44031806215f420786148737132c0f5820b07130e2472e4381801638040678380831f063c8aa41eb83d61c9a1b7c03f02ca47d40714329a062106c1b78de704123734005928f1bd6101c1cd8dd7065216341778de31b6609d46e08853035e1814623441b8416081c85a800b21be07c47fd82ef20f209d484b8853016e340a1cdc03f0735101e3f8839b85de22da1b9c52309da0e6a102c309061e2b92019c03302e20e4420d8373021e101c0c7c20526d6063c92f820b04e64f8a102c203040a36f4138848086e705c40198372883700cc0b88373072205c4019810f22aa101e36d912c872305c401983911bee043c17781f48723043c0b8803306c60dce1778df686c70d8c1b2925f05020dca1c4c389051a09cc80543899cd609d472d43818ef20a34193ce131c9905c618a817083d707ac6d882731b7d07ae14682811b4d05c6947800b0066043c08984b7006a0bb417782f302e219340f5853f25b2147c17982ef0016006c0f280b10fae08c432b84070812163494783270e320e041408dac864f006c19343818e32482414082119b5635bc9be8c3683d71cdc45b40b1a51e368c6f28db11a6237541398dbf10a631140f68de126fa35e411780b11a2d05c6019810f0016044c94784b7006a0bbc0b8820b03d640e48058e6b081e09cc80e8853196a08447d7896303da412a108c20b045e02ac70141eb821e044c019800b251e12dc01a817104160bbc17681eb112608c410892d9035e1cdc20d41eb821e044c019800b251e12dc01a817104160bbc176830707021f640de924b071222840f58cf908a60b3460a43898066043c0058113251e12dc01a87d9037a1954179842d0fda1d521c0c033021e002c089928f096e00d4179817104160794177801b03e60c9e01d813f056349a4438421185de0bb4947800b0fb207cc11892d90e6e22d20f9c1f305021dcc62c41f3a006) (ReplayFast.packedGroup 6 0x22541cd4099801a026417782f3248600840a8926700420bb40068135027651940b841e78132008400687d90dd607ac17484d30161026617782f3248600840a8813f0131054600d800d0bee164c1ba88cb1c16138c0f9409985da0084006856505de0bcc92181e702a21f6437581eb05d212e404c4151801a159400d88370dd606bc0a841f39b1e216498b856e83db00346d98d6904fa34ca0f5c00d0afd073e86e90530cba19ac82a41c9807e05920cdcae9157a2b4c56d8a7f0a7201ac27b83ab092221520c9c697041d063e2f08a8f0b2e4a220c0d35b138505ee19485ce82bb42641498e8482a7124c0068f7e8053003475e815300510556006912c82a300340c9413d87ae13a209cc99914fe2b8487a8ae8826740ac1058dca8263081c621410b8412084c61a4107a04e42ac33290b082033f340fd8d9c81f3003403380f719da01b207bc0f71e223b841038d4a81ef03dc109887681ef3b5c1058d4080bf1a0c33c947d10bd0126033803700da0034022c623255500de033800d006e088411385f70e6a194a01bc86105f6011401b806d0a660034066811b06e2124a022c067006e01140368533001a047409e814716f6047c3f6842525c648e407180a900720862022c03700da2184407806700da14bc24a800d08422dec17d851e806f089c006c315001900b635795dc801b003409f805f008a00dc010800b00920bbc01640cf807627e2024c32d009238cc1398ef4809309d41468e26806f008402f8037037606bc0228049251e002c01682ef03ce03dc06785930b6a0b5a07bc0f71c5e388c62b937d1c5903de1a480f705023b141088c7881ef319c760937d1dd9033e7798e3105023cc2016c1190a6600b2022c05f043e011417780ce808b011402f835d0041011602f8037008a06c425c805f043e033e54d8020808b017c10f8037001a008494781010e6e25749ea923901ee033c02280f9041615b469e82751a9d033e91c873700be087c54d81e505da077401b800d0daa1b940dd81070492231406780a8820f08dc534410180be087c0108a9b03ca0bb401f803700360c4c39892d9046e04040dd8a68820303e42b681b90c124a5a07ccef31e6209d478140eb85ca10ca067c53d26ed03260f0884080bf008402f810101f21b6c23b40c78db63b9202fca5105de017cadb8ea71da61b6c1388ed480bf141c063885d0e6e19e43438a5105e60454024805f04063ad45ce80cf1d65017e28380c714a20bcc177811510ba2d8c23080ed0db6017a063ca5110ba17dc177801b018e1b1414540c78a7e294417982ef10ba087423095b704062e7435f87312516176411b84251bde02bc7594037803600dc29f80c7021e1c0c07584950192041c010811522ea03b436293d4820f217401040eb801a031c0878037009200843f8885d0c0600a40cd8f0106da22ecae64029860e03ac085878312da00a44f540c98bd253ac9ea40c7806e1cc401b834125b2195c06485e9001a012408380c701b20fbc8948020820f008401b834125b2195c01985b50915031e0648021001600dc1a092d9020e032402480c7006608c49de4107819200dc006810b00421c0c0058375018e0bbc1cd836d234652ec01981070b6a182424582c51e3d042e4b9802913e1041e4b8802913dd03260108037234600cc08c885d0a66176201bc00d0042032401b8107027e0402083c037004203240058375018e0bbc1cd41018d5203e61778a50806f008406487370092045408787f110ba2944343867905e60bbc14587a71f4a361414d80ed0812017c76f8ed51d4e3b6c01b8ee280bf217452882ef0f4e0a2c14d84090e6e1a1c7d28679009203e40aa82030d6e352402f8d4c81f31cdc42e868714a20bbc7d280bb1a690326010873700921b6c0648115021e1fc442e8a510d0e19e417982ef06b656dc23082031d6a2e7c5ce80cf9d7203b42058eb081930db436d80210e6e03240638df70cf203e2064c0210db61b944e4800d019203ac1b683390daa0b2c02482ef019e11dc2f4912909720b2444180e512621c7a067c00d027d0326006813f00421b541b686db001a012419c88890bd20dd489487f1019212e47ac82ef049621ea063c37500920e0406780c706d90116adc8ee4806b4a3c066835d007e14ea006c045006a0124010800d06da235c36d86d5021e02c4064867906ea03e621e85b0819337dc06380ce81631d7c177822f0e21003602282e500420cfc01a804500921b6c0648113021e003409d87c909b602c408082ef01f21a0412481af020e0d940f540f9a1161a3432480f8820309040d78df681f30cfc2a0801b05e60bbc513839924863cfc43240b1867e04ec26d854100361a1c33c908b048e092417982ef144e05dc921861f10c90036064810f0226011436d86e50daa008419f80350a82012405380a102560034225810b09d20efc05882250b621a1c33c82f1048603b432840b18092214c94781af07de1a04121400d819204ac04d80a7008a1b9436d810f022646ec36a80350e62061401082cb0a82006c02482f305de08bc11b82b1001a1a1c08084d7144e147c204841d01f202c40fa885303e63ebc65a904b117a40e2058c20b06c602c442981ed05021c6207cc09f01f1003617982ef248608dc11781e7039e029c165854100360c1c3468603001a187c42f807b1432)) (q (ReplayFast.packedGroup 6 0x2c39d4381801643ea1bbc00b0efd0dc600587e886db002c6b8436b80162de21b4c00b1b8d0d960058dca86c7002c84e435b8016370a1a9c00b21450d360058cdc8693002c810434180163c2a19ac00b20510cce0058ce4865f002c856432d801642da193c00b1f110c560058d5a8627002c7c043078016320a181c00b1b510c060058bec85ff002c74542fd80164182179c00b17510bc60058b5a823b002c08e411f8016047a08bc00b022d0bbe00582fe85db002c80042eb8016336a167c00b19c10b260059024858f002c81542c580163e9a161c00b1ead0ae600590228563002c6e2429b801630ea14bc00b1a810a2e0058c8e8503002c76b427d801631aa139c00b1df109c60058d9684cf002c654426580160c0a125c00b05f9091e0058c9c8483002c807422780163322110c00b1bfd087e0058dcc843b002c8544213801642ba0fdc00b210d05ee00590b88267002c78a40f98016383a036c00b2059019e109820900ce364c13c827b1a460d746d140678412084c19788291b460a4c691404580160a141379135040e3492019c00b00ce01140bd803301f207ec5b5806d022208741ae821f0266081c10581068267002c5b588fd2b6204ca10fc00b00ce01140bd803301f207ec5b5806d022208743f8924b06ba3cf4005806700662dac39a82530371087619a85570fe200fc42280cd01c650140f1406d80164a3c08f88ef0a6614c45c382b9086e02440368285050e34c2036c00b0bf204ca022c00b00ce011403640378016019c01b9350842f002c71e40378066019c01b804900510856874809123fd08460858cb0804b0844005802527363712012c21300490846083903f040e3762107c00b1b8e082c3c741ff801636a410590008093002c0868049147507ee1b480f883f3100428f41f580160c020f6c00b1e1907ae005822083cf0ee4920409d8016027203bc00b00ed01761de84e900ba16da0e7c00b039e3ddc1428f82839f002c147907e8353002c676419180164aaa0bfc17f001606440d483ac8323002c0e781911f7a19f47dc41cf801633a433e8ce082ff002c8168fa7195219f45e5411b8016046a0b8c6f72a69041e005810721620ccc005817082ab002c10741078016409c08390a501763722083c00b204e041c67180b71b91041e005820f0016409c0148dc902fe3eec08390bb02a905fe0058dc9204e02b41178e0c820f002c6e49027020e05560568e0c820f002c014817f039e059c3ce9027210600ec0aa8633009e08cc84d835304ba041c0df8bce839f002c81385a3210605549c9938b213608cc706417f801600a401d90270c3a42ac2cf817f037606c48418fbb039e38340f390b30aea20540b3939325d1079e014803b0d71073e005802917161e2c3fb85750d7242ca0bfd12900510556005815502e3383481380ad1b910556005817119c6409c0aa820e82e300a40c28f2682ab002c0c8822f1f7504ce0058133216504660058746822b002c08a934a8093002c1ae822116f6051c02f81190e3a502402482f900161c742ed869905fd0126005835d00be4d44005804901f20da489e415180164d4208cc00b06ba08842fb86530b1e0b5c02f84ad09564d44005868700925024215405f80160d7411085f70b1e0b5c32993510d0e085c36781e50232017c42f411980161b6c46e82210abe1a6434d826705fe2f041169335059e343a08ac00b11b208041038d608227006c2b7405f80be21042ed405f82fe017a03dc4d900f503660058f0e8163002c8f1409f801628ea019c37101f100a600582268043002c0bd400d99a633342078c38801700840aa800b043e0362005c00b004200a40068e5920ba39b2005c0210066002c0aa403383ce073c06980210052003487180b1022a0dd40078119006648b40e7802101a602c4178800d005219cc0f3854121c6164c08a800f0232044c8ba82d7084a1024019801b05d61ca41ba928f0c0605c418a81510bc21bac93382cb035e04ec04f8873196e02e48224119823244ec299887e83cf0084014800d0c8e0c5409f41cf81b200820b8c0d3004200a400684950a6205c48dd84b7099e4a3c14b82f101da1f520b8c53101a6008401684a702a902c6014800d016105460a8815580520034871802082a300ec010811593f20362087c1bb21010366014800d0652414c2798da4816321f445b81f1116900a601481da8133073c86c90d70cc24132014c0290132043c177800b001a08743bb40998052002c006809905de02c406c85f70a563614179842508262f741a682030dba00a40058d850bee14ac0068561121e02bc6fe40d98052002c0aa40b185de00a400581ec81330034014800b0d4d00a618a81510c0600340b886eb01320bb401082f305de006c0f389110722231c2ec844f022a22fc014846505d21fb4212911525e20364831931b0fbd00a600681710dd6026401086c305ca02c401441e783ce16449ea861f02e2026400682f305de24140f586e91206136428f8a2724ae193c14b868f021e532c21f8a6883d705c404c82ed001a0bcc17784cd099e13547238a270c9e1a3c21f813b0705079e2fb817100420bbc17992430036003416b88590dd211a42678425149505c601082ef05e6490c00d81510bee161c410888c82a302640aa80208133008417782f3248605440f38099037a) (q (ReplayFast.packedGroup 6 0x17e02f82fe833709840fb405f852a05ea015c02b00be066c1ba80208337054402f418fa0e609e474d416380da02dc10f405f83aa00ac0b1805f031e1a6c9a994eb03cd063e0b182ad00be00ac35981438a621202093c1e103d5017e0938163055a006c01581431b1e017c3dd4143806600ac09388790e89049e0b182ad05c2006c2ef85c90f76049c27d86af1392494499141278066058c00d85c90f7600ac09386dd10f20ba2093c02b02c61724156814323ce049a0aec15d050e48c2093c03300360c8c0ed83710aea138421e81eb03d21cf40938e848287058c015871d028612020c3c5e90051049e13782850526061a086c0330afd017e01991e511e61d12015c18f0bc2006c01586492346017c172819b0f7639c408681bb03a90436093810d038d049e0cd82e10cf6193c3198a3307de049c0f1856b061610320f1c033214e13d490987fd0ffe1f8c8c585c702ae10dc134809526062ca454b931d1599049e2b88127191613d490987fd10021f8c8ee8257162610da0cdc64302a2164c31181e2831f00a42f08691003600ac321864f031e066c0ad88590dd213f43178488833700cc2f0818f09c6017c0d781bb00560b9432791a3251e4f5429d8b4b061e0c240cd418f8056192432185970b0a13fc34c8163122a08d4177416383b6055202fc02b0bc2017c0b181c5046208920b1c02b0c92006c94485e100be058c2d2818f09fa0554348864f0462072c24494cb0321058e94485e102c624542b282310395058e51f822480bf00cc00d802b0c92190c94485e10cf62e841c5885109fe1a64357816300be078e0c882d682c7058c10d81e30396532c0f3c4c1023d078e11d80be82c70714086c23103d500ae015801b0bc21a2c8d4928917421d4c086853109f639c42d281e303e617dc0f5410d8bc21a2c347802b25122e843a98be3151e1fd426781630219050e0ed84c0821b1784944868b0bb61a6438e8143021a086c132416382c60b5a086c1cd0c1a04320a1cba109fa2a3a03ac033027d00ae01985e10d161a3c0f3802b0dbe006c2689317099a133c03a87bb0286144c92182ad03b603b413581eb06de04fc08b41438066006c2f0868b0d1e079c01584d1262e13342678075055a03b40a1426185220a3c75141f79f360c9c1498e4880eb01d40b1c533083e187c0c8830502c6147a0f3c01b0d7a1b04431885f00eb085c461815080571784345801b0dd24d84015807501d903ee04d88b281db0cfc0ed8813096501d601985e10d16017c0c885e10d160b5c2fb8216805700ac03a80330bc21a2c374805f26c22f8c07d867105ae176c2ad85f70a62078c0fb80ec81f700cc2b6407580ea05640ea40758bc21a2c374802b01f6176c2af93612a3e2f8c3478075035e07560ed81ea80eb006c03a956306e101d601982e50bc2071c0e8850d155e04fc1c4927f09d20f6403a41d18066050e09f811c81f7178434582e30f9e4d8400d85311ce215bc0f981e7077a05dc27284dd076a4be403f81c70fca45cc226407f8a62006c99295630046504c122402b8bc21a2c9b086e9030a006c32d85130a36145c34c85f30bb615bc0f9849d0b3a01740f38177076a03ec0e3932503c6558c3e786c9048a0e7417b83a300fe050c0e880b704c200ac6b98d8703aa374a130cd8b1bbe07546ba41d199fe09840e88ca284c31e4c40c85bf0aee33c20a1c1430b1a32cc64b8caf191a329465585ef2b060df42bb82610e9516362c681d10f261e242cd8fab03aa41222cdc02b101a3ea22c6cfcf00563f2a2bec67b02a9015e019805708e6454a2bac03309c20ba40fd4571963a2c0c59b88db165915b609f81a8824f2a7454a8127151515ae01986948327218c0c988588ad314c408f448183b612022b3c03309c1158e4f089dd00662764aaa88090f8e1ffc8af85c70a4e0b6c1858157092e276c18d93fd0066149c4ec822903b6278c21f91930d4a02222b0c03305d109d6185807684df00cc069878504de0c2c31680dd0a622832137c0330f0a034c06e86cd13d507fe971811e806f144c08e4033806600da07bc209041607fc13a8364808b112c022828704de0d7483b400b801603da0c9c00b0325156600594068a77002c4694539801623f229ac00b10e914ae0058900828f002c0a3450780162362282c00b11a9140e00588e2841b002c10644f7801623d2279c00b1a7113be00587e6810f002c04344df80161ef2115c00b04550a7e005829e81f7002c07d430580160c120d0c00b034101f6005807c8983002c26044d9801630fa269c00b0ed5132e00592ec896f002ca2a44b380162272255c00b28a10bd600582f4856b002c15a432380160c8a253c00b0f5d128600586768663002c198400980160022249c00b115d1206005884688ef002c456446980164f2a233c00b1155119600588a488c3002c950440d801610320d2c00b03490f3600583cc88a7002ca2c444f80162b0a225c00b16d5112600588968247002c09144438016246221fc00b0c6110f600585628867002c794443180163a0a20dc00b2b89104e00595c88817002c7154405801639ea1fec00b21090f5e00589ca877f002ca4143b98016549a1d6c00b1df50eae00594ec8743002c8ce410d801604321cec00b0c510e6e0058b7a8733002c30d4393801614d21c8c00b26310e260058eea8707) (ReplayFast.packedGroup 6 0xd3414d8bb106650a2e14582c5016e0db20dbc1b705620ae405c8270856302f405b82b0836f099c0db80bb0535134e24783190a1a49aa0d0c1a109a6076a2cec68705e5160e11981ea887b055c18c41a1887a06840f5418d8b4206342c1459b8dae054a2c6c70305e5161634185870c55153e26a80f50b550d060f6834107860362192c6610cba0b220b5c3250f6e1e248a3816b0a9e000c3ca457f805251340f5406f80de016a2b8c30b0adb0bcc03b432381e60c8a2b2c9cf24ed0ece1d9805a8a8b012417041198c120462155c30922d909e607487fd10021eac8ee82ab04f229b229dc23703d50de658c8379015e02ec702437986f2386a28dc68d0a2f08dc0aa4033806623aa0ecc03303b108160198204827300cc09c4513806625aa286c0330f01142601995688a0f00cc90a44f78066481a270c033252d1376019941a89a300cc5eb44bf806612fa188c0330621133e0198cf8899b00cc8fb44a780664e62252c03311fd125e01988fa891f00cc4f6448980662a02235c03314fd11a60198aca88a700cc4f3444d80662b0220bc033132110360198a7487f700cc56343bd80662b121dcc03311d90eb60198acc874700cc568439d80662b521cdc03313d10e5e0198a76871700cc567438980662b721bec03314f10dd60198ad686df00cc569435f80662b921acc03315c10cf60198ada866f00cc5644327806627ba18cc03313d50c1601989f085ef00cc4f942f380661cda174c03315d10b9e019899485c700cc4cb42b58066264a156c03313310a3e019899a84df00cc56c426180662b9a0a3c03315c502260198a7a80bb0ee48684049a51e09bc13585910c32006c13084cb05f6012415a80410dca1b6c42c8683028e0e6c33c83f500ba022413082fb056a010400d831884df4a3c0a8426ba51e00a2130c39b0052051c213425189fa511a044c0cb143202241d241f3892a0b9c8a4417180161364043413f88d21a1c638412583c2055208cc30d020d03561f7805a812f08bc0f54093a49a016a047c5930c4d016e02d8093027e023c08c824f0189016e049808f0232035409289a302e2025c02d82f3061a2c1a0b8c11901aa2bbc0498b070bb2464202dc0d5024a268c02d8b090d7e024c381808f02322c1c881852715de510c130412581aa024c02d8b09011e04641c0824f160e021418692be8233016c08c812502e2468c4d34171811e024c092813f2aaa20048ee805b072e08a40ea914b26e20a2406993c315fd04fe02d91a31615049606a805b04522c2208cc08f0966016c38180931616555440091dd01aa2c2428983bf01a61f44546875f161a046449689fe81ab05c4114809301aa0b34049808f0612049404940d581aa04fc54540d581aa05c602d8b0b027f023c235809281ab0354365808f295218cc0498229293615140f940d587022694049808f0d960cf41448afd092a14c4135405b811e13d4049813f01aa1bdc50b85270616233478484970d4a0c6c0b8805b150a57741c9824f03b505c638b813f0126035450b826f0dee2334047808502e22bea06ac09301aa0942137c25b012508ee16f80690a1104fe049813f018a023a09fc093027e196c128413f8126023c06280d5160d0316062955481ab024c047805b0475024e0198abd0066023c0498531237a2ada049c033011e13d4a5f880123ba024c539823514d9024e08f8033011e024c27a94bf0ffe171c0ab8ab711d2037c07083ca8183189406a4093812603043258033011e024c55e826f238e557c3ff87db156607cc37e8228818300cc049898f011e2aecaa08abd2abe200c41a80c1072e1c5431994dc8183024c1148033011e2acc87487ff0fb614942478abb0126263c0608091082e07cc1fd83f70e71024e019898f011e024caa08737094e123c09f8f248127024c137c033131e129c047409380662afc55e86f7131e023c8e3809314e600cc047898f066e018c49689e484d7129ca4d845284a3023c583826b151609444d2875f012a4c9c48b89fc84a30484128426b859a13d4a46835e84772a2c87a89a50af60c2429086f50965016e8d1808f00b608ec0b88251847614c416d89a506420e3444c830901a618b211dc2db047626941448afc84771bdc185883d071a267a02dc2db011e03cc02d823b0dee5554185883d10121f1c1b08255276a27da11dc2db15fa068c8a780690d4a25744fe405b8ebe03cc2a086c30036209402d8569013621020b8c03309ea1bdc1858f0902e21a9430193d523ee061a110c3390759023e58180331572088404789a1067e2c1437b823b150e32f4128824f04be124a11dc03304422c1437b8ab9011e26843af80a10136233411d8af884a34c7416a80e906b108860198ab90a7e1c0c35f822909ee129494582371606004c18682510c120c0411081070bb2233c2128507015e09c2130c5330fda07ca12bc2911eb9023e5818b050c822be4298811f01a6023a11dc90d0a62210408f41f383e62bc211ac0d3023d089641f880083e700cc0f9899d156a2bd418584f52aaa0b6c40484290f8e2bccacb88f104aa2bdc4fa857b122e2a0a0f9caf500662ad40f9959915ed07ce01991a315e61c0c55a81f3063a2a0c57a83472aaa0c3c128916483e700cc07384f523462bcc55a883b05b6524c114403b807600a20f3c02b0d0e00a20f1c2e10051))))) (q (q (q (ReplayFast.packedGroup 6 0x164406c834107860cca1a5cc2f18ca02ec6384343955e01e219dc4b902a90c9e0c281a0863b197c189c68d00250b8e42d87c724050b7e1f7801281cb13d412a82df24ee15944008809063647748fe93550aa2039451842d3847613a2166ccad196e042e009868702150b16288811e858324b400942bd8bd24f04a75932285572abc274807907a9075e00983ef03ad09e632d856c84eb0ecc228826f8c9e004a11dc50f023d08ae8d18012840b09cc48b807483af11941d983ea81b7095411d40619096008c1db806081431254107408586420ecc02d401381b60814009808504ea026e3af833b0036028404d834703b6124c1df884103d207aa06dc1d70ad9004e0eb80db002608ac5a38261863e1aec16684f50af6148413c92da8457075c2b880da844b0b8c031830c83af09d41a581d6843b0b54074806904aa142a0ebc01304ea13d406d84330836076c0f292d9049e0e0411b8085058a03a416a893103ae0aac18487630ac215341fe41d780e208140b141b9857a346a0cac2db049e0c240b180630cfd041620080fa81b706540828275002613d407984970a821b0c1af94bf0ffe20042e3815704de125427d8531104a16240dc83f5076a1fec03584790596036a0dcc2750a82041407986c306be004c27a94bf0ffe171c0ab826f104a0ea429887fd0fc61d7c04a8d27088e0fdca9c83a2832b0bcc082838104e90416082819505e504160ca8261010a004c082853306be075c25f80e909ea06e4a5f893110020e3c8ee8a710961075e35d827509aa13ac27d8321297e0b0413787fd06361244074813b13a6029c1d1410580260fec08281d709f60c84137806b15da237c1c38cfb043a42f41af8e890e161d820ebc3fb04ea065400990e9100247743fe918b010a098435d84970a82089413784950a624bdc1af836724f6075c07484f5125606e4536831b0c660c9c49880d30456118424984670d924f0c8dd884b0b660e5427f4225802608948744195810a1c0c13a841b0686125c91484b303ca0d7c1d186bf07ae004c09d85cb0a4e13d426a92130ffe1f6c37e83fb032a12fa13ac2750d7e004c189835f0a4e09d416987032936510c1d1431384ea1c0c189801305a60c7404294a90c664cbca5d8b30863b09d435f831300260b4c18e955b29362cc2189c0132aaa09d403a88090f8e08a4a9783a129a90b160a685ca81b30c4c06c418183020ba210fcf39058906760ce821e83f314cc0fc43f38a4a11621e0c3c109190e7e1e0839e874b0f041d2405b87e6016a1f5c3eb00b51196241805a87b70f6c02d43dd87ba016a1c7c38f00b50f661ec805a87ab0f5402d43d387a6016a1e8c3d100b50fc62f1805a87df177c02d407180e2016a1f4c5d100b50e561ca805a87cf173402d43e587ca016a1f1c3e300b50f861f4805a879b0f9c02d43c987c2016a1e2c4f900b50ede1db805a876b0ed402d432189fa016a013c6c7004d0a6e0a5829a861b555427a80e905aa1d42169c9c1002601d4aaa87ff0b8e0e0c16942e3861a058a13ac2e304ea2d1c1af832100260b6c144950f111e0e3459d80d306121b3213ac2f30026149c13a91b90ffe171c03b8157040a09bc03a836d8a621882171c2f305c609d44e0436b830a04cc13981bb035e06f4025436983b6099217ec2fd19f503be28e808b03e9034607780d086c7135ca3a40b98bca016a059c603005102be0598c3d015e3142059c0b3017234421adce111b9e02ac675434d9dc631dc05b8d4c85eb027c17a869e8193032408f41018a0a040410381ef1b110cd66328be5017234ea123c3ef00b60cd41a6824719590d361e183c919550cd61f7805b207a32bc1e290348217042c0b1433384023ac2189ceb504023b7a17ed0c9078e42f2108d0d70263340c1e390c282170844085813084ef09dc1b1831304fe0bf20efc1df03d50cbe2be824481b7477406b80db01f907de0a888c3004105962ac81650d15017e0fb819b00bd0ca69aa875b0aa10c461ac923508d50c1e67e83c5217d0c0608b803906ed0ac65a5805a84d709ac083429b845a21a20cbc53f032d0a2e08f81251081091e81983c72079083e27d87b11081080e090807483e30fc402d41978e0610920b1c1f102c6080c0cb81b705620f3414d81eb0b26027400d87b505e6228c40283110e81065e1e681550516065c1798233079a055411b92d884070f341018155041e091c14dc23705e61c0c1198740832f05540cb83cc8517058c0f84247865201b2107c3cd040605540cbc1f102c608bc145810703e206dc344804b032e083a101c2030bb1082e18080b706d5080e0f881b70d0e058a0f8c1b704ce0a6c105820303e2041c18382471186233c158c4230d0a1a1c1584325a5b20bca175c48500b50ac624284b700b509ae19283350cd60cba025c1b70d0e041c340865b02aa00a4135828b0562012c55082c88097012c05b8e2506d10ac61e6865b04ce0b3c19985730b4217ac1588043069a11941e0938d046620543fb82eb02ce1ecc3d191470c760c7c12e434d8bd615cc32d8409069a184a158c3330ae6099c158834d90460d2640c88a884d706dc34381070d020d3402d826b0417099c105829a84d71a1c083820f078e0d2405b826b06b50d261358348869b041c10785730cb60f04135828b0b42170440a881702ce1fe440682b184ce) (ReplayFast.packedGroup 6 0xe4027943f008a06ec0f5802900ce020434380cd014e025c2a2844f0855025e0188039027650fc48b813b0062013c0228039287e06ec0f58081019a05bc36d806704ee196c0da8097030a2a9c07b8057034a087c04e85a10b8a20540b39147054a0bb41848046834b02ec1a88365062a09fc18140f7806204ec0228067026a00e4a1f81bb02de00a43438115035d019e09d8031007250fc02281bb009e05bc0f58081019a0692022c09700ce011204bc13b0062013c01c8aa7017250fa033c13b006200e4a1f81b1012d011609d80a703da05ac0db81e9006204ec01c943f02de081c34381dd02ca165c0338045020d019e22582bf01ee019c29c82c683bb04d4018813b007206dc0b781ed040e1a1c0aa804f154e0bac04581110a82077428f85ff079a082c274814910b1081e018813b0072081c0b7420b83da00c409d8039036e013c553816f07b2081e28d86792ac6090a0f6c16b036e07a40d2816e836f04ec0188039038a50fa0afc6cf02bd00c6018816f027606dc29d8324836f05ac0f4816f006206920d9c37308d506962c682ee806300c409a81a5061206ba0d2c0d3026a05ac01881a5061e06be00d8111017e076c240870500fa0e4a0d3c3ef08ca02120d2c359067a43bc2768523244220bc400920b0d4a4774035806914da0fbc190830511f211aa060c0b903e1012e17983210e4100c60d282f102c605bc0b5813b0a8206dc13380a7027a030416786d50dca00c4274801309160f04025866b08920ed432c81070e4610920d2c16b02de04ec10581b70a82029c09e80c10daa1b94274803107820f440d24031a5c6006c343803102aa00a40c2822f007e07a44858560834b06dc245804b081208f427980b7041904f637086d30b4e04f2060c1b7034a00c4245804b0ada1c8c11b842502a9012e0db8013018209ac35f859c80631a1c018804a8183058c00d848b07820c842b687411f921bfc1e883b50181061e01f81ea82df05bc01f81eb02a2076a0b7c13b0756061c0b7824a830f076c010862302a105be066921682db0b6490b416b81be038400d885682cb056c014415f8daa027a0acc06b02bd031e55782188143028410c40af8abe154c05786b30a5e10b4256811e815f10b4063855f015e006c2ae8836818f00a494780af02b215742a982510bba06ec05ec155063a08dc13440af830e10b204ec2c9209609ec8024099876a0fa40f840598d020262023c33f0925002e24d85191166008a004c0af06b5000e00981f108f62bb417e4001813a02f419380010006002402c834d008e002c7708ebf0cb64cc43448aa11dbd002e19381a10016056432d80b71a9634dc11181650d1205b204ec04702d602f2023c059069a0024001800100264cc406388cf013a02dc0238296818f068402c80130df602f405c81a915d9011e02c834d0012000c0d08001013a02dc02381bd0dae31a41438d4e813b027419380c682db2a846a4416b8d0e4cc2063cec91d7e2eac69d4059800602f453480590b2619ec458821b018e0514190823f0cf617c422284ab23f619642d781f0828b19ec7fa40c794d219ec04cc4450781016628b8a68801329a40d08003067608bc2c9809d02b229a402c801b047205dc0b98008808f02dc3328d48806308bc0aa400581321a2c009400394d207ac11781a100063a9c0e1933105020a4406340038342070c00080b7052e34d499882910db6353a000c1a10002000c0e18c5f03da4cc2001ca690342025c000cc6504fa30bc1038a6902b2000410d8c630106000c639804718c208f40d7834d18d219949c787a5034d000e6178c6504fa081c000821b18c6020c0a28159017a0c9c0de81b318d231841aa8003069a168c2f7938f0f261e240b79147000a0a74150803118de05ac349869b2242160463c416b84fa21141428c568063108c93240038d0a29a4222823f0be247ec6a18717054605aa000cc7b18ea055463280bd14d2000411b8689069a1984009400198ea0554632827d185e081c0ac815b017a11541938c730ae619ac009868109720d3463081cb0b4600c424e916704fa081c185880702da185c40f8c6f02ce06649c084090002000c46440318bd619ac009827d040e0a0c403816d074a207c6378167169e00c2141c6db027d011e6398c6504fa30bc10380bd064e086c6318c7b010616841038a6900361a1c0098665069a111411f880b2b061e4c14e878908ce4e040238023260e02a20f6c27d052246fa05ec087069602f419a41c189aa13941f5405b80b603540e383c5146503660438ee70176354205ac46f08f20ef2043cf25010e3acc0f6829105063c8c36d8efe810f3b7404381a1064e036476681c11a8e02d45f28083047e08f40df81bb1e2e3b0c78e8eff054628a20e0cf211dba021c0d080d91d9a07b46a38be5010606fc0dd938f1e3a3bfc8a183550f3a1d0a06cc1c11dba02d45f281a1010e08dc06c41c189de3acc6a381ed064e3b7405a8be50b06068429d822f1e2e07047908ec306a21dec3be85a302ce1e7c9c9825d1dfe1994a6141c183da15e478e828303823bfa06cc21b037e0c72043c087066603640d0800b013a233c1f88049019e0352199c00b0682021a06cc1a103520ccc1af8a5110ba17dc2ec82d70bae03621afc4d900150d069b2809c866707b4277820903de3c7c9b28ecc81b3)) (q (ReplayFast.packedGroup 6 0x109a033c07f002a07ac11982188013005403f8023018e0022011c03d001707ac11782188013023403f80bb0f22047c00a81eb045e00a403f80bb0f22049c0a580c902ee05d4420802300160e94a0c811d0196108400480af07aa0f2403384e8819300540f5822f00fe4ea400440c7845a07aa046c31b011a01fc00a803f032200a40f5811f045e14c47448218811b031c0be8177011a158a063c14b00fe02ec18d83f5017d02f640e86ec817716442c5831c811b08a40464033806644fc0c040858b22021200ec541003a02f406386d5017613a2063c2f502a502f624d956d01c614d205dd0ff023d00762a0850f05e61afc2f684e9003a43fc1368404816715ac0d9833c815317c4201409d8a62074204bc8590bd902364728512810b125496f823a81071f24350407f802a11dc01485910afe00540f3406f8a6218b408e8061807e01d202dc3f901661042025c3ed008719a40094031842619ac0364015808600c42f4923d0029012660f8c030cce309200ac01500624d940a480430b321e4451985e903e6012c024805b00c20e0a02dd369287209140b9826d073245da025c01500624d940a480430b321e445198049033217a41c180af0096047c011806f011a147403f937500b501fe1e28269036201fc33c837880df05b403a404b82ea012c1978061a42e01d202dc68700ea021462a404b876e01bc0ba805a8093037c08f4015809200c42cc804303321e442f481490096005400b811f000201d40428060809705540188a330b32010c3c88149019101260188a330b32010c0cc87910bd20524037828a8063064402580430062005c1bb4031809648e41c784a9006200542cc80430f2207cc0a480af00ea212c0b5812f010610741e0851f077650bc02484e88107012c91c84a9095a16642f481f30292020c1ff8859018d020e720832b04d206fc08785dc80cf3904054851e80931a7403340318096064491c838f0b32010c1d282e102aa012c00b803104c60124042807480930b840aa8263000100c617087330096005c02183770952055400a859900861e440f981490062015402880af00ea13a402482f907fe2162018c59900861e440f9814904d21074057807510960be4018404b8b32010c3c88149023e012c1d2884101060b8409240838086012c0418aa7002611ec0ac4085825602ea041c149008616643c8811f00960e9442084230249012e0d480430b321e4408f81f3071e43fc0418085083a0f441ee8075009602ec62a4085808616643c8811f071e43fc0418097065602740ff808481531a743124085808616643c8811f03520e3c87f8269017602a40b08084817704bc018409d871e17a42cc81f3029206fc1e483d5021e0272057c54100e9027642c8a8f094e13a204bc0430b321e440a4811f071e43fc2f481f31c8214541ff809707aa21641e484e8812f02e405e4083871e07a42cc80430f2217a40a482e105d60fc40aa8691063a3904041874d0bfa145442c86a304a21b6c11885950395020e057842f07fe044a040c4650025019e88385ad0add01661f3856e808b1bbc1e984e8801b329c006847f199e33645ac8b57187231a40568c4d027a04ac03a400d994e003466780bb187100366688ca7008a00340338013119e094c3328c9b19aa336461c8145015a020c6668c4d0aee111402c848b08121f4a006c04519a20204653818519a619ac0098cd90d02335404b859f19a615cc3358227041216f40068816812f334c653866b002633643408cd50bd6167c0c28573012e1b4421a863d1056334c1138209001b1fe4ac985e90019025e0098ca7044e334c104862e810333446698081194e19ac0098cd90d0233542b9866b044e082412e83490f410206653822706a2332c61c8155015a08cc626404599a200a465380450026019e3438cd8808b30e40568c4d0cca14ec66a403f808a139404080cd00ce00fc219844f28e20bca01fc067019a04dc0888097029a020402284e509b6150417d8a992226212c01f8ecf0aae15fc04e802880cf025c0a6804509ce139426d84d500ce033401c8c54819b029c040409d8cf21a1c22840978102011400d8cf5030e212a040c08103d600fc00d8049008a139c27284db09aa150404b80ef0e91025e0f5803f008a022e06583768103012402280f101e6032c045812b01020c0401f84b9005206842fb81c703861424ae1408b8092011427384e509b61354045814d18aa00e42f681f703c1022e09b8111029a0124045804501e2139c27284db09aa150404b8039154e17b40f0809d005216142ec83570d0e070204ec039008a03c403984e709aa06ec0df835d0ddd025e10c86d109161a1c344802903e200fc94780fb0bd9012602280f309ce139426d84d50a8214cc024814f035204ac04e884b008200fc01c809718a902760fc82fb2a9d012602284e709ca136c26a8049075606a4095824b18aa00e4033c1e50bd9012602284e709ca136c26a854100ce04dc16c809d008217b40fc954f0bfe041402482f30e46458c06680290fe2166414d40cd8b22093204ec533008a136c04e92830762065c2ce409d80ce04dc16c8533008a03cc27384e509b61354425803f0072025e014854104321a1c20f84250b3a0f04391809703e216ac8b1409788560f040604067808a04ac0d44045827604d4088816f0062) (q (ReplayFast.packedGroup 6 0x3b2068c2db02b24ff403187c123ba08d407e40c585b60c2c062815927fa093c03187c100da09048ee81bb01fa0b0c14a86db058d031618582db003603b40ea8075026d00ce09080750706004e022801301a213d464592130ffa08ac01980c5022a2cfc4db84c30eea036c04a863324c2283208ac0c500ea03440098115064e0a244b94115818a01d401982e50441031602280d1006613d4645921310121f1c16d93fd013500ce022822b01a213d4645921310121f1c400920d0ffa462c062801311c22a8c019819305b64ff40764033808a2a542398ab100ea00cc4c6808726fe502c54e84c5245e0202068c22b00262cdc27880c515522d140228b1d01a2284c034825501b626f49b7875f165a025422e80c3065212bc3ac40d185ca245c03a8220818b011400982d501d203144a78b1d166e14a4278822b168a0c7c10e8a1301ba0ebc2a4819501da0602062c045002613d464592131002477411592d504c21c22009c0c501a20454aaa84f5044a0c343fe806323164c74115801300360c2c958956501da26e2009c0e905aa24c4009815b06e6283a08ac22b018a0a74958818281a301a412a830d054e0344ae98b3881a3025c19385fb00e9031602290a700360b6c185819f018a08ac0d28437022a2ce44d986f701e644bc0d387bf0f82457c3c691dd232650843018917141201a412a8b0d241e034c14a831b01a206b41e581690076049c36441a7a1e24ed450441a58d860c2c16d84f12ba64fa4abc80dd0d5a01a450a80e705320b944df825f243d0316aaa87ff0b8e055c0628255049e18dc18d830b05b608ac0d2838d034e00fc1df8346834f01d44b682e504e5069650782e50409067e18581a5018a093c0cf41a5953e08ac9f48aaa833f006caaa8637018a1ffc12a85c70ac6055c11592c101da26220cbc12b18f5064e0228563152a11cc0724023808a2a9c3688023009e0d8a039cbd90642150401f803900e6445c00b805524720af441286c30372159c2b0815f20be517c2ba415b808a2802094c01b092a14c427d93d522e6008c35886cf025103b6076815b03a9064601f83be831714c401f811e83130114590418782f60bfc14681fa83072cdc54f8a17167106064d986ad137905fe02285270a4a0cda03ec33903b60d1c382807c801309bc004417d839a07140298aa682ef01140fb821682eb01145fe403582e6019c172929d006a0d74075416f864e0c12099c151008a04cc77381ef04123b449b28f3282db0c3c0b1416b808a07620b0c7ff0fb61ff43f192eb297218cc1d4831307d6180c1c283f282b30c240b14115927224d425d8b3882030c840eb4025808a040408a93650049053e5ec83c90cc5053682b806d0e16414a0a5c12f00e9052629f804a825f04bc01f401d8cb600720a2c65b15d904fe32d84868027069c009413d8cb6122a001c65b000504de1b58012826b196c2bf412b827e004a094c193002500ae015801281db03b4009408f8cb6023a093c17f0025049626f801280fb01f400941238cb61762089c65b09a1041632d84ce81f7196c09140f78cb6505a07ac65b22ed03c632d88ce81df196cae140cd92ba004a065c6f9002503269fa8012818f52f400940bda8e2004a05dc65b289502be32d87a8814b196ca2740a18cb650e204bc73100250236344801280f71a1c00940798d02004a033c5e10025016632d86588097196c17940498a7e4f7200cce7f0425004600c8011154d011629981a9023e01d401ec33f007d009e81d8cb7078e4132011caaf154d002e03a8086801301fc00a8009008a002c01e80231021002e03f8045001202ec00a82510016009c29f82a91786006c02980430db60bcc0f183a7024e04a2013c07f008a02ec00a81df0092009c00d807a804f01fc00a81df004e02ec00d8858804f009c004807f001602ec12881850555009e00a8045001201240c4800b00fe02ec128818503be139427380510b6e158408982b703d6009c124404980fe002c05d8009002a01642af817d03d60614128804900a6012ca39405980fe02ec004818504a2002c00a81df0296216402c80530ade060c24c84e9024e03d202cc4e509ae0aaa005c07f008a002400a800b1021012e23180cb00cd012600a849b08c607aa022c08d00fe02ec00a81df0036011424a8499074a0162022c015001201fc05d808d00f201240c586d7169a077c00d885903d6078402283a52bba083c10c404580fe02ec0468045003600540ef8049001201e40c583e707de0e3c179804b0179012603f80bb001202340228079002a077c00d885904a206141f19363092a025c2b785c90686004c5d786e30091025e2af81e30bcd01e600a81eb030a01fc117821900a601e41f14045811a01fc05d82510012061400a81df1e5e0e9c0cc849507ce0fbc04b814b10b215bc357804500261b8c15d8049080d01160a58185002a067c02281270a9d025e046807f01760e9c7978009002a2d340c586d30dae006caee812701410236004807f002a00f40208023031602942cd40438d1e010a033c791023d002600486c9001201fc00a81df011a049c02580af00ce125405d803d03320f141ea801b012d02be2988495002a15040f5802908420be2046c009013a012e00a81df00ce00540f5814d00fe02ec01e9363074e0c7403d82e1063a012c179853f0e4a) (ReplayFast.packedGroup 6 0xcda00bc531002201d400480130a4a11cc00b84a5055a039caa38305023600d403e40178022004c11581388023011400480070d4a004c00b914f00220cdc19e846b0a6208d426440118046006c008800909ea004c0bf92130ffe457c00386a52a760c3c0764023808a002400386a5229e08ac00b801309ee12242348389114e034c2b44017922e00460228013002e004400386a509a6011400484f5002605fc90987ff0a1a001c3528453261e050a00bc0450022002427a801302fe484c40091dd0ffe001c3529559002e1034239930f001a0df429884fb057a158458680d3039e01fc9df4017802e0114009800909ea05fc90987ff0b8e0d140c581d8802f002427a801302fe484c3ff80070d4a11cc987809a80230114004801302fe0cdc182847300d24a44235804501e61b0c0048013066e11cc27a817f24261ff43f1854126de0d143af836f007e062c04a83f9067a115c21c832107520b4a006c0092312001a004c013002200341ba80450026005c0048063077a001c35294370fe61d3c081936f011100360228011002e14f40068009000e14c408f910b00e6040403381288023005c29e801300ea004419880371a4e0dd200bc013002e01d4008838306e9005e0098023002e0d140c58374802f037400b4023801a001c259804725a60efa00bc04500260ef429484f107160fe402b800900c6001c35285a90ece1fac26380e90fc6022421c80950ebd00460228013077a14a40048063000e1a9403a82e7022e039cae7400d808a004c1de83590c1e0024003830f020e163c06782d70bee132a004c01306b205b40038013002200ac36d800d05a20022008c011002601a4247838300ea004c1bf80ec8023004c1bf800700561b5c36d86d9002201a424781cd0a6e165c5c383f506d10046003802b0db6004c1ac837502ae1fcc3a78103001a002604482dd0582123a003c0130012001c2b5804500260024003837506b21ab41de81570fde2124a188011091e0dfc03e4011802600241ac800706ea055c3f9874f0f99001e009800906b214c4008800700c601ac1e289c9234e05b403f838300ea04bc08440118012004c16882dd0112123c11584cc800f4f5402295dd01c2034c009800906b20ef42968385002203f43b287db22be001c307830f0122494c20c4007813a005403f84a901be12542a0803f070604b4003852b01620f540af84e8800f011400981b909d20ecc1ea8057000d0046022819902ea011400980b5070a00241de835901ae1f7420a807f105a05945ec4009802605fc004806b004614c4008920b23a61402008c0450046005c0088009004a01ac00980b50596027c003807f27a9008e022801700220024019806b002602d427a817f242620048ee920d00460b2c0a980d301fe00ec92c84bc804701140358013016a150c28080e90046103201dc04500d6477427a801325de03fc07e80e90a0e008e1c3837c802f01140048033004a005403584f5002605fc909880123ba005a008c045001200cc012806b09ea004c0bf9213100247740088015002f0f3c206817927aa0df2008c045002200cc004806b002602d427a817f242620048ee83cf0942068c905850106fa034c1c284b4802300245ec804100d6004c0bf8011002e04940e282cb2416034c02f401780122f640df800917b206ec375401180120094022807917b201ec01d8aa7009e1b4402a8403017a005c29e801102ca0b1442c80e309f6008a012c045002602d4029817102ee009403a807b0da200ec553805101460cfc09d4053808a01ac00980b5059a011400980b500d6058c104820103de213c08581511a064d94651404180a606c40da8aa70072054a019c041122e01140208173030a00cc14e8013001202d403a80cd010e1b44137805b00c2023403d82e5099a03ac01d817d03d2102a030c0131dce3b1c79a85a3026616ea02dc045001201ac00980b5032d0106022800900d6004c05a806117b21b449b78075019a04ac9114033808a00240358013016a032c063803322fe032403a8327060a2f640954033806e052c1df400980121afc04b832105be1ba2004c4f5002605fc90987fd008200cc00d800880670114009805708e600cc234840d014e271420b40098082002427a801302fe484c40091dd0ffe171c3fe80b302ae05ac1c4837d138a24ac1e782b50632018c0b680ec8013011402084f5002605fc909880123ba1ffc3ed83c5264627241c280d314da11ac20684150012005402d83968083011400980d100ea02041e2932302e2002400d8057008102060688075064e020427a801302fe484c3ff85c700260c8416f91f905ca10f2068c045010213d4009817f242620048ee87ff0b8e1ff43f1936f0ebe015c04a801b0082245c0ab831901a2131ca8840d1808a0eb49378436810303341908080819b004c03a80cd02dd02060228013066e0344040836f07f211cc27a817f242620048ee87fd0fc61d7c04a8439098e245ca88830481a30114009833708e613d40bf9213010e01d49b7875f06de025416f816080830f1499189c90082037c1e58075010e05c403f406180d62f644164033810209d2009c0130ad2034c019824f032a0c2418d80610501031603a81a08067004c0a18033018a036c4de80130a62034400d822900fa270c130898c81b7004c29880d10036)))) (q (q (ReplayFast.packedGroup 6 0x13ec9ea95dd0dde03840588018805f003c02b8035005e1a9435680930dd6018407093d50162032c221402f80ae00d427a931f220a015c01a8527263e1ff43ff918b22be03340188059005e016c2fd807b0dee28dc06b831b00d6076c05387c9087d00be949802e8063003c361805502d632441b686b1064601d2017d12500f5007e0548ba100f9007607a8366801312cc19f8190800b001436a800f001a000c00486e527aa005429880e2801300143728005001e0034004801f0dc6001c218810b020a005c1d984e9022e00e487f4009801e0c2c00680050012007c01286e50dc6006c00182cb012e042c082801706c20ecc03180750f861d74061809522fe158403881bb003a155c080401f801e0c2c00480970571003e0028025003e03a4007401f800a00d436a8025000e000caaf84f50ffe20042e391dd003e05ac24a93d52bba0384069801914da0b9402c401f8102003e0078228803301cc0a7806902da01fc1ef401381ea0234009400580620014007c0f50025001600280310006003c4738106801f00140f58003001e00cc02680190086007c0258f91010a08dc70d401f8012432200cc003001e001400c800503d6000c026809f003e35a46f4802f046e346200fc003000a013404f80ad00a6007c6fe829101f1014e001800503d608dc870832d05223e62026c06d20ae0a447b240338b2201fc05e80428033436c10982911f2500160078003000a00648268593021e378c05b8cfe800b000c00780310066164c05e810f000a013403690571802000401382931cd9013604f8de9016e3412019c015029a012c02e8033026206ec5ec4033833a053401981bb009900ce0ce814d0066013605b829e80670f340864031801e000c301801901220532007c003001e180c014814d12120a7c05b819c804f044406d400f8006009c86f817b0176028406885870bee17cc00740278006009c05d80a101a2161c2fb85f300ee003e00d837103ea0abc422826d0336003c0de873e804f041c14882931f2e072475040218722130415788448007000c36d86dd0b1e02f4002858f0142176ca6f853101b5001607d8c02800700a436d8021002a1b6c36e86010006234434c86df000a4f043ab8b870ab601340188033004e02440c740338db61b7400286df0065013636d86dd20a6435c02590cd009a4a3c03f404d8db61b743008003000a1b7c9e0855b11a208443ab8699006707c41d9803312260552001c6010b2e1b6c36e86df014653ac0018247009a03540258053060d000e0018154802f042c00b4003800a02642208002813317f408480990e0200ca052c58f00f9024e0ae8186809b0bf406a402f81ea01fc0428093005e08c47d8402f805e03d4026409381ea01fc6d2808581ea026c0568dd702821dec0b38b8b046235ea026c04d031901e62c880a5017a024a033d2290049005e082807f07660ac2008c067002201e40c482d501fa13d438180f7002e0c24259407980ce0984008406f820a021a008c01100ce13d4004854b10121f1c40091dd021604141d9809705b64ff42b2807f063601e4037806080f30c8421d87cd00c6030403c40078292001a022c0450109007600e8006806300c4003410b808a05140034109800e011409f4105800e011409e4103808a0e7a001c0450006001a080c007008a04d207fc279000d03f69b68006811f001c022808e81f7117c00340f78852001a07ac0450246001a079cfd1000d03c6520800681df0dec00340eda8c6001a075c04509ba001a074c0450226001a072c007008a0412071c007008a03ea06fc007008a03da06ec72b000d036e003804501e9035e9e7800681a301140778006819f568400340cda99e001a05dc007008a02ea065c04524c902be0038045015d02960528006814301140508006819349e400340c7a47e001a05ec007008a4e1a05ac0f1000d02c6022923c81470114885409f8cca001a04dc259000d025e12d8006812319ac003408d8c12001a040c607000d01f602282b3000d01ee022846880f301145034073808a114a035c0450899019e0228b1c80c3011421b405b808a105a02cc0450819015e02283bc80ab01141dc40538cda001a028c45b000d013e2368006809719bc003404188e2001a01dc475000d00d623e800680670164003402b808a0cda012c04b000d008e33a8006802f01144d64011808a00440048a95135a2c740728917140d00460048203010d0026003804508ea00240918011020a0cdc009c30f020d00460038045001211f423a8b1d001b01140038123023100260038045001a002418b922900e900360038045001211f423a81ab00962c74003804508ea11f41de825b08f60c8400680b900ca0a9c548400d808a001c23a847d077a28140068a91263a0c7c171400d808a001c23a847d062e080c9b789aa8013001c22a80d90452012a003c0070a6200440e840078012004400386a5002600348a782b4801b0034022800909ea005ca5f87fd0046462c3ff80070d4a004c21b8473261e0ce4114837d23d60e22011c045001213d400b94bf0ffe149c0088075000e1a9400983ab001a10dc239930f00464f9438180d30712258487a806906fa01f418c4023808a002427a8017297e1ffc006843708e6001c352930f017d005e00480070d4a004c0118017229e0cf2011c0450026) (ReplayFast.packedGroup 5 0x29c28e875f03b60cfc0238503010500162c980ae80070014001801306b1000e00280030452051a002c01101ea08a400380110c060104001801b001200749e183890ee2200c41a801f000a16e405c802301360bda002c55500060ba401293c306420014547401f804a0294047805e803b001c004801101ea180c0208003070a01fc00e83890ee21ffc03c87db07e60e7200ec0f500fe16440228531004a307c06d40098036004407a801d0ad2002200ec0070036000c9e18389244a0e1c46f802505260d4a00dc007007a010400d81050015006e01e8075000e0044001803d051e006c07a83b303b643a43fe9119023a00dc20980a1004a0d1c18d80210912563404a801e8037001c00190e90ffe171c06984a3013a0e22008c007002200c400380110036041421a810b21d2200c41a8003224a076c17480811ff6007417b809b019203cc2cf81d30f2e18fa00ec007010244941908003000a02e484b806509ed006e00380410006433406380e504520ba2008c007004a004407782288023009435f80108033001c9fb903e801f003c0034011a9360412004c015020616440144003800e1c5c01d800302160064008800900e9006607a80e5004a4332001c007002201d438b80030032006c19f8025060a007406e80bf008e0e6c38280a71d9d006e0038019002201d404d8069042a002200cc0070006004403a8717091e00641c580a7004a0d6400e833f017e011c3828ece8033001c04d80cf06b1000e0018011067e01d2001c007002201d401f801b01720c8400c803300761c5c0128065005611840598395139200b42b7800311150066003801100ea00ec38b80810a5a1bdc0028025064202e400c86f10d4a139c35a870d108621348c580f121ee1c6caaf831b14720e2a019c063000e0d642928717004a00ec19080b900ca1384188403181ca523a017c0ef000d00ae0f884e3000646a2008c717004a004406c95d90209004600881050e2e009406c40118e2e004415686f7000e0ab429680eb05ce010427a932d0ffe457c38680070d4a0b9c01282ad0a5a0364015807f1e364f5415a8387093e000403183e12792482a008c0070e2e039c00883b3004a036422a83210002018c1f0802f01021bdc7998031000a1c5c012801f0de202543618547011100c6003852d010213d499685430ffe0b2c8af91ad003100be003802506b204e429285430d864692015c0f501ca3cca008c007009e042c043400f807601ba003c00700560044003c007001b0c2c006822901fd001e02b8035005e001c01286bf001e557c3ff915f019a08a200cc6ef0dd61afc012400f8d4a1ab40078061092a)) (q (ReplayFast.packedGroup 3 0xba000c0010012019c0bb400980120002001c0970005001e02880068023013c003400d801a2cb2000c0030002009404b80751dcd0006003801100ea10c4000800b002e0ecc03a811700720c8404580488003000c00583e107ca007c0108097076609c46d28b6f0002009437180491b2a04b41a78d988043001c015800b07b60f841d98021005a3854207802303f900b6053801e8057001c00583db07c20ecc04a80ab00423a94011c0a901a10086033801f8172031200ec007002303d4076400b800e00ec00580110011006e82182570571006600a80191b39004e5c382932085004607a802e801b003400140098966) (q (ReplayFast.packedGroup 2 0x448228229004900060028001001d00160068001000e0074001810517ea0ae48228bf3004a0014392801703d6099400a8593004e398c9e18012802f000400385f7016a029400d4005800600040038105208a009435f80df000a006a006c001000e00740018105003200a2003c035000e0032004c0f5020a) (ReplayFast.packedGroup 0 0x2042c00580090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34065 : (runProg 6 (evenMask 217) (s34065,get4 s34065 0) p34065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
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
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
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
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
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
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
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
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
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
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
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
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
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
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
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
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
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
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h64 h70 h76 h78 h87 h88 h90 h93 h112 h124 h126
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
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s34065 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,(R Z7634 u88 88),(R u1 Z3 1)⟩,⟨Z1106,Z5390,Z1106,Z1106⟩,⟨(R u109 Z1925 109),(R (R Z6490 u64 64) u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2726 113),(R Z7112 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4252,Z7736,(R u1 Z195 1)⟩,⟨(R u26 Z1317 26),Z5671,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2078,Z6782,Z2078,Z2078⟩,⟨Z2874,Z7253,Z2874,Z2874⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4584 u126 126),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 (R Z1516 u77 77) 93),(R Z5807 u112 112),(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨(R u45 Z2300 45),Z6879,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3145 109),(R Z7357 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z982,(R Z5217 u112 112),Z982,Z982⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6098 u64 64) u70 70),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2530 49),(R Z6961 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3495,Z7453,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3811,(R Z7653 u88 88),(R u65 Z32 65)⟩,⟨(R (R Z1142 u70 70) u88 88),Z5447,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1975,(R Z6688 u64 64),Z1975,Z1975⟩,⟨Z2773,(R Z7173 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R u87 Z343 87),Z4330,Z7778,(R u87 Z343 87)⟩,⟨Z1362,Z5694,Z1362,Z1362⟩,⟨Z2176,Z6814,Z2176,Z2176⟩,⟨(R u113 Z2937 113),(R Z7289 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z724,(R Z4632 u112 112),Z724,Z724⟩,⟨Z1582,(R Z5837 u126 126),Z1582,Z1582⟩,⟨Z2329,(R Z6904 u70 70),Z2329,Z2329⟩,⟨Z3238,(R Z7385 u16 16),Z3238,Z3238⟩⟩,⟨⟨Z1004,(R Z5280 u112 112),Z1004,Z1004⟩,⟨Z1779,(R Z6242 u16 16),Z1779,Z1779⟩,⟨(R u49 Z2579 49),(R (R Z6978 u70 70) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3547,Z7497,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R Z7675 u88 88),(R u65 Z70 65)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5475,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2028,(R Z6726 u70 70),Z2028,Z2028⟩,⟨Z2815,Z7195,Z2815,Z2815⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4366,Z7828,(R (R u8 Z377 8) u16 16)⟩,⟨Z1408,Z5761,Z1408,Z1408⟩,⟨(R u43 Z2217 43),Z6835,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7309 u16 16),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4690,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 (R u87 Z1613 87) 93),(R (R Z5864 u112 112) u126 126),(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6923 u16 16) u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3321,(R Z7411 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z1035,(R Z5308 u126 126),Z1035,Z1035⟩,⟨Z1837,Z6316,Z1837,Z1837⟩,⟨Z2651,(R (R Z7000 u64 64) u70 70),Z2651,Z2651⟩,⟨Z3616,(R Z7563 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z139,Z4196,Z7697,Z139⟩,⟨(R u26 Z1258 26),Z5495,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2055,(R Z6765 u16 16),Z2055,Z2055⟩,⟨Z2844,(R Z7231 u88 88),Z2844,Z2844⟩⟩,⟨⟨(R u78 Z503 78),(R Z4506 u126 126),(R Z7852 u64 64),(R u78 Z503 78)⟩,⟨Z1444,(R (R Z5781 u112 112) u126 126),Z1444,Z1444⟩,⟨(R u107 Z2237 107),Z6851,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z3095 124),(R (R Z7339 u16 16) u88 88),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R Z931 u90 90),Z4719,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z6034 u70 70),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),(R Z6940 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3401,(R Z7430 u88 88),Z3401,Z3401⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5361 u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1878,Z6434,Z1878,Z1878⟩,⟨(R u124 Z2672 124),(R Z7029 u70 70),(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3679,Z7588,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3764,(R Z7640 u88 88),(R u1 Z18 1)⟩,⟨Z1110,(R Z5403 u112 112),Z1110,Z1110⟩,⟨Z1943,Z6506,Z1943,Z1943⟩,⟨Z2749,Z7131,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z233 65),Z4276,Z7750,(R u65 Z233 65)⟩,⟨(R u26 Z1321 26),Z5676,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R (R Z2097 u72 72) u112 112),Z6791,(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨Z2883,Z7263,Z2883,Z2883⟩⟩,⟨⟨(R u45 Z631 45),Z4596,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u26 Z1530 26),Z5813,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2311 45),(R (R Z6885 u16 16) u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3163,(R Z7362 u16 16),Z3163,Z3163⟩⟩,⟨⟨Z991,Z5252,Z991,Z991⟩,⟨Z1754,Z6174,Z1754,Z1754⟩,⟨(R u113 Z2550 113),(R Z6965 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3501,(R Z7460 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3818,(R Z7657 u88 88),(R u1 Z37 1)⟩,⟨(R Z1146 u70 70),(R Z5452 u126 126),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1990,(R Z6712 u64 64),Z1990,Z1990⟩,⟨(R Z2782 u126 126),(R Z7178 u16 16),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z348 u72 72),Z4337,(R Z7786 u64 64),(R Z348 u72 72)⟩,⟨Z1382,(R (R Z5700 u112 112) u126 126),Z1382,Z1382⟩,⟨Z2196,(R Z6820 u88 88),Z2196,Z2196⟩,⟨Z2963,(R Z7296 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R Z749 u16 16),Z4648,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1599 93),Z5842,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u45 Z2334 45),(R Z6908 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3260,(R Z7389 u16 16),Z3260,Z3260⟩⟩,⟨⟨Z1008,Z5286,Z1008,Z1008⟩,⟨Z1784,(R Z6258 u16 16),Z1784,Z1784⟩,⟨(R u113 Z2604 113),(R Z6983 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3569,(R Z7505 u88 88),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,(R Z7679 u88 88),(R u1 Z89 1)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5480,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2038,(R Z6732 u16 16),Z2038,Z2038⟩,⟨(R u87 Z2820 87),(R Z7201 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z429,Z4480,(R Z7836 u64 64),Z429⟩,⟨Z1412,(R Z5766 u126 126),Z1412,Z1412⟩,⟨(R u43 Z2224 43),Z6839,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3042 107),(R (R Z7320 u16 16) u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4695 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1617,Z5964,Z1617,Z1617⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6927 u16 16) u70 70),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3325,Z7415,Z3325,Z3325⟩⟩,⟨⟨Z1039,Z5318,Z1039,Z1039⟩,⟨Z1856,(R Z6348 u64 64),Z1856,Z1856⟩,⟨(R u124 Z2659 124),(R Z7005 u70 70),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3620,(R Z7570 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z4216,Z7714,(R u12 (R u8 Z158 8) 12)⟩,⟨Z1296,(R (R Z5501 u112 112) u126 126),Z1296,Z1296⟩,⟨(R u8 Z2059 8),(R Z6769 u16 16),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2852,(R Z7235 u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4554,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z5788 u126 126),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u107 Z2241 107),(R Z6855 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z3099 124),(R Z7343 u16 16),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z936,Z5193,Z936,Z936⟩,⟨Z1661,(R Z6044 u70 70),Z1661,Z1661⟩,⟨(R u113 Z2517 113),(R (R Z6945 u64 64) u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3437,Z7435,Z3437,Z3437⟩⟩,⟨⟨(R u93 Z1088 93),Z5375,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1882,(R Z6454 u88 88),Z1882,Z1882⟩,⟨Z2681,(R (R Z7035 u64 64) u70 70),Z2681,Z2681⟩,⟨Z3688,Z7598,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R Z7644 u88 88),(R u65 Z22 65)⟩,⟨Z1114,(R Z5408 u112 112),Z1114,Z1114⟩,⟨Z1964,Z6552,Z1964,Z1964⟩,⟨Z2756,Z7146,Z2756,Z2756⟩⟩,⟨⟨(R u8 Z263 8),(R Z4294 u112 112),Z7761,(R u8 Z263 8)⟩,⟨(R u26 Z1325 26),(R Z5682 u112 112),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6800,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2892 u88 88),Z7276,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u78 Z710 78),Z4608,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R (R Z1543 u14 14) u29 29),Z5819,(R (R Z1543 u14 14) u29 29),(R (R Z1543 u14 14) u29 29)⟩,⟨(R u109 Z2315 109),(R Z6893 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3181 u64 64),(R Z7366 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z995,Z5269,Z995,Z995⟩,⟨Z1769,Z6198,Z1769,Z1769⟩,⟨(R u113 Z2554 113),(R (R Z6970 u64 64) u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3519,(R Z7478 u64 64),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,(R Z7662 u88 88),(R u1 Z42 1)⟩,⟨(R u87 Z1187 87),Z5466,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z1994 u70 70),(R Z6717 u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2786 u126 126),(R Z7184 u16 16),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u8 Z359 8),Z4346,Z7791,(R u8 Z359 8)⟩,⟨Z1388,(R Z5707 u126 126),Z1388,Z1388⟩,⟨Z2203,(R Z6825 u88 88),Z2203,Z2203⟩,⟨(R u124 Z2986 124),(R Z7300 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z767,(R Z4668 u126 126),Z767,Z767⟩,⟨(R u87 Z1603 87),(R Z5848 u126 126),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6915 u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u124 Z3295 124),(R Z7393 u16 16),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z1018,Z5294,Z1018,Z1018⟩,⟨(R u43 Z1801 43),Z6298,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2614 113),(R Z6990 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3599,(R (R Z7511 u64 64) u88 88),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R Z7683 u88 88),(R u65 Z116 65)⟩,⟨Z1216,Z5484,Z1216,Z1216⟩,⟨Z2047,Z6740,Z2047,Z2047⟩,⟨(R u87 Z2828 87),Z7217,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4493 u112 112),(R Z7842 u64 64),(R Z455 u77 77)⟩,⟨(R u26 (R u12 Z1416 12) 26),Z5770,(R u26 (R u12 Z1416 12) 26),(R u26 (R u12 Z1416 12) 26)⟩,⟨(R u107 Z2228 107),Z6843,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z3082 124),(R (R Z7331 u16 16) u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z883,(R (R Z4703 u112 112) u126 126),Z883,Z883⟩,⟨Z1627,(R Z5982 u88 88),Z1627,Z1627⟩,⟨(R u49 Z2505 49),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3372,(R Z7422 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R (R Z1063 u23 23) u29 29),(R Z5322 u112 112),(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z1864,Z6384,Z1864,Z1864⟩,⟨Z2664,(R Z7018 u70 70),Z2664,Z2664⟩,⟨Z3639,(R Z7574 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z183,Z4232,Z7724,Z183⟩,⟨(R u26 Z1309 26),(R Z5508 u126 126),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2063,(R Z6773 u16 16),Z2063,Z2063⟩,⟨(R Z2864 u64 64),Z7239,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4564,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1499 93),(R Z5797 u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6868 u64 64),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u124 Z3103 124),(R Z7348 u16 16),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z960,Z5204,Z960,Z960⟩,⟨Z1670,(R (R Z6056 u70 70) u88 88),Z1670,Z1670⟩,⟨Z2522,(R Z6950 u70 70),Z2522,Z2522⟩,⟨Z3462,Z7442,Z3462,Z3462⟩⟩,⟨⟨Z1098,(R Z5380 u126 126),Z1098,Z1098⟩,⟨Z1887,(R Z6466 u88 88),Z1887,Z1887⟩,⟨(R u113 Z2708 113),(R (R Z7056 u16 16) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3713,(R Z7604 u64 64),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3795,(R Z7648 u88 88),(R u65 Z26 65)⟩,⟨Z1126,(R Z5417 u126 126),Z1126,Z1126⟩,⟨Z1968,(R Z6600 u64 64),Z1968,Z1968⟩,⟨Z2763,Z7160,Z2763,Z2763⟩⟩,⟨⟨(R u8 Z309 8),Z4312,(R Z7768 u64 64),(R u8 Z309 8)⟩,⟨(R u26 Z1330 26),(R Z5688 u112 112),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6807,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2924 113),Z7284,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u78 (R (R Z719 u70 70) u77 77) 78),Z4625,(R u78 (R (R Z719 u70 70) u77 77) 78),(R u78 (R (R Z719 u70 70) u77 77) 78)⟩,⟨(R u78 Z1559 78),Z5827,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2322 109),(R (R Z6900 u64 64) u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3232 u64 64),(R Z7381 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1000,(R Z5275 u126 126),Z1000,Z1000⟩,⟨Z1774,Z6218,Z1774,Z1774⟩,⟨(R u113 Z2558 113),(R (R Z6974 u70 70) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3528,(R Z7487 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3831,(R Z7671 u88 88),(R u65 Z63 65)⟩,⟨(R u87 Z1191 87),(R Z5471 u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2018,(R Z6721 u70 70),Z2018,Z2018⟩,⟨Z2804,(R Z7190 u88 88),Z2804,Z2804⟩⟩,⟨⟨(R u8 Z366 8),Z4354,(R Z7796 u64 64),(R u8 Z366 8)⟩,⟨Z1393,(R Z5756 u112 112),Z1393,Z1393⟩,⟨(R u43 Z2212 43),Z6830,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3016 43),(R Z7304 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z775,(R Z4675 u112 112),Z775,Z775⟩,⟨(R u93 (R u87 Z1609 87) 93),(R Z5856 u112 112),(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6919 u16 16) u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3317,(R Z7399 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z1025,Z5302,Z1025,Z1025⟩,⟨(R u107 Z1827 107),Z6306,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2628,(R Z6995 u70 70),Z2628,Z2628⟩,⟨Z3610,Z7534,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,Z7688,(R u65 Z126 65)⟩,⟨(R u8 Z1220 8),(R Z5489 u112 112),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2051,(R Z6752 u88 88),Z2051,Z2051⟩,⟨Z2834,(R Z7226 u64 64),Z2834,Z2834⟩⟩,⟨⟨(R u26 (R u12 Z473 12) 26),Z4497,(R Z7847 u64 64),(R u26 (R u12 Z473 12) 26)⟩,⟨(R u26 Z1424 26),Z5775,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2233 107),(R Z6847 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z3090 124),(R (R Z7335 u16 16) u88 88),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z921,(R Z4714 u126 126),Z921,Z921⟩,⟨(R Z1647 u64 64),Z5992,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2509 113),(R Z6936 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3392,(R Z7426 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R (R Z1068 u23 23) u29 29),Z5353,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z1870,Z6410,Z1870,Z1870⟩,⟨(R u124 Z2668 124),(R Z7023 u70 70),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3671,Z7579,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4240,(R Z7729 u64 64),(R Z191 u76 76)⟩,⟨(R u26 Z1313 26),Z5666,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u8 Z2067 8),(R Z6777 u16 16),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2868,Z7244,Z2868,Z2868⟩⟩,⟨⟨(R u12 Z573 12),(R Z4572 u112 112),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1507 93),(R Z5802 u112 112),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u107 Z2270 107),Z6872,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u45 Z3111 45),(R Z7353 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z970,Z5212,Z970,Z970⟩,⟨(R Z1676 u88 88),(R Z6066 u70 70),(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u49 Z2526 49),(R Z6957 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3467,Z7448,Z3467,Z3467⟩⟩,⟨⟨Z1102,(R Z5385 u112 112),Z1102,Z1102⟩,⟨(R u45 Z1892 45),(R Z6476 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2718 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3733,Z7628,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3761,(R Z7636 u88 88),(R u1 Z8 1)⟩,⟨Z1107,Z5391,Z1107,Z1107⟩,⟨(R u109 Z1930 109),(R (R Z6492 u64 64) u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2734,(R Z7116 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z200 1),Z4254,Z7737,(R u1 Z200 1)⟩,⟨(R u26 Z1318 26),Z5673,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2081,Z6784,Z2081,Z2081⟩,⟨Z2877,Z7255,Z2877,Z2877⟩⟩,⟨⟨(R u12 Z589 12),Z4586,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u93 (R Z1517 u77 77) 93),(R (R Z5809 u112 112) u126 126),(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨(R u45 Z2301 45),(R Z6880 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7358 u16 16),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z986,Z5218,Z986,Z986⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6100 u64 64) u70 70),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2531 49),(R Z6962 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3496,Z7455,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3813,(R Z7654 u88 88),(R u65 Z34 65)⟩,⟨(R Z1143 u88 88),Z5448,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1981,Z6694,Z1981,Z1981⟩,⟨Z2776,(R Z7174 u16 16),Z2776,Z2776⟩⟩,⟨⟨Z344,Z4331,(R Z7781 u64 64),Z344⟩,⟨Z1365,(R Z5696 u126 126),Z1365,Z1365⟩,⟨Z2177,(R Z6817 u64 64),Z2177,Z2177⟩,⟨Z2942,(R Z7292 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R Z746 u16 16),Z4636,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1591,(R Z5838 u112 112),Z1591,Z1591⟩,⟨(R u45 Z2330 45),(R (R Z6905 u70 70) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3239,(R Z7386 u16 16),Z3239,Z3239⟩⟩,⟨⟨Z1005,Z5281,Z1005,Z1005⟩,⟨Z1780,(R (R Z6248 u16 16) u88 88),Z1780,Z1780⟩,⟨(R u49 Z2588 49),(R (R Z6980 u70 70) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3551,(R Z7501 u88 88),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R Z7676 u88 88),(R u65 Z71 65)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5476 u112 112),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2029,(R Z6727 u70 70),Z2029,Z2029⟩,⟨(R u87 Z2817 87),Z7196,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4368,(R Z7829 u64 64),(R (R u8 Z378 8) u16 16)⟩,⟨Z1409,Z5762,Z1409,Z1409⟩,⟨(R u43 Z2221 43),Z6836,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7314 u16 16),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4692,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1614 93),(R Z5865 u112 112),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R Z2456 u64 64),(R (R Z6924 u16 16) u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3322,Z7412,Z3322,Z3322⟩⟩,⟨⟨(R Z1036 u88 88),(R Z5312 u126 126),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1849,Z6332,Z1849,Z1849⟩,⟨(R Z2652 u60 60),(R Z7002 u70 70),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3617,(R Z7567 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z141,Z4206,Z7703,Z141⟩,⟨(R Z1280 u29 29),(R Z5497 u126 126),(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨(R u8 Z2056 8),(R Z6766 u16 16),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2846,(R Z7232 u88 88),Z2846,Z2846⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4508 u126 126),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u124 Z1446 124),(R Z5782 u112 112),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u107 Z2238 107),Z6852,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z3096 124),(R (R Z7340 u16 16) u88 88),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z932,Z4720,Z932,Z932⟩,⟨Z1655,(R (R Z6038 u16 16) u70 70),Z1655,Z1655⟩,⟨(R u113 Z2514 113),(R Z6941 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3432,(R Z7432 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u93 Z1077 93),Z5362,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1879,Z6442,Z1879,Z1879⟩,⟨Z2673,(R (R Z7030 u64 64) u70 70),Z2673,Z2673⟩,⟨Z3680,Z7593,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R Z7641 u88 88),(R u65 Z19 65)⟩,⟨Z1111,Z5404,Z1111,Z1111⟩,⟨Z1956,Z6526,Z1956,Z1956⟩,⟨Z2750,Z7139,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z239 65),Z4280,(R Z7758 u64 64),(R u65 Z239 65)⟩,⟨(R u26 Z1322 26),(R Z5678 u126 126),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R (R Z2099 u72 72) u112 112),(R Z6792 u64 64),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨(R Z2888 u88 88),(R Z7264 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u45 Z633 45),Z4600,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u26 Z1532 26),(R Z5816 u126 126),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u45 Z2312 45),(R (R Z6889 u70 70) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3176,(R Z7363 u16 16),Z3176,Z3176⟩⟩,⟨⟨Z992,Z5254,Z992,Z992⟩,⟨Z1755,Z6182,Z1755,Z1755⟩,⟨(R u113 Z2551 113),(R Z6966 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3506,Z7466,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3820,(R Z7658 u88 88),(R u1 Z39 1)⟩,⟨(R (R Z1147 u70 70) u88 88),Z5453,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R Z1991 u70 70),(R Z6713 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2783,(R Z7179 u16 16),Z2783,Z2783⟩⟩,⟨⟨(R u8 Z354 8),Z4338,Z7787,(R u8 Z354 8)⟩,⟨Z1383,(R Z5701 u112 112),Z1383,Z1383⟩,⟨Z2200,(R Z6822 u88 88),Z2200,Z2200⟩,⟨(R u26 Z2964 26),(R Z7297 u16 16),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨Z755,Z4652,Z755,Z755⟩,⟨(R u93 (R u87 Z1600 87) 93),(R Z5843 u112 112),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u45 Z2335 45),(R Z6910 u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3261,(R Z7390 u16 16),Z3261,Z3261⟩⟩,⟨⟨Z1009,(R Z5287 u112 112),Z1009,Z1009⟩,⟨(R u43 Z1789 43),(R Z6280 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2605 113),(R Z6985 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3572,(R Z7507 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3877,(R Z7680 u88 88),(R u1 Z91 1)⟩,⟨Z1212,Z5481,Z1212,Z1212⟩,⟨Z2043,(R Z6736 u88 88),Z2043,Z2043⟩,⟨Z2821,(R Z7203 u88 88),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z434 65),Z4484,Z7837,(R u65 Z434 65)⟩,⟨Z1413,Z5767,Z1413,Z1413⟩,⟨(R u43 Z2225 43),Z6840,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3044 107),(R Z7323 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4696 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1618 87),Z5972,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6928 u16 16) u70 70),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3327,Z7417,Z3327,Z3327⟩⟩,⟨⟨(R Z1040 u88 88),Z5319,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1859,Z6350,Z1859,Z1859⟩,⟨Z2660,(R Z7007 u70 70),Z2660,Z2660⟩,⟨Z3632,(R Z7571 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4220,Z7721,(R u12 (R u8 Z159 8) 12)⟩,⟨(R u93 Z1299 93),(R Z5502 u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2060,(R Z6770 u16 16),Z2060,Z2060⟩,⟨Z2853,(R Z7236 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u43 Z531 43),Z4556,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1493 93),Z5790,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2242,Z6857,Z2242,Z2242⟩,⟨(R u124 Z3100 124),(R Z7344 u16 16),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z957 u23 23),Z5198,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1663,(R Z6050 u70 70),Z1663,Z1663⟩,⟨(R u113 Z2518 113),(R Z6946 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3439,Z7436,Z3439,Z3439⟩⟩,⟨⟨Z1095,Z5376,Z1095,Z1095⟩,⟨Z1884,(R Z6456 u88 88),Z1884,Z1884⟩,⟨(R u49 Z2682 49),(R (R Z7036 u64 64) u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3707,Z7599,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R Z7645 u88 88),(R u65 Z23 65)⟩,⟨Z1115,(R (R Z5410 u112 112) u126 126),Z1115,Z1115⟩,⟨Z1965,Z6554,Z1965,Z1965⟩,⟨Z2757,Z7149,Z2757,Z2757⟩⟩,⟨⟨(R Z272 u14 14),(R Z4296 u112 112),Z7763,(R Z272 u14 14)⟩,⟨(R u26 Z1326 26),Z5683,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6801,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2893,Z7281,Z2893,Z2893⟩⟩,⟨⟨(R u78 Z713 78),(R Z4616 u126 126),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u93 Z1547 93),(R Z5823 u112 112),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2316 109),(R Z6895 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3182 u64 64),(R Z7368 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z996,Z5271,Z996,Z996⟩,⟨Z1770,Z6206,Z1770,Z1770⟩,⟨(R u113 Z2555 113),(R (R Z6971 u70 70) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3521,(R Z7482 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3827,(R Z7667 u88 88),(R u1 Z43 1)⟩,⟨(R u87 Z1188 87),Z5467,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z1995 u70 70),(R Z6718 u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2787,(R Z7186 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z360 8),Z4348,Z7792,(R u8 Z360 8)⟩,⟨Z1389,Z5753,Z1389,Z1389⟩,⟨Z2204,(R Z6826 u88 88),Z2204,Z2204⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7301 u16 16),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z772 u77 77),Z4672,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1604,(R Z5852 u126 126),Z1604,Z1604⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z6916 u64 64) u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u124 Z3297 124),(R (R Z7394 u16 16) u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z1019,(R Z5298 u112 112),Z1019,Z1019⟩,⟨(R u107 Z1815 107),Z6300,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2616 113),(R (R Z6991 u64 64) u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3606,Z7518,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,(R (R Z7684 u64 64) u88 88),(R u65 Z117 65)⟩,⟨(R u8 Z1217 8),(R Z5486 u126 126),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2048,Z6742,Z2048,Z2048⟩,⟨(R u87 Z2831 87),Z7218,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z459,(R Z4494 u112 112),Z7843,Z459⟩,⟨Z1418,(R Z5772 u126 126),Z1418,Z1418⟩,⟨(R u107 Z2229 107),Z6844,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 Z3083 124),(R (R Z7332 u16 16) u88 88),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u26 Z894 26),(R (R Z4704 u112 112) u126 126),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1630,(R Z5984 u88 88),Z1630,Z1630⟩,⟨(R u113 Z2506 113),(R Z6933 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3375,(R Z7423 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R (R Z1064 u23 23) u29 29),Z5323,(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z1866,(R Z6402 u88 88),Z1866,Z1866⟩,⟨(R u124 Z2665 124),(R Z7019 u70 70),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3641,(R Z7576 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z4234 u112 112),(R Z7726 u64 64),(R (R Z188 u72 72) u76 76)⟩,⟨(R u26 Z1310 26),Z5663,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u8 Z2064 8),(R Z6774 u16 16),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2865 u64 64),Z7241,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4566,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1501 93),Z5798,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u43 Z2247 43),Z6869,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3104 124),(R Z7349 u16 16),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u87 Z967 87),(R Z5206 u126 126),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R Z1672 u88 88),(R Z6058 u70 70),(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u49 Z2523 49),(R Z6952 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3463,(R Z7443 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z1099,Z5381,Z1099,Z1099⟩,⟨Z1888,(R Z6470 u88 88),Z1888,Z1888⟩,⟨(R u113 Z2712 113),(R Z7059 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3715,Z7614,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R Z7649 u88 88),(R u65 Z27 65)⟩,⟨Z1128,Z5444,Z1128,Z1128⟩,⟨Z1969,Z6646,Z1969,Z1969⟩,⟨Z2764,(R Z7162 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R u87 Z340 87),Z4322,Z7772,(R u87 Z340 87)⟩,⟨(R u26 Z1332 26),Z5689,(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6808,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2928 113),(R Z7286 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 (R Z720 u77 77) 78),Z4626,(R u78 (R Z720 u77 77) 78),(R u78 (R Z720 u77 77) 78)⟩,⟨Z1572,(R Z5828 u112 112),Z1572,Z1572⟩,⟨(R u109 Z2323 109),(R (R Z6901 u16 16) u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3234 u64 64),(R (R Z7382 u16 16) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1001,Z5276,Z1001,Z1001⟩,⟨Z1775,(R Z6232 u64 64),Z1775,Z1775⟩,⟨Z2574,(R (R Z6975 u70 70) u88 88),Z2574,Z2574⟩,⟨Z3533,(R Z7488 u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R (R Z7672 u64 64) u88 88),(R u65 Z64 65)⟩,⟨(R u87 Z1192 87),Z5472,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2020,(R Z6722 u70 70),Z2020,Z2020⟩,⟨(R Z2809 u23 23),Z7191,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u8 Z369 8),Z4356,Z7819,(R u8 Z369 8)⟩,⟨Z1394,Z5757,Z1394,Z1394⟩,⟨(R u43 Z2213 43),Z6832,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3018 43),(R Z7305 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z776 u77 77),(R Z4676 u112 112),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1610 93),(R Z5858 u126 126),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z6920 u16 16) u70 70) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3318,Z7401,Z3318,Z3318⟩⟩,⟨⟨Z1029,(R Z5303 u112 112),Z1029,Z1029⟩,⟨(R u107 Z1828 107),Z6310,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2644,(R Z6996 u70 70),Z2644,Z2644⟩,⟨Z3613,Z7535,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,Z7693,(R u65 Z127 65)⟩,⟨(R u8 Z1221 8),(R Z5492 u126 126),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2052,Z6758,Z2052,Z2052⟩,⟨Z2840,(R Z7227 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u12 Z474 12),Z4498,(R Z7848 u64 64),(R u12 Z474 12)⟩,⟨(R u26 (R u12 Z1425 12) 26),(R Z5777 u126 126),(R u26 (R u12 Z1425 12) 26),(R u26 (R u12 Z1425 12) 26)⟩,⟨(R u107 Z2234 107),Z6848,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3091 124),(R (R Z7336 u16 16) u88 88),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z922,(R Z4716 u126 126),Z922,Z922⟩,⟨(R (R Z1648 u16 16) u64 64),Z5994,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),(R Z6937 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3394,(R Z7427 u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u93 (R u87 Z1070 87) 93),Z5357,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z1875,Z6414,Z1875,Z1875⟩,⟨(R u124 Z2669 124),(R (R Z7026 u64 64) u70 70),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3672,Z7584,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R Z4246 u126 126),(R Z7732 u64 64),(R (R Z192 u72 72) u76 76)⟩,⟨(R u26 Z1314 26),(R Z5667 u112 112),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u8 Z2068 8),(R (R Z6778 u16 16) u64 64),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2869,Z7246,Z2869,Z2869⟩⟩,⟨⟨(R u12 Z579 12),Z4574,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1510 93),Z5803,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6873 u64 64),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u45 Z3117 45),(R Z7354 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z971,Z5213,Z971,Z971⟩,⟨Z1678,(R Z6068 u70 70),Z1678,Z1678⟩,⟨(R u49 Z2527 49),(R (R Z6958 u64 64) u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3488,Z7449,Z3488,Z3488⟩⟩,⟨⟨Z1103,Z5386,Z1103,Z1103⟩,⟨(R u45 Z1898 45),(R Z6482 u88 88),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2719 113),(R Z7070 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3756,(R Z7629 u64 64),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3762,(R Z7638 u88 88),(R u1 Z11 1)⟩,⟨Z1108,(R Z5392 u112 112),Z1108,Z1108⟩,⟨(R u109 Z1931 109),Z6494,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2742,(R (R Z7117 u64 64) u88 88),Z2742,Z2742⟩⟩,⟨⟨(R u1 Z206 1),Z4256,Z7739,(R u1 Z206 1)⟩,⟨(R u26 Z1319 26),Z5674,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2087,Z6787,Z2087,Z2087⟩,⟨Z2878,(R Z7256 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4588,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 (R Z1518 u77 77) 93),(R Z5810 u112 112),(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R u45 Z2309 45),(R Z6882 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7360 u16 16),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z989,(R Z5220 u126 126),Z989,Z989⟩,⟨Z1731,(R Z6108 u16 16),Z1731,Z1731⟩,⟨(R u49 Z2532 49),(R Z6963 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3498,Z7457,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3816,(R Z7655 u88 88),Z35⟩,⟨(R (R Z1144 u70 70) u88 88),(R Z5449 u112 112),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1983,(R Z6708 u64 64),Z1983,Z1983⟩,⟨Z2779,(R (R Z7176 u16 16) u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u87 Z345 87),Z4332,Z7783,(R u87 Z345 87)⟩,⟨Z1371,Z5697,Z1371,Z1371⟩,⟨Z2178,(R Z6818 u88 88),Z2178,Z2178⟩,⟨Z2946,(R Z7294 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R Z747 u16 16),(R Z4642 u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1594 u23 23) u29 29),Z5839,(R (R Z1594 u23 23) u29 29),(R (R Z1594 u23 23) u29 29)⟩,⟨(R u45 Z2331 45),(R Z6906 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3241,(R (R Z7387 u16 16) u64 64),Z3241,Z3241⟩⟩,⟨⟨Z1006,(R Z5283 u126 126),Z1006,Z1006⟩,⟨Z1781,(R Z6252 u16 16),Z1781,Z1781⟩,⟨(R u113 Z2602 113),(R (R (R Z6981 u64 64) u70 70) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3559,(R Z7502 u88 88),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3874,(R (R Z7677 u64 64) u88 88),(R Z87 u70 70)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5477,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2032,(R Z6729 u70 70),Z2032,Z2032⟩,⟨Z2818,Z7198,Z2818,Z2818⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4474,Z7833,(R (R u8 Z379 8) u16 16)⟩,⟨Z1410,(R Z5763 u112 112),Z1410,Z1410⟩,⟨(R u43 Z2222 43),Z6837,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3037 107),(R Z7318 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4693 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1615 87),(R (R Z5868 u112 112) u126 126),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R Z2457 u16 16),(R (R Z6925 u16 16) u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3323,Z7413,Z3323,Z3323⟩⟩,⟨⟨(R Z1037 u88 88),Z5315,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1850,Z6342,Z1850,Z1850⟩,⟨(R Z2653 u60 60),(R Z7003 u70 70),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3618,(R Z7568 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z4208,(R Z7704 u64 64),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u93 Z1292 93),Z5498,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2057,(R (R Z6767 u16 16) u88 88),Z2057,Z2057⟩,⟨Z2847,(R Z7233 u88 88),Z2847,Z2847⟩⟩,⟨⟨Z512,Z4510,Z512,Z512⟩,⟨(R u124 Z1448 124),(R Z5784 u126 126),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2239 107),Z6853,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3097 124),(R (R Z7341 u16 16) u88 88),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z933 u90 90),(R Z4730 u126 126),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1657,(R (R Z6040 u16 16) u70 70),Z1657,Z1657⟩,⟨(R u113 Z2515 113),(R Z6942 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3433,(R (R Z7433 u64 64) u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u93 (R u87 Z1082 87) 93),Z5373,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z1880,(R Z6446 u64 64),Z1880,Z1880⟩,⟨(R u124 Z2674 124),(R Z7032 u70 70),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3683,Z7595,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3767,(R (R Z7642 u64 64) u88 88),(R u65 Z20 65)⟩,⟨Z1112,(R Z5406 u126 126),Z1112,Z1112⟩,⟨Z1959,(R Z6530 u64 64),Z1959,Z1959⟩,⟨Z2751,Z7141,Z2751,Z2751⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),Z4284,Z7759,(R (R Z244 u70 70) u77 77)⟩,⟨(R u26 Z1323 26),Z5679,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R (R Z2100 u72 72) u112 112),(R Z6794 u88 88),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨(R Z2889 u88 88),Z7268,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R Z639 u14 14) u29 29),(R Z4602 u112 112),(R (R Z639 u14 14) u29 29),(R (R Z639 u14 14) u29 29)⟩,⟨Z1534,Z5817,Z1534,Z1534⟩,⟨(R u109 Z2313 109),(R Z6891 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3179 u64 64),(R Z7364 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z993,(R Z5256 u126 126),Z993,Z993⟩,⟨Z1756,(R Z6186 u88 88),Z1756,Z1756⟩,⟨(R u113 Z2552 113),(R Z6967 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3510,Z7475,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R (R Z7659 u64 64) u88 88),(R u1 Z40 1)⟩,⟨(R u87 Z1185 87),Z5464,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z1992 u70 70),(R Z6714 u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2784 u126 126),(R Z7181 u16 16),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u8 Z356 8),Z4340,Z7788,(R u8 Z356 8)⟩,⟨Z1385,(R Z5703 u126 126),Z1385,Z1385⟩,⟨Z2201,(R Z6823 u88 88),Z2201,Z2201⟩,⟨(R u26 Z2965 26),(R Z7298 u16 16),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z756,(R Z4656 u112 112),Z756,Z756⟩,⟨(R u93 Z1601 93),(R (R Z5845 u112 112) u126 126),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u45 Z2337 45),(R Z6912 u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3262,(R (R Z7391 u16 16) u64 64),Z3262,Z3262⟩⟩,⟨⟨Z1010,(R Z5290 u126 126),Z1010,Z1010⟩,⟨(R u43 Z1792 43),(R (R Z6290 u16 16) u64 64),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2612 113),(R Z6987 u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3575,(R Z7508 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3878,(R (R Z7681 u64 64) u88 88),(R u1 Z100 1)⟩,⟨(R u8 Z1213 8),Z5482,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2044,Z6738,Z2044,Z2044⟩,⟨(R u87 Z2822 87),(R Z7215 u88 88),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u65 Z440 65),Z4488,(R Z7839 u64 64),(R u65 Z440 65)⟩,⟨(R u26 Z1414 26),Z5768,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2226 107),Z6841,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3045 107),(R Z7326 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4701 u112 112) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1625,Z5976,Z1625,Z1625⟩,⟨(R u49 Z2490 49),(R (R Z6929 u16 16) u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3328,Z7419,Z3328,Z3328⟩⟩,⟨⟨(R Z1041 u88 88),Z5320,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1862,(R Z6356 u88 88),Z1862,Z1862⟩,⟨(R u124 Z2662 124),(R (R Z7008 u64 64) u70 70),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3633,(R Z7572 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4224,(R Z7722 u64 64),(R u12 Z161 12)⟩,⟨(R Z1304 u90 90),(R Z5504 u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2061,(R Z6771 u16 16),Z2061,Z2061⟩,⟨Z2856,(R (R Z7237 u64 64) u88 88),Z2856,Z2856⟩⟩,⟨⟨(R u107 Z551 107),Z4558,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1494 93),(R Z5791 u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u43 Z2243 43),Z6861,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3101 124),(R Z7346 u16 16),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z958 u23 23),Z5202,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1664,(R Z6052 u70 70),Z1664,Z1664⟩,⟨(R u113 Z2520 113),(R (R Z6947 u70 70) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3445,Z7438,Z3445,Z3445⟩⟩,⟨⟨Z1096,(R Z5377 u112 112),Z1096,Z1096⟩,⟨Z1885,(R Z6458 u88 88),Z1885,Z1885⟩,⟨(R u49 Z2688 49),Z7049,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3708,Z7601,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,(R Z7646 u88 88),(R u65 Z24 65)⟩,⟨Z1117,(R Z5411 u112 112),Z1117,Z1117⟩,⟨Z1966,Z6556,Z1966,Z1966⟩,⟨Z2759,(R Z7157 u64 64),Z2759,Z2759⟩⟩,⟨⟨Z300,Z4300,Z7764,Z300⟩,⟨(R u26 Z1327 26),(R Z5685 u126 126),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6805 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u49 Z2902 49),(R Z7282 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 Z716 78),Z4620,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u93 (R u78 Z1548 78) 93),Z5824,(R u93 (R u78 Z1548 78) 93),(R u93 (R u78 Z1548 78) 93)⟩,⟨(R u109 Z2319 109),(R Z6897 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3184 u64 64),(R (R Z7369 u16 16) u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z998,(R Z5272 u112 112),Z998,Z998⟩,⟨Z1771,Z6208,Z1771,Z1771⟩,⟨(R u113 Z2556 113),(R (R Z6972 u70 70) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3522,Z7484,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,(R Z7668 u88 88),(R u1 Z44 1)⟩,⟨(R u87 Z1189 87),(R Z5468 u112 112),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1996,(R (R Z6719 u70 70) u88 88),Z1996,Z1996⟩,⟨Z2795,(R (R Z7187 u16 16) u64 64),Z2795,Z2795⟩⟩,⟨⟨(R u8 Z363 8),(R Z4350 u112 112),(R Z7793 u64 64),(R u8 Z363 8)⟩,⟨Z1390,Z5754,Z1390,Z1390⟩,⟨Z2205,(R Z6827 u88 88),Z2205,Z2205⟩,⟨Z2999,(R Z7302 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R Z773 u77 77),(R Z4673 u112 112),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u87 Z1606 87),(R Z5853 u112 112),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6917 u16 16) u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u124 Z3308 124),(R (R Z7396 u16 16) u64 64),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z1023,Z5299,Z1023,Z1023⟩,⟨(R u107 Z1818 107),(R Z6302 u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2617 113),(R Z6992 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3608,Z7526,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3883,(R (R Z7686 u64 64) u88 88),(R u65 Z118 65)⟩,⟨(R u8 Z1218 8),Z5487,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2049,(R Z6747 u64 64),Z2049,Z2049⟩,⟨(R u87 Z2832 87),Z7223,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u26 (R u12 Z462 12) 26),(R Z4495 u112 112),Z7844,(R u26 (R u12 Z462 12) 26)⟩,⟨(R u12 Z1419 12),Z5773,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u107 Z2230 107),Z6845,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z3085 124),(R (R Z7333 u16 16) u88 88),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u26 Z900 26),(R Z4706 u112 112),(R u26 Z900 26),(R u26 Z900 26)⟩,⟨Z1636,Z5988,Z1636,Z1636⟩,⟨(R u113 Z2507 113),(R (R Z6934 u70 70) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3378,(R Z7424 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R Z1065 u23 23),(R Z5325 u126 126),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1867,(R Z6404 u88 88),Z1867,Z1867⟩,⟨Z2666,(R Z7020 u70 70),Z2666,Z2666⟩,⟨Z3652,(R (R Z7577 u64 64) u88 88),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4236 u112 112),Z7727,(R (R Z189 u72 72) u76 76)⟩,⟨(R u26 Z1311 26),Z5664,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u8 Z2065 8),(R Z6775 u16 16),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2866 u64 64),Z7242,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u107 Z558 107),Z4568,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1503 93),(R Z5800 u126 126),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6870,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3105,(R Z7351 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R u87 Z968 87),Z5207,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1673 u88 88),(R Z6062 u70 70),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u49 Z2524 49),(R Z6954 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3464,Z7444,Z3464,Z3464⟩⟩,⟨⟨Z1100,Z5383,Z1100,Z1100⟩,⟨Z1889,(R Z6472 u88 88),Z1889,Z1889⟩,⟨(R u113 Z2713 113),(R Z7062 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3716,Z7619,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,(R Z7650 u88 88),(R u65 Z28 65)⟩,⟨Z1130,Z5445,Z1130,Z1130⟩,⟨Z1970,Z6658,Z1970,Z1970⟩,⟨Z2770,(R Z7169 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z341,Z4324,Z7774,Z341⟩,⟨Z1360,(R Z5691 u126 126),Z1360,Z1360⟩,⟨Z2155,Z6809,Z2155,Z2155⟩,⟨(R u113 Z2930 113),Z7287,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u78 (R (R Z721 u70 70) u77 77) 78),Z4627,(R u78 (R (R Z721 u70 70) u77 77) 78),(R u78 (R (R Z721 u70 70) u77 77) 78)⟩,⟨Z1578,(R (R Z5830 u112 112) u126 126),Z1578,Z1578⟩,⟨(R u109 Z2325 109),(R Z6902 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3235 u64 64),(R Z7383 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1002,Z5278,Z1002,Z1002⟩,⟨Z1776,(R Z6234 u16 16),Z1776,Z1776⟩,⟨Z2575,(R (R Z6976 u70 70) u88 88),Z2575,Z2575⟩,⟨Z3545,(R Z7489 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R Z7673 u88 88),(R u65 Z65 65)⟩,⟨(R u87 Z1193 87),Z5473,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2021,(R Z6723 u70 70),Z2021,Z2021⟩,⟨(R Z2810 u23 23),Z7192,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u8 Z372 8),(R Z4362 u126 126),(R Z7822 u64 64),(R u8 Z372 8)⟩,⟨Z1399,(R Z5759 u126 126),Z1399,Z1399⟩,⟨(R u43 Z2214 43),Z6833,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7306 u16 16) u64 64),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u78 Z806 78),Z4680,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u93 Z1611 93),Z5859,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6921 u16 16) u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3319,Z7406,Z3319,Z3319⟩⟩,⟨⟨Z1030,(R (R Z5305 u112 112) u126 126),Z1030,Z1030⟩,⟨(R u107 Z1830 107),Z6312,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2649 u60 60),(R Z6997 u70 70),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3614,(R Z7538 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3966 u126 126),Z7695,(R u65 Z128 65)⟩,⟨(R Z1223 u23 23),Z5493,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u8 Z2053 8),Z6760,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2841,(R Z7228 u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z4499,(R Z7850 u64 64),(R u26 (R u12 Z475 12) 26)⟩,⟨(R u26 (R u12 Z1427 12) 26),Z5778,(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨(R u107 Z2235 107),Z6849,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3093 124),(R (R Z7337 u16 16) u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z925,Z4717,Z925,Z925⟩,⟨(R (R Z1649 u16 16) u64 64),Z6006,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),(R Z6938 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3395,(R Z7428 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u87 Z1071 87),(R Z5358 u112 112),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1876,Z6422,Z1876,Z1876⟩,⟨Z2670,(R Z7027 u70 70),Z2670,Z2670⟩,⟨Z3674,Z7586,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R Z4248 u126 126),Z7733,(R (R Z193 u72 72) u76 76)⟩,⟨(R u26 Z1315 26),Z5668,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u8 Z2069 8),Z6779,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2871,(R Z7247 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4576,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 (R Z1513 u77 77) 93),(R Z5805 u126 126),(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6874,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u45 Z3119 45),(R Z7355 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u87 Z980 87),Z5214,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6078 u70 70),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2528 49),(R (R Z6959 u70 70) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3489,Z7451,Z3489,Z3489⟩⟩,⟨⟨Z1104,(R Z5388 u126 126),Z1104,Z1104⟩,⟨(R u109 Z1918 109),(R Z6484 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2720 113),(R Z7081 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3758,(R Z7632 u64 64),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3763,(R Z7639 u88 88),(R u1 Z14 1)⟩,⟨Z1109,(R Z5395 u126 126),Z1109,Z1109⟩,⟨Z1939,Z6498,Z1939,Z1939⟩,⟨Z2748,Z7124,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z232 65),Z4274,(R Z7740 u64 64),(R u65 Z232 65)⟩,⟨(R u26 Z1320 26),(R Z5675 u112 112),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R Z2096 u112 112),Z6788,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2880,Z7261,Z2880,Z2880⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4592,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1519,(R Z5812 u126 126),Z1519,Z1519⟩,⟨(R u45 Z2310 45),(R Z6883 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7361 u16 16) u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z990,Z5221,Z990,Z990⟩,⟨Z1742,Z6148,Z1742,Z1742⟩,⟨(R u113 Z2549 113),(R Z6964 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3500,Z7459,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3817,(R Z7656 u88 88),(R u1 Z36 1)⟩,⟨(R (R Z1145 u70 70) u88 88),Z5450,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1986,(R Z6710 u64 64),Z1986,Z1986⟩,⟨(R Z2781 u126 126),(R Z7177 u16 16),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u87 Z346 87),Z4336,Z7785,(R u87 Z346 87)⟩,⟨Z1381,(R Z5698 u112 112),Z1381,Z1381⟩,⟨Z2195,(R Z6819 u88 88),Z2195,Z2195⟩,⟨(R u26 Z2953 26),(R (R Z7295 u16 16) u88 88),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4644 u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1598 u23 23) u29 29),(R Z5841 u126 126),(R (R Z1598 u23 23) u29 29),(R (R Z1598 u23 23) u29 29)⟩,⟨(R u45 Z2332 45),(R Z6907 u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3258,(R Z7388 u16 16),Z3258,Z3258⟩⟩,⟨⟨Z1007,Z5284,Z1007,Z1007⟩,⟨Z1782,(R Z6256 u16 16),Z1782,Z1782⟩,⟨(R u113 Z2603 113),(R Z6982 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3564,(R Z7503 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z88,Z3875,(R Z7678 u88 88),Z88⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5479 u126 126),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2035,(R (R Z6730 u64 64) u70 70),Z2035,Z2035⟩,⟨Z2819,Z7200,Z2819,Z2819⟩⟩,⟨⟨(R u1 Z414 1),Z4476,Z7834,(R u1 Z414 1)⟩,⟨Z1411,Z5764,Z1411,Z1411⟩,⟨(R u43 Z2223 43),(R Z6838 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3041 107),(R (R Z7319 u16 16) u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4694 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u87 Z1616 87),(R Z5871 u126 126),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6926 u16 16) u70 70),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3324,Z7414,Z3324,Z3324⟩⟩,⟨⟨(R Z1038 u88 88),Z5317,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1853,(R Z6346 u64 64),Z1853,Z1853⟩,⟨(R Z2654 u60 60),(R Z7004 u70 70),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3619,(R Z7569 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z4214,Z7710,(R u12 (R u8 Z152 8) 12)⟩,⟨(R u93 Z1293 93),(R Z5499 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2058 8),(R Z6768 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2850,(R Z7234 u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4512,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u124 Z1457 124),Z5785,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u107 Z2240 107),Z6854,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3098 124),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z934 u90 90),(R Z4732 u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1658,(R Z6042 u70 70),Z1658,Z1658⟩,⟨(R u113 Z2516 113),(R Z6944 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3434,Z7434,Z3434,Z3434⟩⟩,⟨⟨(R u93 (R u87 Z1083 87) 93),Z5374,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z1881,(R Z6448 u64 64),Z1881,Z1881⟩,⟨Z2677,(R (R Z7033 u64 64) u70 70),Z2677,Z2677⟩,⟨Z3684,(R Z7596 u64 64),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3769,(R Z7643 u88 88),(R u65 Z21 65)⟩,⟨Z1113,Z5407,Z1113,Z1113⟩,⟨Z1962,(R Z6532 u64 64),Z1962,Z1962⟩,⟨Z2754,(R Z7144 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u8 Z251 8),Z4288,Z7760,(R u8 Z251 8)⟩,⟨(R u26 Z1324 26),Z5681,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R (R Z2101 u72 72) u112 112),Z6797,(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨(R Z2891 u88 88),Z7274,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u78 Z709 78),(R Z4604 u112 112),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u26 Z1537 26),(R Z5818 u112 112),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u109 Z2314 109),(R Z6892 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3180 u64 64),(R Z7365 u16 16),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z994,Z5268,Z994,Z994⟩,⟨Z1768,Z6190,Z1768,Z1768⟩,⟨(R u113 Z2553 113),(R Z6969 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3517,Z7477,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3825,(R Z7661 u88 88),(R u1 Z41 1)⟩,⟨(R u87 Z1186 87),Z5465,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z1993 u70 70),(R (R Z6715 u16 16) u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2785 u126 126),(R Z7183 u16 16),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u8 Z357 8),Z4344,(R Z7790 u64 64),(R u8 Z357 8)⟩,⟨Z1387,Z5704,Z1387,Z1387⟩,⟨Z2202,(R Z6824 u88 88),Z2202,Z2202⟩,⟨(R u124 Z2975 124),(R Z7299 u16 16),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z758,Z4660,Z758,Z758⟩,⟨(R u93 Z1602 93),(R Z5846 u112 112),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 Z2360 109),(R Z6913 u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3263,(R Z7392 u16 16),Z3263,Z3263⟩⟩,⟨⟨Z1017,(R Z5293 u112 112),Z1017,Z1017⟩,⟨(R u43 Z1793 43),Z6296,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2613 113),(R Z6988 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3578,(R Z7510 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R Z7682 u88 88),(R u65 Z115 65)⟩,⟨(R u8 Z1215 8),(R Z5483 u112 112),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2046,Z6739,Z2046,Z2046⟩,⟨(R u87 Z2823 87),Z7216,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z446 65),Z4492,(R Z7841 u64 64),(R u65 Z446 65)⟩,⟨(R u26 Z1415 26),(R Z5769 u112 112),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2227 107),Z6842,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z3079 124),(R Z7328 u16 16),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4702 u112 112) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1626,Z5978,Z1626,Z1626⟩,⟨(R u49 Z2495 49),(R (R Z6930 u16 16) u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3339,Z7421,Z3339,Z3339⟩⟩,⟨⟨Z1042,Z5321,Z1042,Z1042⟩,⟨Z1863,Z6364,Z1863,Z1863⟩,⟨(R u124 Z2663 124),(R Z7010 u70 70),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3635,(R Z7573 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z177,Z4228,Z7723,Z177⟩,⟨(R u26 Z1308 26),Z5505,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u8 Z2062 8),(R Z6772 u16 16),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2859,Z7238,Z2859,Z2859⟩⟩,⟨⟨(R u107 Z554 107),Z4560,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1497 93),Z5792,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u43 Z2244 43),Z6863,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3102 124),(R Z7347 u16 16),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z959 u23 23),(R Z5203 u112 112),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1667,(R (R Z6054 u70 70) u88 88),Z1667,Z1667⟩,⟨(R u113 Z2521 113),(R Z6948 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3460,Z7440,Z3460,Z3460⟩⟩,⟨⟨Z1097,Z5378,Z1097,Z1097⟩,⟨Z1886,(R Z6460 u88 88),Z1886,Z1886⟩,⟨(R u49 Z2694 49),(R Z7053 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3710,Z7603,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R Z7647 u88 88),(R u65 Z25 65)⟩,⟨Z1120,(R Z5413 u126 126),Z1120,Z1120⟩,⟨Z1967,Z6562,Z1967,Z1967⟩,⟨Z2760,Z7159,Z2760,Z2760⟩⟩,⟨⟨(R u8 Z302 8),(R Z4308 u126 126),(R Z7765 u64 64),(R u8 Z302 8)⟩,⟨(R u26 Z1329 26),Z5687,(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6806 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2921 113),Z7283,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 (R (R Z718 u70 70) u77 77) 78),Z4624,(R u78 (R (R Z718 u70 70) u77 77) 78),(R u78 (R (R Z718 u70 70) u77 77) 78)⟩,⟨(R u93 (R u78 Z1553 78) 93),(R Z5826 u126 126),(R u93 (R u78 Z1553 78) 93),(R u93 (R u78 Z1553 78) 93)⟩,⟨(R u109 Z2320 109),(R Z6899 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3211,(R Z7371 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z999,Z5273,Z999,Z999⟩,⟨Z1772,Z6216,Z1772,Z1772⟩,⟨(R u113 Z2557 113),(R (R Z6973 u70 70) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3525,(R Z7485 u64 64),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R Z7669 u88 88),(R u1 Z45 1)⟩,⟨(R u87 Z1190 87),Z5469,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2017,(R Z6720 u70 70),Z2017,Z2017⟩,⟨Z2801,Z7189,Z2801,Z2801⟩⟩,⟨⟨(R u8 Z365 8),(R Z4352 u112 112),(R Z7795 u64 64),(R u8 Z365 8)⟩,⟨Z1392,Z5755,Z1392,Z1392⟩,⟨Z2206,(R (R Z6828 u64 64) u88 88),Z2206,Z2206⟩,⟨(R u43 Z3011 43),(R Z7303 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z774 u77 77),(R Z4674 u112 112),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u87 Z1607 87),(R (R Z5855 u112 112) u126 126),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6918 u16 16) u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3314 u112 112) u126 126),(R (R Z7397 u16 16) u64 64),(R (R Z3314 u112 112) u126 126),(R (R Z3314 u112 112) u126 126)⟩⟩,⟨⟨Z1024,(R Z5301 u126 126),Z1024,Z1024⟩,⟨(R u107 Z1819 107),(R Z6304 u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2626,(R Z6994 u70 70),Z2626,Z2626⟩,⟨Z3609,Z7529,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3884,(R (R Z7687 u64 64) u88 88),(R u65 Z125 65)⟩,⟨Z1219,Z5488,Z1219,Z1219⟩,⟨Z2050,(R Z6748 u16 16),Z2050,Z2050⟩,⟨(R u87 Z2833 87),Z7225,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u12 Z463 12),(R Z4496 u112 112),(R Z7845 u64 64),(R u12 Z463 12)⟩,⟨(R u12 Z1421 12),(R Z5774 u112 112),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u107 Z2232 107),Z6846,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z3089 124),(R (R Z7334 u16 16) u88 88),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z906,(R Z4708 u112 112),Z906,Z906⟩,⟨(R Z1646 u16 16),Z5990,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2508 113),(R Z6935 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3380,(R Z7425 u88 88),Z3380,Z3380⟩⟩,⟨⟨(R Z1067 u29 29),Z5326,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1869,Z6406,Z1869,Z1869⟩,⟨Z2667,(R (R Z7021 u64 64) u70 70),Z2667,Z2667⟩,⟨Z3654,Z7578,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4238,Z7728,(R Z190 u72 72)⟩,⟨(R u26 Z1312 26),Z5665,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2066,(R Z6776 u16 16),Z2066,Z2066⟩,⟨Z2867,Z7243,Z2867,Z2867⟩⟩,⟨⟨(R Z559 u76 76),(R Z4570 u112 112),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1505 93),Z5801,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6871,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u45 Z3108 45),(R (R Z7352 u16 16) u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u87 Z969 87),Z5210,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R Z1675 u88 88),(R Z6064 u70 70),(R Z1675 u88 88),(R Z1675 u88 88)⟩,⟨(R u49 Z2525 49),(R Z6955 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3465,Z7447,Z3465,Z3465⟩⟩,⟨⟨Z1101,Z5384,Z1101,Z1101⟩,⟨Z1890,(R Z6474 u88 88),Z1890,Z1890⟩,⟨(R u113 Z2714 113),(R Z7064 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3719,Z7623,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3810,(R (R Z7651 u64 64) u88 88),(R u65 Z30 65)⟩,⟨Z1139,Z5446,Z1139,Z1139⟩,⟨Z1972,(R Z6672 u64 64),Z1972,Z1972⟩,⟨Z2772,(R Z7172 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u87 Z342 87),Z4329,(R Z7775 u64 64),(R u87 Z342 87)⟩,⟨Z1361,(R Z5693 u112 112),Z1361,Z1361⟩,⟨Z2175,Z6812,Z2175,Z2175⟩,⟨(R u113 Z2934 113),Z7288,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 (R (R Z722 u70 70) u77 77) 78),Z4628,(R u78 (R (R Z722 u70 70) u77 77) 78),(R u78 (R (R Z722 u70 70) u77 77) 78)⟩,⟨Z1579,(R Z5831 u112 112),Z1579,Z1579⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6903 u70 70),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R Z3236 u64 64),(R Z7384 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1003,Z5279,Z1003,Z1003⟩,⟨Z1778,(R Z6236 u16 16),Z1778,Z1778⟩,⟨(R u49 Z2576 49),(R (R Z6977 u70 70) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3546,Z7490,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R Z7674 u88 88),(R u65 Z69 65)⟩,⟨(R u87 Z1194 87),Z5474,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2026,(R Z6725 u70 70),Z2026,Z2026⟩,⟨(R Z2813 u23 23),Z7193,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4364 u126 126),Z7823,(R (R u8 Z375 8) u16 16)⟩,⟨Z1407,Z5760,Z1407,Z1407⟩,⟨(R u43 Z2216 43),Z6834,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7308 u16 16) u88 88),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R (R (R Z828 u72 72) u76 76) u112 112),(R Z4688 u126 126),(R (R (R Z828 u72 72) u76 76) u112 112),(R (R (R Z828 u72 72) u76 76) u112 112)⟩,⟨(R u93 (R u87 Z1612 87) 93),(R Z5862 u126 126),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6922 u16 16) u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3320,(R Z7410 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z1031,(R Z5306 u112 112),Z1031,Z1031⟩,⟨Z1833,Z6314,Z1833,Z1833⟩,⟨(R Z2650 u60 60),(R Z6999 u70 70),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3615,Z7562,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4194,(R Z7696 u64 64),(R u65 Z130 65)⟩,⟨Z1254,(R Z5494 u112 112),Z1254,Z1254⟩,⟨Z2054,(R Z6764 u16 16),Z2054,Z2054⟩,⟨Z2843,(R Z7229 u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u78 Z492 78),Z4500,(R Z7851 u64 64),(R u78 Z492 78)⟩,⟨(R u12 Z1430 12),(R Z5779 u112 112),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u107 Z2236 107),Z6850,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3094 124),(R (R Z7338 u16 16) u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z930 u90 90),Z4718,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6008,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),(R Z6939 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3399,(R Z7429 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u87 Z1072 87),Z5359,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1877,Z6430,Z1877,Z1877⟩,⟨(R u124 Z2671 124),(R Z7028 u70 70),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3675,(R Z7587 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z194,Z4250,Z7735,Z194⟩,⟨(R u26 Z1316 26),(R Z5670 u126 126),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2076,(R Z6781 u88 88),Z2076,Z2076⟩,⟨Z2872,Z7248,Z2872,Z2872⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4582 u126 126),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 (R Z1515 u77 77) 93),Z5806,(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨(R u45 Z2299 45),(R Z6877 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3143 109),(R Z7356 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u87 Z981 87),Z5216,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6094 u70 70),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6960 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3491,(R Z7452 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z1105,Z5389,Z1105,Z1105⟩,⟨(R u109 Z1924 109),(R Z6486 u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2725 113),(R Z7109 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3759,(R Z7633 u88 88),Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34065 ok34065)
