import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s28407 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 89620398440472) (lf 90117) (lf 90117)) (node (lf 855771350710796430) (lf 819749694476828716) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 3959857181) (lf 882806691430170636) (lf 3959857181) (lf 3959857181)) (lf 1049465172316979368)) (node (node (lf 92918464454791) (lf 112161125400640) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104447402121) (lf 116010825875464) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893165191) (lf 8781397866791225835556) (lf 13893165191) (lf 13893165191)) (lf 134706416484532)) (node (node (lf 43432789811215) (lf 83571205439512) (lf 43432789811215) (lf 43432789811215)) (node (lf 7449436199) (lf 1071972721200316458) (lf 7449436199) (lf 7449436199)) (node (lf 5436465229) (lf 8781695107665167712298) (lf 5436465229) (lf 5436465229)) (lf 3490065)) (node (node (lf 117110136316053) (lf 102258876825628) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025331) (lf 747672310303211528) (lf 134702591025331) (lf 134702591025331)) (node (lf 8389369933) (lf 1099005860212736104) (lf 8389369933) (lf 8389369933)) (lf 3391821))) (node (node (node (lf 1597579) (lf 100066497314844) (lf 1597579) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 7527109350565335220276) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11658900736126495391788) (lf 747675610717143054) (lf 11658900736126495391788) (lf 11658900736126495391788)) (lf 8389500973)) (node (node (lf 7379454317793767399558) (lf 684626316519211024) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8560118009301034107016) (lf 1098994316951322636) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128106595131529) (lf 1044936279626416164) (lf 128106595131529) (lf 128106595131529)) (lf 1693418338862825560)) (node (node (lf 26939175854093) (lf 927825091357048856) (lf 26939175854093) (lf 26939175854093)) (node (lf 401449) (lf 1098994319501459506) (lf 401449) (lf 401449)) (node (lf 102762089264516544363790356) (lf 8560172052492199690288) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3408159)) (node (node (lf 10671546515) (lf 112158508154908) (lf 10671546515) (lf 10671546515)) (node (lf 11437512784544503480342) (lf 9002803816279254106120) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1990891) (lf 3490135))) (node (node (node (lf 10000343173) (lf 112155286855708) (lf 10000343173) (lf 10000343173)) (node (lf 3691323431) (lf 954863182198341686) (lf 3691323431) (lf 3691323431)) (node (lf 12819325087) (lf 1098956382189256718) (lf 12819325087) (lf 12819325087)) (lf 7449747505)) (node (node (lf 11476787339) (lf 7527028265980833103888) (lf 11476787339) (lf 11476787339)) (node (lf 3020251173) (lf 950352989795991572) (lf 3020251173) (lf 3020251173)) (node (lf 1679437) (lf 792724799251415078) (lf 1679437) (lf 1679437)) (lf 2056439)) (node (node (lf 9731956873) (lf 954849988058529820) (lf 9731956873) (lf 9731956873)) (node (lf 97318323159184) (lf 14160855120) (lf 97318323159184) (lf 97318323159184)) (node (lf 1728711) (lf 1044932977333436466) (lf 1728711) (lf 1728711)) (lf 3359023)) (node (node (lf 10268876937) (lf 837756396404949022) (lf 10268876937) (lf 10268876937)) (node (lf 9076653869361651826838) (lf 1044909887320621064) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15638241477) (lf 3342701))) (node (node (node (lf 11208302727) (lf 107213926957100) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128487) (lf 927851479636181056) (lf 57727649128487) (lf 57727649128487)) (node (lf 112713432342661) (lf 8560081965106489327636) (lf 112713432342661) (lf 112713432342661)) (lf 16577880243)) (node (node (lf 95117487743115) (lf 7527172381168909221904) (lf 95117487743115) (lf 95117487743115)) (node (lf 792728653582860428) (lf 116009483468836) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 112713499443340) (lf 1044926380263669798) (lf 112713499443340) (lf 112713499443340)) (lf 3350935)) (node (node (lf 1220629) (lf 954857684640038940) (lf 1220629) (lf 1220629)) (node (lf 6863008549520194945170) (lf 828740405888663560) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1007699) (lf 1071961172301447230) (lf 1007699) (lf 1007699)) (lf 3408193)) (node (node (lf 837756402512576650) (lf 810740296198815784) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911276715) (lf 738667310071709708) (lf 105015911276715) (lf 105015911276715)) (lf 16040911015) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212585271320) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10604445840) (lf 900814488306450476) (lf 10604445840) (lf 10604445840)) (node (lf 8389091357) (lf 8560172032700990390284) (lf 8389091357) (lf 8389091357)) (lf 7315742763)) (node (node (lf 110512261111943) (lf 113262784528448) (lf 110512261111943) (lf 110512261111943)) (node (lf 101716168319113) (lf 116007604420616) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120437257) (lf 828759099465662500) (lf 44535120437257) (lf 44535120437257)) (lf 2023543)) (node (node (lf 113809185431691) (lf 7822176175558769311768) (lf 113809185431691) (lf 113809185431691)) (node (lf 4228177935) (lf 950363986791481392) (lf 4228177935) (lf 4228177935)) (node (lf 5436465169) (lf 801737496064311344) (lf 5436465169) (lf 5436465169)) (lf 3293461)) (node (node (lf 954862087250813074) (lf 954865381221548060) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101716973625493) (lf 6494019600652427411464) (lf 101716973625493) (lf 101716973625493)) (lf 778271) (lf 3408207))) (node (node (node (lf 1089541) (lf 102259078152220) (lf 1089541) (lf 1089541)) (node (lf 95119098552453) (lf 918833285130879028) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738356244535) (lf 792711605111881742) (lf 35738356244535) (lf 35738356244535)) (lf 1957999)) (node (node (lf 1812045835) (lf 810727101253779472) (lf 1812045835) (lf 1812045835)) (node (lf 90068884532266470469812234) (lf 950352989393338382) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 127556839325832) (lf 855774096402137124) (lf 127556839325832) (lf 127556839325832)) (lf 8389615723)) (node (node (lf 44533509398543) (lf 900803496679899160) (lf 44533509398543) (lf 44533509398543)) (node (lf 3288703017) (lf 14161477712) (lf 3288703017) (lf 3288703017)) (node (lf 117112082825364) (lf 1044931877553176624) (lf 117112082825364) (lf 117112082825364)) (lf 3178789)) (node (node (lf 12282159239) (lf 7379454321087469649950) (lf 12282159239) (lf 12282159239)) (node (lf 101717107957911) (lf 855785093397463048) (lf 101717107957911) (lf 101717107957911)) (lf 1990819) (lf 3473755))) (node (node (node (lf 11074117765) (lf 116561319460892) (lf 11074117765) (lf 11074117765)) (node (lf 127005875314855) (lf 927841587118587958) (lf 127005875314855) (lf 127005875314855)) (node (lf 175926223028272) (lf 1071934784022609934) (lf 175926223028272) (lf 175926223028272)) (lf 7047094321)) (node (node (lf 7453250302387237781643) (lf 774698309066784784) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288703013) (lf 950363984912433172) (lf 3288703013) (lf 3288703013)) (node (lf 59928551661581) (lf 9002803832771928522790) (lf 59928551661581) (lf 59928551661581)) (lf 2023615)) (node (node (lf 97316510998665) (lf 819747494782369820) (lf 97316510998665) (lf 97316510998665)) (node (lf 92487031301390908245950482) (lf 1099005866588143720) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1630359) (lf 1098982775032021054) (lf 1630359) (lf 1630359)) (lf 3277107)) (node (node (lf 828746454143238280) (lf 918821190502973470) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107875993) (lf 1044909887589253128) (lf 101717107875993) (lf 101717107875993)) (lf 15369543845) (lf 3441009))) (node (node (node (lf 13355835527) (lf 100066497396790) (lf 13355835527) (lf 13355835527)) (node (lf 57727112224777) (lf 954875276826345536) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111747289221) (lf 855785094202769428) (lf 117111747289221) (lf 117111747289221)) (lf 8389566579)) (node (node (lf 112709673787525) (lf 954842294161932304) (lf 112709673787525) (lf 112709673787525)) (node (lf 96768634421388) (lf 950363986120392742) (lf 96768634421388) (lf 96768634421388)) (node (lf 100948774286038799349235726) (lf 1098969576329019430) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3227913)) (node (node (lf 46731190542357) (lf 98960341893148) (lf 46731190542357) (lf 46731190542357)) (node (lf 8929061901273685835922) (lf 828743704423596040) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1007643) (lf 1098986069003206724) (lf 1007643) (lf 1007643)) (lf 3522881)) (node (node (lf 1302559) (lf 837761897989619752) (lf 1302559) (lf 1302559)) (node (lf 102816351084699) (lf 747674511205515276) (lf 102816351084699) (lf 102816351084699)) (lf 1908841) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 92363473354780) (lf 1335429) (lf 1335429)) (node (lf 417827) (lf 94566322012204) (lf 417827) (lf 417827)) (node (lf 4362444829) (lf 1071933684510752780) (lf 4362444829) (lf 4362444829)) (lf 16040943787)) (node (node (lf 110511187370117) (lf 116561319460928) (lf 110511187370117) (lf 110511187370117)) (node (lf 128105521225897) (lf 950352989259120652) (lf 128105521225897) (lf 128105521225897)) (node (lf 99135164195684672269221896) (lf 792723701618835492) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 2023667)) (node (node (lf 711647915559436422) (lf 810731500105793560) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11142328850567661961230) (lf 116010288775216) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 696403) (lf 1044936280431722544) (lf 696403) (lf 696403)) (lf 3473689)) (node (node (lf 1237015) (lf 113254932676636) (lf 1237015) (lf 1237015)) (node (lf 828761849185206420) (lf 8781415865796572561416) (lf 828761849185206420) (lf 828761849185206420)) (lf 1925349) (lf 3375445))) (node (node (node (lf 4630585349) (lf 4496818204) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499013) (lf 918833288352202804) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738356211743) (lf 101164600098830) (lf 35738356211743) (lf 35738356211743)) (lf 16040943823)) (node (node (lf 2885902347) (lf 900799095143366672) (lf 2885902347) (lf 2885902347)) (node (lf 837764100167843978) (lf 950367283044712462) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5302214667) (lf 90167201890340) (lf 5302214667) (lf 5302214667)) (lf 2056379)) (node (node (lf 44533509398537) (lf 774706000279355420) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362477609) (lf 116011228069950) (lf 4362477609) (lf 4362477609)) (node (lf 974937) (lf 1044931877821808688) (lf 974937) (lf 974937)) (lf 3326245)) (node (node (lf 1261056275853262868) (lf 774706005648179230) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 135802505339063) (lf 101164197445640) (lf 135802505339063) (lf 135802505339063)) (lf 7047258149) (lf 3228003))) (node (node (node (lf 13221798021) (lf 13087244316) (lf 13221798021) (lf 13221798021)) (node (lf 1035920284480454790) (lf 927843783054721082) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663171) (lf 6567779561946705330196) (lf 1663171) (lf 1663171)) (lf 1657385142991847472)) (node (node (lf 42333143965709) (lf 819734305340571664) (lf 42333143965709) (lf 42333143965709)) (node (lf 3020201997) (lf 116008409726996) (lf 3020201997) (lf 3020201997)) (node (lf 100344827885064449117683724) (lf 1044936279760633894) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 3187075)) (node (node (lf 1204243) (lf 92367298560028) (lf 1204243) (lf 1204243)) (node (lf 133602945179827) (lf 5239505895649074839560) (lf 133602945179827) (lf 133602945179827)) (node (lf 729173) (lf 12348915792) (lf 729173) (lf 729173)) (lf 3424567)) (node (node (lf 2080595987) (lf 7822320294045380313118) (lf 2080595987) (lf 2080595987)) (node (lf 101717040758936) (lf 6493893502061884063756) (lf 101717040758936) (lf 101717040758936)) (lf 7449927719) (lf 3539313))) (node (node (node (lf 1122313) (lf 102265520652346) (lf 1122313) (lf 1122313)) (node (lf 97318121824421) (lf 116556554731584) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670170696942895236) (lf 1098959680724140052) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8389566517)) (node (node (lf 918813498284261508) (lf 810731499300290584) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228259879) (lf 950356289807319082) (lf 4228259879) (lf 4228259879)) (node (lf 131405532717255) (lf 8781442906086034505770) (lf 131405532717255) (lf 131405532717255)) (lf 3244301)) (node (node (lf 83417800140907063963435012) (lf 954862082686615580) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7852171315) (lf 828752500516749320) (lf 7852171315) (lf 7852171315)) (node (lf 1728667) (lf 1098986069003436100) (lf 1728667) (lf 1728667)) (lf 3260741)) (node (node (lf 10551960982613777367054) (lf 954855485616947240) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1126004372998078618) (lf 8560054939110678544396) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 860201) (lf 3441021)))) (node (node (node (node (lf 1335431) (lf 107213926793244) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 819754092523339828) (lf 1466531) (lf 1466531)) (node (lf 8389042221) (lf 1071933684510982156) (lf 8389042221) (lf 8389042221)) (lf 8389501035)) (node (node (lf 110512261243017) (lf 116561319788628) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123428) (lf 950367282910494732) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135754527527676485861384) (lf 801730898994544676) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16577781943)) (node (node (lf 927828394321764486) (lf 837753097870065688) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3288702993) (lf 950367285460631602) (lf 3288702993) (lf 3288702993)) (node (lf 1728659) (lf 855780691592855600) (lf 1728659) (lf 1728659)) (lf 3391773)) (node (node (lf 3691175943) (lf 954873077803057180) (lf 3691175943) (lf 3691175943)) (node (lf 1098979476296204436) (lf 792708306576998408) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1925351) (lf 3539285))) (node (node (node (lf 2483200005) (lf 109955995164700) (lf 2483200005) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 837769594571014198) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228341791) (lf 882783599538503694) (lf 4228341791) (lf 4228341791)) (lf 7449976913)) (node (node (lf 10403029131) (lf 79173158928400) (lf 10403029131) (lf 10403029131)) (node (lf 1053944578863022218) (lf 116008007073806) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15772278987) (lf 9003056033251550101540) (lf 15772278987) (lf 15772278987)) (lf 8389615725)) (node (node (lf 10035389090457605734408) (lf 86865713807388) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11879678120) (lf 116011630952516) (lf 11879678120) (lf 11879678120)) (node (lf 974919) (lf 1098975073887158320) (lf 974919) (lf 974919)) (lf 3522857)) (node (node (lf 10268893333) (lf 6863008537417445982238) (lf 10268893333) (lf 10268893333)) (node (lf 7010591510958326464662) (lf 855758703239348232) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7852564549) (lf 3359083))) (node (node (node (lf 2617319431) (lf 954870333990141982) (lf 2617319431) (lf 2617319431)) (node (lf 26940786663461) (lf 918836586887086138) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681115941660810297348) (lf 738671709997269012) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8255332403)) (node (node (lf 81000833945388945089052676) (lf 918813493921579024) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 950352990869733412) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 855775195913764902) (lf 112713566560397) (lf 112713566560397)) (lf 3260675)) (node (node (lf 12013707411) (lf 94562295316508) (lf 12013707411) (lf 12013707411)) (node (lf 102816619585683) (lf 8559919828922833928200) (lf 102816619585683) (lf 102816619585683)) (node (lf 729113) (lf 1099005864776204392) (lf 729113) (lf 729113)) (lf 3309885)) (node (node (lf 10671579275) (lf 927828392979054622) (lf 10671579275) (lf 10671579275)) (node (lf 4228341803) (lf 8781289767206029213708) (lf 4228341803) (lf 4228341803)) (lf 15638257863) (lf 3252619))) (node (node (node (lf 40133852274697) (lf 107214866972730) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716705222823) (lf 950337595827666952) (lf 101716705222823) (lf 101716705222823)) (node (lf 13893181639) (lf 6494001601647080685604) (lf 13893181639) (lf 13893181639)) (lf 134706483601589)) (node (node (lf 918828891648401540) (lf 900803493189877784) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449600049) (lf 950367284923760682) (lf 7449600049) (lf 7449600049)) (node (lf 130855776895174) (lf 93465736773674) (lf 130855776895174) (lf 130855776895174)) (lf 3375377)) (node (node (lf 117108257235091) (lf 900819985864507420) (lf 117108257235091) (lf 117108257235091)) (node (lf 7852171285) (lf 8781388844198808289288) (lf 7852171285) (lf 7852171285)) (node (lf 137453047988378) (lf 130849266565200) (lf 137453047988378) (lf 137453047988378)) (lf 3424585)) (node (node (lf 12819095707) (lf 900812292772921384) (lf 12819095707) (lf 12819095707)) (node (lf 4362559541) (lf 792710507479302156) (lf 4362559541) (lf 4362559541)) (lf 128108474212521) (lf 107212047613968))))) (node (node (node (node (node (lf 90119) (lf 107212584484888) (lf 90119) (lf 90119)) (node (lf 1302681) (lf 819749698503360556) (lf 1302681) (lf 1302681)) (node (lf 8389091381) (lf 101164465651724) (lf 8389091381) (lf 8389091381)) (lf 128108541313192)) (node (node (lf 110510650499207) (lf 112155286855744) (lf 110510650499207) (lf 110510650499207)) (node (lf 101716705222821) (lf 101164197339144) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486430125394151096454) (lf 6494019616045590200356) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1103514964915290292)) (node (node (lf 5301739535) (lf 711652308303462424) (lf 5301739535) (lf 5301739535)) (node (lf 4228210703) (lf 1098994318964588586) (lf 4228210703) (lf 4228210703)) (node (lf 44535523155985) (lf 9003056036550084984874) (lf 44535523155985) (lf 44535523155985)) (lf 3522833)) (node (node (lf 117110136283269) (lf 900822184887795740) (lf 117110136283269) (lf 117110136283269)) (node (lf 99517816152213) (lf 8560036922513145774088) (lf 99517816152213) (lf 99517816152213)) (node (lf 6241755165) (lf 9003083092232709718120) (lf 6241755165) (lf 6241755165)) (lf 3440973))) (node (node (node (lf 1335443) (lf 107214597963804) (lf 1335443) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 7822257255745224917044) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11658900732827557789724) (lf 6494019603950962294798) (lf 11658900732827557789724) (lf 11658900732827557789724)) (lf 7315497005)) (node (node (lf 7379454317793767399556) (lf 711647907975233552) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1400875) (lf 950340894765252622) (lf 1400875) (lf 1400875)) (node (lf 127556839325892) (lf 101166076493860) (lf 127556839325892) (lf 127556839325892)) (lf 206716105719896)) (node (node (lf 44531361898509) (lf 954846689523925016) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362477585) (lf 116011228921918) (lf 4362477585) (lf 4362477585)) (node (lf 102762974726248130400632852) (lf 882802291236175920) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3440927)) (node (node (lf 12282159251) (lf 113258019799068) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730988573316399126) (lf 828760197098258440) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1925315) (lf 3359067))) (node (node (node (lf 11074084997) (lf 112163272884252) (lf 11074084997) (lf 11074084997)) (node (lf 3691307015) (lf 100063880151094) (lf 3691307015) (lf 3691307015)) (node (lf 12819292319) (lf 1044913186124136462) (lf 12819292319) (lf 12819292319)) (lf 7315726417)) (node (node (lf 13624270987) (lf 7822176171160722800656) (lf 13624270987) (lf 13624270987)) (node (lf 3020251149) (lf 950356288330924052) (lf 3020251149) (lf 3020251149)) (node (lf 59928820162629) (lf 8560081975002093977638) (lf 59928820162629) (lf 59928820162629)) (lf 2056431)) (node (node (lf 97316511015049) (lf 86869740339228) (lf 97316511015049) (lf 97316511015049)) (node (lf 1466419) (lf 130856044576848) (lf 1466419) (lf 1466419)) (node (lf 2023635) (lf 1098976173398786098) (lf 2023635) (lf 2023635)) (lf 3457327)) (node (node (lf 12416393365) (lf 7822257243650597011486) (lf 12416393365) (lf 12416393365)) (node (lf 9076653868811560468630) (lf 74774039101448) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15638241445) (lf 3285391))) (node (node (node (lf 13355786375) (lf 94568939749420) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241161) (lf 954873077803057216) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377215173) (lf 792714905525813268) (lf 125908377215173) (lf 125908377215173)) (lf 16846315699)) (node (node (lf 112709673787531) (lf 7600959357463881646096) (lf 112709673787531) (lf 112709673787531)) (node (lf 96768634470564) (lf 950352991003951142) (lf 96768634470564) (lf 96768634470564)) (node (lf 13758922892) (lf 8781695105466144456742) (lf 13758922892) (lf 13758922892)) (lf 3514795)) (node (node (lf 15944596496403) (lf 94566321848348) (lf 15944596496403) (lf 15944596496403)) (node (lf 8929061901273753084066) (lf 639585919246123016) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 679963) (lf 1098982770468323390) (lf 679963) (lf 679963)) (lf 3440961)) (node (node (lf 1946378253) (lf 819747495453573160) (lf 1946378253) (lf 1946378253)) (node (lf 105015911276699) (lf 8560027917512914272268) (lf 105015911276699) (lf 105015911276699)) (lf 16577781927) (lf 3473785)))) (node (node (node (node (lf 1106053) (lf 107212987154460) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 918828887084367916) (lf 303139) (lf 303139)) (node (lf 4362510381) (lf 882782500026875916) (lf 4362510381) (lf 4362510381)) (lf 109412288176133265261412394)) (node (node (lf 92918464454789) (lf 116553870213155) (lf 92918464454789) (lf 92918464454789)) (node (lf 128105521160357) (lf 1098994316682887176) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259970569) (lf 7231916400593078714404) (lf 57729259970569) (lf 57729259970569)) (lf 974963)) (node (node (lf 113809185431687) (lf 756688308603781144) (lf 113809185431687) (lf 113809185431687)) (node (lf 7449600039) (lf 950367285326413872) (lf 7449600039) (lf 7449600039)) (node (lf 5436448841) (lf 801737497943359536) (lf 5436448841) (lf 5436448841)) (lf 3375385)) (node (node (lf 7822230218758660702340) (lf 102262903357468) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702591025317) (lf 828755799051681800) (lf 134702591025317) (lf 134702591025317)) (lf 942147) (lf 3440975))) (node (node (node (lf 872488965) (lf 107214866432028) (lf 872488965) (lf 872488965)) (node (lf 125905692598437) (lf 927840484519837748) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592315) (lf 792711606990929934) (lf 4362592315) (lf 4362592315)) (lf 909419)) (node (node (lf 2885787659) (lf 819734300642738192) (lf 2885787659) (lf 2885787659)) (node (lf 102815948431499) (lf 950356287928270862) (lf 102815948431499) (lf 102815948431499)) (node (lf 127556839309448) (lf 9002866882067200196644) (lf 127556839309448) (lf 127556839309448)) (lf 8389615675)) (node (node (lf 26939175837705) (lf 927825094444171288) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362477613) (lf 127557510299752) (lf 4362477613) (lf 4362477613)) (node (lf 134154714497172) (lf 96764271657008) (lf 134154714497172) (lf 134154714497172)) (lf 3227941)) (node (node (lf 1253401) (lf 7822176178857304195102) (lf 1253401) (lf 1253401)) (node (lf 135802102669491) (lf 882806691161735176) (lf 135802102669491) (lf 135802102669491)) (lf 8929278100447367282850) (lf 3318163))) (node (node (node (lf 13221601413) (lf 8321785884) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298439) (lf 954863184882860086) (lf 127005875298439) (lf 127005875298439)) (node (lf 565315) (lf 1098956382189486094) (lf 565315) (lf 565315)) (lf 1657385143260479568)) (node (node (lf 1155085) (lf 810727102059282448) (lf 1155085) (lf 1155085)) (node (lf 3288702989) (lf 950367283447365652) (lf 3288702989) (lf 3288702989)) (node (lf 59929625468941) (lf 801732000385220646) (lf 59929625468941) (lf 59929625468941)) (lf 1958079)) (node (node (lf 11879456909) (lf 837761893560287260) (lf 11879456909) (lf 11879456909)) (node (lf 92487031319405306755432466) (lf 130856044576876) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2023575) (lf 107764488208452) (lf 2023575) (lf 2023575)) (lf 3309875)) (node (node (lf 1269787) (lf 927828389891932190) (lf 1269787) (lf 1269787)) (node (lf 101716973658265) (lf 8781695088973470040072) (lf 101716973658265) (lf 101716973658265)) (lf 1099005867796758692) (lf 3457393))) (node (node (node (lf 11208417415) (lf 107214598045750) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128457) (lf 112158508154944) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670172896167502018) (lf 1098979474081218580) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7852679253)) (node (node (lf 112711552868493) (lf 711652306021744664) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288686631) (lf 950367284655325222) (lf 3288686631) (lf 3288686631)) (node (lf 100949364644900102929465358) (lf 792726998274670634) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3293449)) (node (node (lf 46730922074117) (lf 900818886352863260) (lf 46730922074117) (lf 46730922074117)) (node (lf 1482805) (lf 666607517010395144) (lf 1482805) (lf 1482805)) (node (lf 104576584825608356753915930) (lf 1044942872938086468) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3547567)) (node (node (lf 10551960965571011592206) (lf 900812289283194920) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 138001260109995) (lf 6494019602851450667020) (lf 138001260109995) (lf 138001260109995)) (lf 860263) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 94560953065500) (lf 1597573) (lf 1597573)) (node (lf 1351843) (lf 7822320301741961707564) (lf 1351843) (lf 1351843)) (node (lf 8389140525) (lf 1044912086612508684) (lf 8389140525) (lf 8389140525)) (lf 16846250155)) (node (node (lf 110512261111941) (lf 10939760704) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104984289417) (lf 950356287794053132) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754491495030974873608) (lf 8781442902787499622436) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 16577880247)) (node (node (lf 7600770206283894702214) (lf 810731504132325400) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11142328850567661928462) (lf 1071972721602969648) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 1745107) (lf 101166881800240) (lf 1745107) (lf 1745107)) (lf 3490073)) (node (node (lf 2080579607) (lf 116553870213148) (lf 2080579607) (lf 2080579607)) (node (lf 1098979476296319140) (lf 6567833598545164107784) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1990885) (lf 3391829))) (node (node (node (lf 1409392645) (lf 13086752796) (lf 1409392645) (lf 1409392645)) (node (lf 125906229502117) (lf 927840487606960180) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592287) (lf 1071957875914293262) (lf 4362592287) (lf 4362592287)) (lf 16040911055)) (node (node (lf 5033517067) (lf 918813493921284112) (lf 5033517067) (lf 5033517067)) (node (lf 1053944578930204834) (lf 78070896263182) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 13893214411) (lf 1071946878650286116) (lf 13893214411) (lf 13893214411)) (lf 16846315707)) (node (node (lf 10035244958226898321416) (lf 810734797835190300) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3288670225) (lf 1044951124778221630) (lf 3288670225) (lf 3288670225)) (node (lf 729111) (lf 8781695110963702595632) (lf 729111) (lf 729111)) (lf 3162407)) (node (node (lf 10330573011789929414664) (lf 810734798640676894) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101717107859607) (lf 1071957875511640072) (lf 101717107859607) (lf 101717107859607)) (lf 7852630117) (lf 3260771))) (node (node (node (lf 7231862348606289805445) (lf 89620801388574) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486322021408760414342) (lf 954865381221597242) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613893) (lf 828752501322055700) (lf 1613893) (lf 1613893)) (lf 1657384043480219696)) (node (node (lf 42334217707533) (lf 837748699823554576) (lf 42334217707533) (lf 42334217707533)) (node (lf 7315234853) (lf 1071972719723921428) (lf 7315234853) (lf 7315234853)) (node (lf 100344827939109294114947084) (lf 101166210711590) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 3195139)) (node (node (lf 3422724115) (lf 810742494416699420) (lf 3422724115) (lf 3422724115)) (node (lf 102816485367955) (lf 6493884492663606050824) (lf 102816485367955) (lf 102816485367955)) (node (lf 5973385241) (lf 130854232637520) (lf 5973385241) (lf 5973385241)) (lf 3178813)) (node (node (lf 2080595979) (lf 900806795214782494) (lf 2080595979) (lf 2080595979)) (node (lf 101716906541208) (lf 639588118269378572) (lf 101716906541208) (lf 101716906541208)) (lf 6912794663) (lf 3178869))) (node (node (node (lf 40133852209159) (lf 102259078201402) (lf 40133852209159) (lf 40133852209159)) (node (lf 101716168335525) (lf 7600977402648716738632) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670172895966150788) (lf 9003056024455457079316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7852433461)) (node (node (lf 7527046280383705464964) (lf 819738698689249304) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288653839) (lf 950357389318963242) (lf 3288653839) (lf 3288653839)) (node (lf 113813078204559) (lf 101166479147050) (lf 113813078204559) (lf 113813078204559)) (lf 3260685)) (node (node (lf 83418980840614172431630340) (lf 98964368424988) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987412501) (lf 738665111048454152) (lf 64324987412501) (lf 64324987412501)) (node (lf 2056395) (lf 127550597431376) (lf 2056395) (lf 2056395)) (lf 3293509)) (node (node (lf 86441664369572064459407374) (lf 92367298756648) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1126004372998013082) (lf 765688909715030028) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 7047028777) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 98959536447516) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 7822239241346715402292) (lf 1351717) (lf 1351717)) (node (lf 8389042205) (lf 666610817424326670) (lf 8389042205) (lf 8389042205)) (lf 7315742797)) (node (node (lf 6198790635083801870468) (lf 684626310076760080) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560081976655523119240) (lf 116007872626700) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595147973) (lf 801730900873592868) (lf 128106595147973) (lf 128106595147973)) (lf 1693418338862825560)) (node (node (lf 927828394254614662) (lf 837753101896597528) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 401453) (lf 116010422763570) (lf 401453) (lf 401453)) (node (lf 1744981) (lf 8781505959779352690736) (lf 1744981) (lf 1744981)) (lf 3440925)) (node (node (lf 10268893331) (lf 109959484866588) (lf 10268893331) (lf 10268893331)) (node (lf 1499191) (lf 8560081958509419560968) (lf 1499191) (lf 1499191)) (lf 1990887) (lf 3359063))) (node (node (node (lf 4630683653) (lf 109964249595932) (lf 4630683653) (lf 4630683653)) (node (lf 8412526037914533249156) (lf 900819985864589366) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228309023) (lf 1044913185855504398) (lf 4228309023) (lf 4228309023)) (lf 7449976881)) (node (node (lf 11476770955) (lf 711647910256951312) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 1098994317085540366) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 1071946878650515492) (lf 13893197963) (lf 13893197963)) (lf 8389566573)) (node (node (lf 79724190736521) (lf 900806791724777500) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318323159184) (lf 1098994320709419076) (lf 97318323159184) (lf 97318323159184)) (node (lf 581655) (lf 101167015788594) (lf 581655) (lf 581655)) (lf 3162411)) (node (node (lf 101715094462613) (lf 819741997895434270) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925158) (lf 882780299124572168) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7852564517) (lf 3178861))) (node (node (node (lf 2617368583) (lf 107212987924510) (lf 2617368583) (lf 2617368583)) (node (lf 22542605918217) (lf 927843786141843514) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943859833552900) (lf 9002749779680795328532) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16577896691)) (node (node (lf 81000834017453136398098442) (lf 927820693310537744) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 97318390292621) (lf 950356289404665892) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758972100) (lf 882796793678037030) (lf 13758972100) (lf 13758972100)) (lf 3285391)) (node (node (lf 12013723795) (lf 900814488306286620) (lf 12013723795) (lf 12013723795)) (node (lf 133603213631667) (lf 630578721870413832) (lf 133603213631667) (lf 133603213631667)) (node (lf 761931) (lf 130854232637548) (lf 761931) (lf 761931)) (lf 3326269)) (node (node (lf 12550660251) (lf 954849990743326750) (lf 12550660251) (lf 12550660251)) (node (lf 8254906427) (lf 8559955859918876213260) (lf 8254906427) (lf 8254906427)) (lf 15638257831) (lf 3375481))) (node (node (node (lf 40134926016521) (lf 109962102112320) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318121824393) (lf 950340894362599432) (lf 97318121824393) (lf 97318121824393)) (node (lf 15503794375) (lf 828753601907441700) (lf 15503794375) (lf 15503794375)) (lf 134705544077493)) (node (node (lf 1171471) (lf 918817891967795224) (lf 1171471) (lf 1171471)) (node (lf 7449485327) (lf 116009885892650) (lf 7449485327) (lf 7449485327)) (node (lf 113813011087502) (lf 1071950177185169450) (lf 113813011087502) (lf 113813011087502)) (lf 3408145)) (node (node (lf 117110136283283) (lf 918834384642424860) (lf 117110136283283) (lf 117110136283283)) (node (lf 64324987297813) (lf 6272640657369000624136) (lf 64324987297813) (lf 64324987297813)) (node (lf 6241820749) (lf 134148204101712) (lf 6241820749) (lf 6241820749)) (lf 3457353)) (node (node (lf 10671546511) (lf 918826691282436136) (lf 10671546511) (lf 10671546511)) (node (lf 4362559533) (lf 8781442889593360089100) (lf 4362559533) (lf 4362559533)) (lf 128108541542600) (lf 89619861864464))))) (node (node (node (node (node (lf 548871) (lf 89620398735384) (lf 548871) (lf 548871)) (node (lf 1302673) (lf 837764092986343468) (lf 1302673) (lf 1302673)) (node (lf 3959791645) (lf 101164465881100) (lf 3959791645) (lf 3959791645)) (lf 128108407095464)) (node (node (lf 92919001325703) (lf 112163272884288) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318121808009) (lf 950367282642059272) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646665) (lf 765702101975515172) (lf 1646665) (lf 1646665)) (lf 1103514964915290292)) (node (node (lf 2080497671) (lf 711652312329994264) (lf 2080497671) (lf 2080497671)) (node (lf 7449600043) (lf 950357389721616432) (lf 7449600043) (lf 7449600043)) (node (lf 5436465225) (lf 1071950177185398826) (lf 5436465225) (lf 5436465225)) (lf 3178773)) (node (node (lf 810731505810817156) (lf 918836583665713180) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702322573477) (lf 747672312182259720) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389369885) (lf 1099009158747635820) (lf 8389369885) (lf 8389369885)) (lf 3490125))) (node (node (node (lf 1597587) (lf 102258473984028) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 837768495059386420) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11658900736126092673052) (lf 765690007347609614) (lf 11658900736126092673052) (lf 11658900736126092673052)) (lf 68726792233005)) (node (node (lf 1138699) (lf 756683904920027152) (lf 1138699) (lf 1138699)) (node (lf 3959791659) (lf 950349690858405902) (lf 3959791659) (lf 3959791659)) (node (lf 110514207752328) (lf 1071957877390688292) (lf 110514207752328) (lf 110514207752328)) (lf 206715971502168)) (node (node (lf 26939175854089) (lf 83571205734424) (lf 26939175854089) (lf 26939175854089)) (node (lf 532529) (lf 116011631575108) (lf 532529) (lf 532529)) (node (lf 134704470204565) (lf 8781532981377116962864) (lf 134704470204565) (lf 134704470204565)) (lf 3473695)) (node (node (lf 10671546503) (lf 116556554731548) (lf 10671546503) (lf 10671546503)) (node (lf 105015777091763) (lf 801715505831755784) (lf 105015777091763) (lf 105015777091763)) (lf 1925283) (lf 3391835))) (node (node (node (lf 13221568645) (lf 113262784528412) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 900819989354315830) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 105015844192414) (lf 8781695092272004923406) (lf 105015844192414) (lf 105015844192414)) (lf 7315726385)) (node (node (lf 11476885643) (lf 756683910557270032) (lf 11476885643) (lf 11476885643)) (node (lf 7315234859) (lf 950357387842568212) (lf 7315234859) (lf 7315234859)) (node (lf 44535388872717) (lf 792724801130463270) (lf 44535388872717) (lf 44535388872717)) (lf 2056383)) (node (node (lf 11879456911) (lf 774711497837576220) (lf 11879456911) (lf 11879456911)) (node (lf 92484965266054652776169490) (lf 134154579509328) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1728663) (lf 104465953325118) (lf 1728663) (lf 1728663)) (lf 3162419)) (node (node (lf 101715094446217) (lf 837756400431480862) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107974313) (lf 1071931485487497224) (lf 101717107974313) (lf 101717107974313)) (lf 16443547845) (lf 3375473))) (node (node (node (lf 10134610055) (lf 98966985769012) (lf 10134610055) (lf 10134610055)) (node (lf 26940786647049) (lf 109959484866624) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111478853765) (lf 801722102901522452) (lf 117111478853765) (lf 117111478853765)) (lf 9224480056519836713138)) (node (node (lf 112711552835723) (lf 7822320286348798918672) (lf 112711552835723) (lf 112711552835723)) (node (lf 96768634470540) (lf 950357389050527782) (lf 96768634470540) (lf 96768634470540)) (node (lf 1695823) (lf 9003056034351061729318) (lf 1695823) (lf 1695823)) (lf 3547567)) (node (node (lf 15944596496389) (lf 819754091852234780) (lf 15944596496389) (lf 15944596496389)) (node (lf 8929043885775664726162) (lf 639585921125171208) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1007691) (lf 1044939574403203134) (lf 1007691) (lf 1007691)) (lf 3473729)) (node (node (lf 1946329101) (lf 819747499480105000) (lf 1946329101) (lf 1946329101)) (node (lf 105015911211163) (lf 738667311950757900) (lf 105015911211163) (lf 105015911211163)) (lf 15503777959) (lf 3506553)))) (node (node (node (node (lf 1138821) (lf 92361661374492) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 927836086473326636) (lf 319523) (lf 319523)) (node (lf 4362510365) (lf 1044912086343876620) (lf 4362510365) (lf 4362510365)) (lf 16846282987)) (node (node (lf 110510650499205) (lf 116559171977280) (lf 110510650499205) (lf 110510650499205)) (node (lf 128104447385737) (lf 950340894631034892) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874249) (lf 792723699739787300) (lf 57729796874249) (lf 57729796874249)) (lf 974951)) (node (node (lf 113810124955787) (lf 774702703086764056) (lf 113810124955787) (lf 113810124955787)) (node (lf 7449403407) (lf 116010288545840) (lf 7449403407) (lf 7449403407)) (node (lf 5436448785) (lf 855785096081817648) (lf 5436448785) (lf 5436448785)) (lf 3408153)) (node (node (lf 954862087049461892) (lf 109955995140124) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702591025301) (lf 765686708812726280) (lf 134702591025301) (lf 134702591025301)) (lf 106994141370981130044981282) (lf 3457359))) (node (node (node (lf 1409359877) (lf 4295254044) (lf 1409359877) (lf 1409359877)) (node (lf 99517145063557) (lf 954862082686713908) (lf 99517145063557) (lf 99517145063557)) (node (lf 35738356244511) (lf 8781442890692871716878) (lf 35738356244511) (lf 35738356244511)) (lf 909415)) (node (node (lf 5033271307) (lf 837748699420655632) (lf 5033271307) (lf 5033271307)) (node (lf 129205167038635) (lf 116010825924622) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663051) (lf 882795694166409252) (lf 1663051) (lf 1663051)) (lf 2056435)) (node (node (lf 44531361882121) (lf 954846692208443416) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288702993) (lf 14161477740) (lf 3288702993) (lf 3288702993)) (node (lf 1098995421161226388) (lf 1071953475720052784) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3260709)) (node (node (lf 1261021641035644936) (lf 756691607138664478) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105015777091751) (lf 101164197216264) (lf 105015777091751) (lf 105015777091751)) (lf 1876069) (lf 3514795))) (node (node (node (lf 11074183301) (lf 10939760668) (lf 11074183301) (lf 11074183301)) (node (lf 819747502366670982) (lf 900822184887844922) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1614019) (lf 9003083042754686468110) (lf 1614019) (lf 1614019)) (lf 1657385143260479536)) (node (node (lf 15944059559947) (lf 810727106085814288) (lf 15944059559947) (lf 15944059559947)) (node (lf 7315267629) (lf 116008409497620) (lf 7315267629) (lf 7315267629)) (node (lf 100344827939109294114947140) (lf 855785095410728998) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 137455464202430)) (node (node (lf 11879456905) (lf 92363272028188) (lf 11879456905) (lf 11879456905)) (node (lf 102816619602099) (lf 134154579509356) (lf 102816619602099) (lf 102816619602099)) (node (lf 135254024700054) (lf 107764488437828) (lf 135254024700054) (lf 135254024700054)) (lf 3326259)) (node (node (lf 2080612379) (lf 954849988058808350) (lf 2080612379) (lf 2080612379)) (node (lf 101717040857256) (lf 9003056017858387312648) (lf 101717040857256) (lf 101717040857256)) (lf 1892455) (lf 3482023))) (node (node (node (lf 13356032135) (lf 107214598537270) (lf 13356032135) (lf 13356032135)) (node (lf 10920940892388331929608) (lf 954876376337989696) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 7822338331541218279556) (lf 855765298430066708) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8389566565)) (node (node (lf 112711552835717) (lf 756688302966538264) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288686607) (lf 116009617686566) (lf 3288686607) (lf 3288686607)) (node (lf 100949364644900102929432590) (lf 8560081977201117233194) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3391755)) (node (node (lf 46732801155093) (lf 918833285130780700) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187621) (lf 6125057697579801018376) (lf 3557187621) (lf 3557187621)) (node (lf 1728715) (lf 9003056050843736145988) (lf 1728715) (lf 1728715)) (lf 3178821)) (node (node (lf 10551960982613777399830) (lf 918826688061112360) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 855786745484361882) (lf 828755799320117260) (lf 855786745484361882) (lf 855786745484361882)) (lf 860261) (lf 3391869)))) (node (node (node (node (lf 1138823) (lf 94568939094044) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 7822338316140471222316) (lf 1368227) (lf 1368227)) (node (lf 8389140509) (lf 8781695091172493295628) (lf 8389140509) (lf 8389140509)) (lf 15772246187)) (node (node (lf 110511187435657) (lf 13087244352) (lf 110511187435657) (lf 110511187435657)) (node (lf 128105521160329) (lf 950357387305697292) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527523827993837576) (lf 9002803831672416895012) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 2023655)) (node (node (lf 927820697673220230) (lf 819738699360550936) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1450033) (lf 1098994319367241776) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 1071957878195994672) (lf 1728707) (lf 1728707)) (lf 3522841)) (node (node (lf 3691192343) (lf 8322023452) (lf 3691192343) (lf 3691192343)) (node (lf 1098979476296319124) (lf 828759097586614280) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1876163) (lf 3424597))) (node (node (node (lf 2483134469) (lf 109955994902556) (lf 2483134469) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 954862085371232308) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228341815) (lf 855761999895183374) (lf 4228341815) (lf 4228341815)) (lf 131407344877774)) (node (node (lf 80396297311661228071944203) (lf 927820693310242832) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1053936882281627786) (lf 116008006844430) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772262603) (lf 1044925280752042020) (lf 15772262603) (lf 15772262603)) (lf 16846250171)) (node (node (lf 10035389090457605750796) (lf 819741997224149020) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4362477585) (lf 1098994320306765886) (lf 4362477585) (lf 4362477585)) (node (lf 680007) (lf 9003056039848619868208) (lf 680007) (lf 680007)) (lf 3309863)) (node (node (lf 1261056275853262856) (lf 7822230222052832739358) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 135802102669479) (lf 1098979473275912200) (lf 135802102669479) (lf 135802102669479)) (lf 7315693637) (lf 3309923))) (node (node (node (lf 1105927) (lf 107212987432990) (lf 1105927) (lf 1105927)) (node (lf 1035927981061849222) (lf 102262903406650) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 46734412161093) (lf 738671708118220820) (lf 46734412161093) (lf 46734412161093)) (lf 1990771)) (node (node (lf 42334217805837) (lf 837748703850086416) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403915789) (lf 1098994317488193556) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939107644646129676) (lf 1071957877524906022) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 3227907)) (node (node (lf 10134659219) (lf 819749693805658140) (lf 10134659219) (lf 10134659219)) (node (lf 133603213615283) (lf 828739306377019400) (lf 133603213615283) (lf 133603213615283)) (node (lf 729161) (lf 134152767570000) (lf 729161) (lf 729161)) (lf 3244349)) (node (node (lf 3959676955) (lf 918821193724297246) (lf 3959676955) (lf 3959676955)) (node (lf 1531963) (lf 8559928838321111941132) (lf 1531963) (lf 1531963)) (lf 16040927463) (lf 3277173))) (node (node (node (lf 40133852209157) (lf 107214866481210) (lf 40133852209157) (lf 40133852209157)) (node (lf 92919941079177) (lf 7822338331533634011208) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 1071938082557493268) (lf 1630279) (lf 1630279)) (lf 68727329300565)) (node (node (lf 918828891648401546) (lf 837753097467166744) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449485351) (lf 116010826154026) (lf 7449485351) (lf 7449485351)) (node (lf 131405532717199) (lf 855777393057972266) (lf 131405532717199) (lf 131405532717199)) (lf 3293453)) (node (node (lf 83418980840616371454885892) (lf 837769590141796380) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3557072917) (lf 8560027915313891016712) (lf 3557072917) (lf 3557072917)) (node (lf 1663131) (lf 1071984262045827152) (lf 1663131) (lf 1663131)) (lf 3342661)) (node (node (lf 10671579287) (lf 7600959370658021179432) (lf 10671579287) (lf 10671579287)) (node (lf 1126002723126591642) (lf 7010555458514021908492) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 7047028777) (lf 89619861569552)))) (node (node (node (node (lf 1204363) (lf 98966985670684) (lf 1204363) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 819754096549871668) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8388976669) (lf 738668411462385678) (lf 8388976669) (lf 8388976669)) (lf 8389501029)) (node (node (lf 7379382255801213173892) (lf 684626312492679184) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118005452542083208) (lf 116007872856076) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 110514274869385) (lf 9002812838871671652388) (lf 110514274869385) (lf 110514274869385)) (lf 206716105818216)) (node (node (lf 1187857) (lf 900803493190172696) (lf 1187857) (lf 1187857)) (node (lf 4362477609) (lf 1044951123972915250) (lf 4362477609) (lf 4362477609)) (node (lf 64327135043605) (lf 9002866888664269963312) (lf 64327135043605) (lf 64327135043605)) (lf 3522845)) (node (node (lf 10268893319) (lf 927853678659469340) (lf 10268893319) (lf 10268893319)) (node (lf 11437512784544503578646) (lf 792708308456046600) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1892547) (lf 3408215))) (node (node (node (lf 4630814725) (lf 112155286593564) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 918834384642506806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 105015911309471) (lf 78072573984782) (lf 105015911309471) (lf 105015911309471)) (lf 7449944145)) (node (node (lf 13624254603) (lf 711647914283483152) (lf 13624254603) (lf 13624254603)) (node (lf 3288703019) (lf 950349691261059092) (lf 3288703019) (lf 3288703019)) (node (lf 15772246155) (lf 1098968476817391652) (lf 15772246155) (lf 15772246155)) (lf 8389501021)) (node (node (lf 9731956877) (lf 918821190502694940) (lf 9731956877) (lf 9731956877)) (node (lf 11879678096) (lf 127557509644368) (lf 11879678096) (lf 11879678096)) (node (lf 974871) (lf 1098979476094484530) (lf 974871) (lf 974871)) (lf 3244331)) (node (node (lf 10268893321) (lf 7822239229252087496734) (lf 10268893321) (lf 10268893321)) (node (lf 9076653869361651925142) (lf 882780301003620360) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6778560549) (lf 3244397))) (node (node (node (lf 9597689991) (lf 92369916002344) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241189) (lf 954865383906115642) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747322053) (lf 828759098391920660) (lf 117111747322053) (lf 117111747322053)) (lf 16846332147)) (node (node (lf 81000834017453136196747268) (lf 954842291477413904) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 95119232770189) (lf 116010826104868) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713499443340) (lf 91266713518118) (lf 112713499443340) (lf 112713499443340)) (lf 3293443)) (node (node (lf 12013756563) (lf 918828887084204060) (lf 12013756563) (lf 12013756563)) (node (lf 133602945163411) (lf 8781280757807751200776) (lf 133602945163411) (lf 133602945163411)) (node (lf 761883) (lf 1044939574134571070) (lf 761883) (lf 761883)) (lf 3350935)) (node (node (lf 12550627475) (lf 774711499179786280) (lf 12550627475) (lf 12550627475)) (node (lf 3959840811) (lf 6272631652368769122316) (lf 3959840811) (lf 3959840811)) (lf 16577847527) (lf 3408249))) (node (node (node (lf 40134926082057) (lf 109964249595968) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289447) (lf 950352988990685192) (lf 128104984289447) (lf 128104984289447)) (node (lf 13490512007) (lf 8560036937906308562980) (lf 13490512007) (lf 13490512007)) (lf 134706416615636)) (node (node (lf 1140973579) (lf 927825091356753944) (lf 1140973579) (lf 1140973579)) (node (lf 4228210727) (lf 1044951123436044330) (lf 4228210727) (lf 4228210727)) (node (lf 130855776895118) (lf 1098971775352045610) (lf 130855776895118) (lf 130855776895118)) (lf 3440913)) (node (node (lf 99516071190661) (lf 954863182198259740) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973740197) (lf 6494001586253917896712) (lf 101716973740197) (lf 101716973740197)) (node (lf 8389369941) (lf 1099009158747635792) (lf 8389369941) (lf 8389369941)) (lf 3490121)) (node (node (lf 12819095695) (lf 810742495222071340) (lf 12819095695) (lf 12819095695)) (node (lf 4362559517) (lf 8560090967907697573900) (lf 4362559517) (lf 4362559517)) (lf 128108541542568) (lf 107212047908880))))) (node (node (node (node (node (lf 155659) (lf 107212584779800) (lf 155659) (lf 155659)) (node (lf 1253521) (lf 837764097012875308) (lf 1253521) (lf 1253521)) (node (lf 8389091373) (lf 8560145011103226118156) (lf 8389091373) (lf 8389091373)) (lf 1925227)) (node (node (lf 110511187370119) (lf 113260637044800) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104984289445) (lf 116007604191240) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874309) (lf 765702103854563364) (lf 57729796874309) (lf 57729796874309)) (lf 134705476960436)) (node (node (lf 5301854223) (lf 756688304577249304) (lf 5301854223) (lf 5301854223)) (node (lf 7449436175) (lf 116010826203184) (lf 7449436175) (lf 7449436175)) (node (lf 44535523123217) (lf 828760199782613040) (lf 44535523123217) (lf 44535523123217)) (lf 3277077)) (node (node (lf 954846693886673028) (lf 927843783054671900) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702322573461) (lf 8781397851398063046664) (lf 134702322573461) (lf 134702322573461)) (lf 778319) (lf 3359055))) (node (node (node (lf 7158066364012550996100) (lf 102265520603164) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 900818886352961588) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564735) (lf 765690009226657806) (lf 1564735) (lf 1564735)) (lf 110016824868412175078228012)) (node (node (lf 1006739467) (lf 774698303697944592) (lf 1006739467) (lf 1006739467)) (node (lf 7181000715) (lf 950350790370050062) (lf 7181000715) (lf 7181000715)) (node (lf 1044945627757707400) (lf 1098979475154960420) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 8389615731)) (node (node (lf 44531361898505) (lf 7822320290746845429784) (lf 44531361898505) (lf 44531361898505)) (node (lf 401425) (lf 12348710992) (lf 401425) (lf 401425)) (node (lf 134154714497220) (lf 9002893910262034235440) (lf 134154714497220) (lf 134154714497220)) (lf 3522847)) (node (node (lf 12282224791) (lf 756691603112132638) (lf 12282224791) (lf 12282224791)) (node (lf 101717107957927) (lf 801715507710803976) (lf 101717107957927) (lf 101717107957927)) (lf 1990851) (lf 3440987))) (node (node (node (lf 10000375941) (lf 116559171977244) (lf 10000375941) (lf 10000375941)) (node (lf 100616656707719) (lf 918834387863830582) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362592305) (lf 9003056021156922195982) (lf 4362592305) (lf 4362592305)) (lf 7315529777)) (node (node (lf 13624500363) (lf 774698305040252944) (lf 13624500363) (lf 13624500363)) (node (lf 59926403964941) (lf 116010825973780) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162573) (lf 8781442903887011250214) (lf 59928820162573) (lf 59928820162573)) (lf 2023663)) (node (node (lf 9731940489) (lf 810740295393411100) (lf 9731940489) (lf 9731940489)) (node (lf 92487031319406406334308386) (lf 127557509677160) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 2023623) (lf 104465953554494) (lf 2023623) (lf 2023623)) (lf 3227955)) (node (node (lf 12416393353) (lf 900806791725056030) (lf 12416393353) (lf 12416393353)) (node (lf 101717107974297) (lf 1098953083654373384) (lf 101717107974297) (lf 101717107974297)) (lf 16443547813) (lf 3408241))) (node (node (node (lf 11208351879) (lf 918841538447507508) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128485) (lf 927853678659469376) (lf 57727649128485) (lf 57727649128485)) (node (lf 125908377247941) (lf 9002812830075578630164) (lf 125908377247941) (lf 125908377247941)) (lf 2007157)) (node (node (lf 95117487743109) (lf 7600977371862391160848) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119165653132) (lf 116010826121254) (lf 95119165653132) (lf 95119165653132)) (node (lf 100949364644900102929465414) (lf 1071947978162143270) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3211529)) (node (node (lf 29139004497941) (lf 837768490630152220) (lf 29139004497941) (lf 29139004497941)) (node (lf 8929061900174174208146) (lf 8781289765007005958152) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 614427) (lf 107759387934788) (lf 614427) (lf 614427)) (lf 3506497)) (node (node (lf 10478164980977407000588) (lf 837761893963087912) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 138001528610987) (lf 8560036924712169029644) (lf 138001528610987) (lf 138001528610987)) (lf 9076870068535266164902) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 92369915805724) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 954857684640202796) (lf 352291) (lf 352291)) (node (lf 8389140533) (lf 76973062357004) (lf 8389140533) (lf 8389140533)) (lf 16040943819)) (node (node (lf 92919001325701) (lf 116553870237760) (lf 92919001325701) (lf 92919001325701)) (node (lf 101716705222793) (lf 950349690724188172) (lf 101716705222793) (lf 101716705222793)) (node (lf 99135754527527676485877828) (lf 8560081973902582349860) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 974903)) (node (node (lf 113810124955783) (lf 774702707113295896) (lf 113810124955783) (lf 113810124955783)) (node (lf 7449600015) (lf 1044951123838697520) (lf 7449600015) (lf 7449600015)) (node (lf 5436416017) (lf 101166881570864) (lf 5436416017) (lf 5436416017)) (lf 3424537)) (node (node (lf 954862087250813060) (lf 112155286831132) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702322458773) (lf 765686710691774472) (lf 134702322458773) (lf 134702322458773)) (lf 1892581) (lf 3490127))) (node (node (node (lf 2483101701) (lf 10939269148) (lf 2483101701) (lf 2483101701)) (node (lf 125906229469349) (lf 98964368523316) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592311) (lf 101164599869454) (lf 4362592311) (lf 4362592311)) (lf 909391)) (node (node (lf 2885804043) (lf 79169132396560) (lf 2885804043) (lf 2885804043)) (node (lf 129204227498123) (lf 950363984509779982) (lf 129204227498123) (lf 129204227498123)) (node (lf 5302231115) (lf 1044925280483409956) (lf 5302231115) (lf 5302231115)) (lf 2056427)) (node (node (lf 44533509398541) (lf 756691601501437980) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416572945) (lf 134154580066420) (lf 35737416572945) (lf 35737416572945)) (node (lf 729159) (lf 1098975073886928944) (lf 729159) (lf 729159)) (lf 3309861)) (node (node (lf 10330573011789929414664) (lf 774706001621647390) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015777091735) (lf 1044936277747367944) (lf 105015777091735) (lf 105015777091735)) (lf 7047258181) (lf 3162467))) (node (node (node (lf 13221666949) (lf 8322048028) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981128999074) (lf 918836583665762362) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1630403) (lf 6493992585651732906004) (lf 1630403) (lf 1630403)) (lf 1657385143260282928)) (node (node (lf 24740957921293) (lf 819734301314039824) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926672416781) (lf 1044951121959649300) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344237589254090412032012) (lf 101166210482214) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 3162371)) (node (node (lf 792713258540826760) (lf 918826688060915740) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 100617462112403) (lf 134148204101727) (lf 100617462112403) (lf 100617462112403)) (node (lf 5973385289) (lf 127555697705040) (lf 5973385289) (lf 5973385289)) (lf 3359031)) (node (node (lf 3959660571) (lf 86869740617758) (lf 3959660571) (lf 3959660571)) (node (lf 101717040857240) (lf 1071931485487726600) (lf 101717040857240) (lf 101717040857240)) (lf 7047274535) (lf 3506545))) (node (node (node (lf 7305658333200028598407) (lf 102258876825635) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10920940892388331913224) (lf 113258019799104) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 8412634141899923931268) (lf 1044916484390387732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8389566549)) (node (node (lf 774698310208405636) (lf 774702701744455704) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449485355) (lf 1098994318696153126) (lf 7449485355) (lf 7449485355)) (node (lf 100949364644899552838074382) (lf 792727000153718826) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3178765)) (node (node (lf 46732801187861) (lf 927840484519739420) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187605) (lf 6493992579054663139336) (lf 3557187605) (lf 3557187605)) (node (lf 2056403) (lf 1071964470836559940) (lf 2056403) (lf 2056403)) (lf 3227973)) (node (node (lf 10551960982613777399822) (lf 927833887450071080) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1126004372998078634) (lf 765688907835981836) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 860233) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 94562496643100) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 954857687324721196) (lf 1400995) (lf 1400995)) (node (lf 3557138461) (lf 9003056020057410568204) (lf 3557138461) (lf 3557138461)) (lf 1126030764498567338)) (node (node (lf 110512261177481) (lf 113262784905294) (lf 110512261177481) (lf 110512261177481)) (node (lf 6789194545579406164104) (lf 116010825908236) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99135754527527676485877768) (lf 828760198977306660) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 2023607)) (node (node (lf 927828394321764490) (lf 819738703387082776) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4362477613) (lf 116010826219570) (lf 4362477613) (lf 4362477613)) (node (lf 1990867) (lf 1098979475960266800) (lf 1990867) (lf 1990867)) (lf 3375389)) (node (node (lf 3691241495) (lf 927851479636181020) (lf 3691241495) (lf 3691241495)) (node (lf 1098977826827436180) (lf 7231916385199915925512) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1876131) (lf 3473749))) (node (node (node (lf 4630618117) (lf 109962102112284) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113757855906) (lf 837769590544482358) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 34638576148511) (lf 9002866869972572291086) (lf 34638576148511) (lf 34638576148511)) (lf 7449976937)) (node (node (lf 9597722763) (lf 954842291477118992) (lf 9597722763) (lf 9597722763)) (node (lf 8633913990596238000266) (lf 1044951121556996110) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13758980235) (lf 8781695104366632828964) (lf 13758980235) (lf 13758980235)) (lf 8389615733)) (node (node (lf 10035389090457605750792) (lf 837756396002066460) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 97318390276241) (lf 116011630723140) (lf 97318390276241) (lf 97318390276241)) (node (lf 974931) (lf 1071953475720282160) (lf 974931) (lf 974931)) (lf 3457321)) (node (node (lf 1261056275853246472) (lf 810734802667208734) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 105015642841255) (lf 855758701360300040) (lf 105015642841255) (lf 105015642841255)) (lf 7315693605) (lf 3342691))) (node (node (node (lf 1006706695) (lf 954852741804097566) (lf 1006706695) (lf 1006706695)) (node (lf 1384489) (lf 900822188377571386) (lf 1384489) (lf 1384489)) (node (lf 97926681079912863791333380) (lf 8560027921910960783380) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7852679219)) (node (node (lf 80999653353768227677749252) (lf 900799095143661584) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7315234829) (lf 950350791846445092) (lf 7315234829) (lf 7315234829)) (node (lf 100344827939109294114897932) (lf 855775194034716710) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 3252619)) (node (node (lf 10403094675) (lf 837764092583575580) (lf 10403094675) (lf 10403094675)) (node (lf 133602810945683) (lf 630578719991365640) (lf 133602810945683) (lf 133602810945683)) (node (lf 5973286937) (lf 127555697737832) (lf 5973286937) (lf 5973286937)) (lf 3277117)) (node (node (lf 10671579283) (lf 7822347315643144585246) (lf 10671579283) (lf 10671579283)) (node (lf 4228341811) (lf 639588120148426764) (lf 4228341811) (lf 4228341811)) (lf 16577798375) (lf 3309941))) (node (node (node (lf 22541666230281) (lf 102265521143866) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447402149) (lf 954875279510765644) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302198343) (lf 1098959680724369428) (lf 5302198343) (lf 5302198343)) (lf 112434676543674628493180980)) (node (node (lf 918828891447050372) (lf 83567178907672) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228259855) (lf 950363986388828202) (lf 4228259855) (lf 4228259855)) (node (lf 131405532684431) (lf 1044928579018293290) (lf 131405532684431) (lf 131405532684431)) (lf 3326221)) (node (node (lf 99516071190675) (lf 100059853537308) (lf 99516071190675) (lf 99516071190675)) (node (lf 7852171301) (lf 738665112927502344) (lf 7852171301) (lf 7852171301)) (node (lf 2056347) (lf 1099005860212703312) (lf 2056347) (lf 2056347)) (lf 3408201)) (node (node (lf 10671579279) (lf 7822320299542938452008) (lf 10671579279) (lf 10671579279)) (node (lf 9224227823600260169882) (lf 792710505600253964) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 128108608430249) (lf 79169333723152)))) (node (node (node (node (lf 1335435) (lf 98960543219740) (lf 1335435) (lf 1335435)) (node (lf 88255274414894044227608610) (lf 837768491032854580) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11658630516849915559964) (lf 828753600431046670) (lf 11658630516849915559964) (lf 11658630516849915559964)) (lf 8389501005)) (node (node (lf 7379454313395251101828) (lf 7822104113566684741648) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034123400) (lf 1071972719187050508) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595147913) (lf 101166076264484) (lf 128106595147913) (lf 128106595147913)) (lf 206716105818200)) (node (node (lf 9346855575561) (lf 918817891968090136) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288670225) (lf 116010422992946) (lf 3288670225) (lf 3288670225)) (node (lf 102762974726248130400632900) (lf 882802289357127728) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3359007)) (node (node (lf 12282175639) (lf 954875276826345500) (lf 12282175639) (lf 12282175639)) (node (lf 11437512780695877238806) (lf 8781442887394336833544) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1892515) (lf 3424599))) (node (node (node (lf 9463472261) (lf 112161125400604) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 927841584031465526) (lf 1368103) (lf 1368103)) (node (lf 12819325111) (lf 1071934784022380558) (lf 12819325111) (lf 12819325111)) (lf 7449944113)) (node (node (lf 10403045515) (lf 756683906530738192) (lf 10403045515) (lf 10403045515)) (node (lf 26941055131661) (lf 950350790772703252) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634004080183119200394) (lf 828759099599880230) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 14020088513050675347548)) (node (node (lf 97316511015053) (lf 927828389891653660) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879645328) (lf 7248437328) (lf 11879645328) (lf 11879645328)) (node (lf 103367511432038938879508502) (lf 1044932977064804402) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3260715)) (node (node (lf 12416393367) (lf 819742001921966110) (lf 12416393367) (lf 12416393367)) (node (lf 9076626847213796245654) (lf 9002893888271801679880) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16443580645) (lf 3309933))) (node (node (node (lf 10134560903) (lf 94568939257900) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663433) (lf 918844280247222336) (lf 26940786663433) (lf 26940786663433)) (node (lf 125907840344261) (lf 792714903646765076) (lf 125907840344261) (lf 125907840344261)) (lf 16443662515)) (node (node (lf 81000834017453136398098436) (lf 79173159223312) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 97318390243469) (lf 116009483239460) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758972044) (lf 1098969576328790054) (lf 13758972044) (lf 13758972044)) (lf 3318163)) (node (node (lf 7748434236364146507923) (lf 927836086473162780) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133603213598867) (lf 6493893499862860808200) (lf 133603213598867) (lf 133603213598867)) (node (lf 680011) (lf 104460853051454) (lf 680011) (lf 680011)) (lf 3375425)) (node (node (lf 12550627467) (lf 774711503206318120) (lf 12550627467) (lf 12550627467)) (node (lf 8254873651) (lf 6493992581253686394892) (lf 8254873651) (lf 8254873651)) (lf 16040911047) (lf 3424633))) (node (node (node (lf 79791760605864921497911300) (lf 112155286831139) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128105521160359) (lf 101164197240840) (lf 128105521160359) (lf 128105521160359)) (node (lf 15503843527) (lf 747687705345048612) (lf 15503843527) (lf 15503843527)) (lf 134706416615604)) (node (node (lf 2080514063) (lf 954846689523630104) (lf 2080514063) (lf 2080514063)) (node (lf 2886000655) (lf 116009886122026) (lf 2886000655) (lf 2886000655)) (node (lf 130855776862350) (lf 1044928579286925354) (lf 130855776862350) (lf 130855776862350)) (lf 3457297)) (node (node (lf 117108257235077) (lf 100063880069148) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973740181) (lf 828753600028393480) (lf 101716973740181) (lf 101716973740181)) (node (lf 6241820701) (lf 1071984262045859944) (lf 6241820701) (lf 6241820701)) (lf 3375437)) (node (node (lf 105014032031887) (lf 810742499248603180) (lf 105014032031887) (lf 105014032031887)) (node (lf 8389140539) (lf 855785093665898508) (lf 8389140539) (lf 8389140539)) (lf 1049465172316979368) (lf 107212048400400))))))
set_option maxRecDepth 524288 in
private def p28407 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdac01c82250e5a1f0c38382f90432095c1488279078a2f045c0836902a205d40148b730b762f0c35d866b00090d5e1c08bc706d60dfc5b582f90432164c2d085a70caa198c1ab8257052209e45e08b81178600a45b9820b0b7600e4112872b0fb21ef439687c30faa2a1c35d86770a3614745dd800516ae012c23984c10c4e02f43048b8d08530b6c15b400580522dcc1058039044a1cac3ec8637178a173c3aa86f10e521fa43d7873303ca108c2128429000a000c2c6861b01b910a60148b73041636dc21486cb176d0d5e17c836b06fe2dac1c08bc706a200a45b9820b0b7600e4112872b0fb21cb43e187d51b9a0f440d583570cc619542d385930e0e1bc410c8a870e8a19dc28d851d177638dc7198b569c6f012c23884a9017a38d623e80269c6707940b880071c63035c717c11d067d37362cd85930bf91c265dd844b0a3a116217ccb990e1237341d382191c5e09542f08bc505de2e341f082f9176d38be0338b6305da2e341f082f7176d373638483a71b9a2e62713c1e51c51373610c8dcd002a007412a859b06d1373610c8dcd04aa005c033836916c616841768e269b9b16642f082b9178a0bbc5c64709973208645c082f31b9a0bd41788b63178a2edc06087089c5b082c2dd8377043d38ae06082b89c53029c09080d69c4f0ae45c64e258b820f341d483ab0c03371c2a685d90c01388e0278525031917fe6e385fe9b6b013c6da4e2186d608540148b7311c60db41bb8ba5178e0e9c32f8d8a9c3f077c0ee80269c3b2f0c35d86268d9f1b3c004402980522eb2433cb57178611345dd84e30992219a702c1dd07e11b4e36980089b1b197c5e340299b1a0a2c5e080291c0a2e6270dc6130af11d1635d8bc28e2b1fa43a246e58dca1c5270cc57309bd385e33b81750faf1b7c3eb4e1583860f4a709c0690a99384622684729c1701b42a64d8d9c162f0c0148d8c9c1f13040784e0d80ce09423e0c4f70a991b8637087c09c172f0c0148b990b8619145e04e09842601442e4823a9b1b2e643228d8d1782381e2ea85fc8f6f163437087b69c0b19145e14e03889e01a427b85df0905092e2d58027049616ac01386991c0306a41e047d38cbe19fa014c0290fa62eb23ddc2710426380411c858f0b221eea700c00b001a09442cc82b49bd3176c2fe434582a60d123a4c2fd1bd22e3236dc6db0e9137a618583091bd137fe6f686ee9bfb113402885c908dd37ee22680510b9211c2384c3e11b3d1b7e36f87089bdb1fa439d47bb84a21b5e00a82b48053084c16f82d917862d5c5c680290dae2eec2e487bb1bda08ea6fcc4b709bd37ae23e84a88f771b5c5dd85c917860b7c5ab82d9171a00a430482bb06d61eec5b586d1174a0df45d646f58f561bd2368c03303ca1134055820f07ba054c154873b0da21bbc38280dd02ea130428d84728f770e245d646d785be2d5c16c8b8d01562f0c304820f057616d426480370dae37ac5d283dd05521cec36886ef0f76037431381e50d762dac1c78bc69bd700dc2258383070a2dac5e381e50a3a037422d876f8de21f643b746d785be2d5c01b8bc3099216d422582d9171a00a40558609041e0aec1098ded0476164c2e38bc70d76189c3dd87bd0da21b5c39d876f0552116c1ea83dd0a3a2e946f58b6a805302ac304820f0576084c007802900a208c40268bbb16d6112c2da84c903ca037437786f10da21b5c39d876f0552116c1ea83dd0a3a2e945e38df78cbe0d9a3e9c283042637d45dd87d3001a00a4024804d16ae2dac6fb823706d60df41c58ba5178e08440a986570a3a07940ba87050da21d141a583d507ba0ac45c64df7809a2dac0248b570052003422582130b2216b42e38bc3178e132428e845b0ede1b5c37882b5171a02ac16381e501b91f4e1418df51776084c11a823906d60e241be838b0b2216b45b58ba5178e2f0c0a9851d0422195c35d86770fa61b443a2834b07aa0f741598b8c9beb084c02885c9047137ce3ec872a9be316dc01c82249bdf185406382b69bdb0a0c5d64deb82b20d9a3d8c6d70f6216326f4cb63178a379e0608de58c220ad26f1c6f91bc31fcc38f41198b8217ea08bc117002a04626efc65f14e70e1434148e396e60dd45b548e191c6143c28588e091c729cc470850111c529ce286850914e5377628588e78bde35ca470c8e70a0a238262bc37706f2315a5dfc44b007a116c22b8bbf090e14745b54bbf978e121c5df4ddb818e15e26ecc65f0b7e19f26ebc0c30af137562248dd38fbe1f843b14dd18fc6373e3e6877a9b9b2e045cc82eb17191816302858f0c05372e289854c96eb098412c8b749b9302ec16d80ee9b8f126c2a64dc58c2218d26e1c613056937066e086490c8e355a6e0cd110c86344a6dfc3f51b7b1ad435985aa9b77366c1008db983b2009a6dbc5cf048936d622685250b8a11ca307c60f0c1a15e26d9c7ef0f2536c60f387951b5f1f8438d478f895e133a371c6e30f1d36b63658da49b570f2c0c081c89b5311e46d3c4b309f5369623c84fe9b4711e427d4da18966136a6cfc611057136760da83ef8e3e1fcc38543ed87de15dc1f64d9b8342075c1004d998b7e17ea6cbc3350a1a034409a4d958b1207346c84d938ab21a7a6c8c4311b1f065c0f64d8d978a2f0c31d8b98817b02e405e85789b1705641b24d89841608826c3c04701e1) (ReplayFast.packedGroup 6 0x17f202dc5c100b51cee10c83b70bb609f41274473843211ca399c0c309e61cae088860380ca1532300c7c30ead11ce0ac83871bed0d5e10c83b7049d0be60fe844482a301b4128405b9b8e17ea01cc0c10569001602d83a717020e945db800506b20d6c1d583a9069a0e6c17c821900522dcc239835705fa2e3401488e316d60f5401c87290e561fa43ec87330eaa05445e3874905b62f0c5ab86bb03ca108a0a8c02916e6082c5438151178209742e782450e92015416d82ab10ce009c029830b8b8a19fa01cc02916e62dac01c88e304162a1c112830b0b762f040a88bc688e7016c1d38b81074a2edc10c874900522dcc10c800500b60d341d483a506b20e9c5c08bc30c02087c5ab8035176e0bf45c6872f0f561dcc2db83ab150e0aac1848b6308e6146c1bd8bbb089a013c709802688e700a45b9805b07360b4c30087290fd20e9c5c083a5176e1ccc17e8b8d000a0aac10c82f9069a0d6410f8b570e561f6437886030e7613042648bbb089a013c239846d004e17046f5473b80522dcc01a820b01ba037c001811d0e76091412b833e8e77173c5e0870985220cfa300c02916e6016c0028359069a180401a821f16ad18060148b7305a616dc02d8005069a082c543822504420c2c1bb825717822f1c2df8e250bfa173630285d909490dee22584c908b5087e02381c3030905462df860080b700a45b98bc305a600a45b9805b16ae00d45e181510e8a2f1c2dd800507aa086410585cd0d760894395872d0fb21f0c3aa87d5084607943018b6b0a360dfc6c586550ced016e5e1802916e605443a28bc70b7600141ea82f90432082c1bd82db171a173435d8609043e0894394872b0fd21f6439d87bd0552189c02d80a5015e13045db8b63027e03c400581fd0221087e5e182f906f60b6c5c6860902a21d145e385cd00522dcc2dd800507aa082c000803905522dac39e837f0fb21cac10f825707990dee5e181510e8a2f1c0148b7306f600e45b5837f0b9a1aec4ff43e38af202f43d7437b82a21d145e3821900522dcc54383e30e120dac1bd836516d6198c023818d0af202f429387af89b203da384c02916e605443a28bc70b760be410582250e5e1eac3b987af171a02ec0a583411b9203d4148804b008e1c223d7c7290fd21cec5e1802916e600141ea82f90416182415480af16c604fc19e43e3800a0be410c83e907c62e3402d8bb68e8b08641c0865f06c9016e18182fd00b62d8c0338b808e1313045dd8bbf1781181e3d587728c0707945b5837f038606222e6c21900522dcc1b583771b1a0d92185c02916e616c410582250442388418541518b9a05445e145d188f612a20a8c1590052238c5b5800f003a00141ea82f916e6082c2db8df10e561f643de875502a22f1c35d842303ca17445ab415182b200a44718b6b000a0d7c1a981510c0600a45b9820b1be21cb43e18707007205cc28d86808ba3052c6e480f1171a13040ad430b84ba2e0202dc2fd170209e4126400585f200a45b980050432016c1b1865f178e0d840ac8b6b06f617340ae860703ca17445ab405b874e2e041d28bb7000a086402d8bc7061637da300c2910c021a0a02dc3a5176e0eac1d485cd000a0be40148b7306ee016c5e0870912ce10ac4b44709852200a45b983770e12287c4fe83d9171a0b6c5ab81e51c2a2daa384c29100522dcc1bb8667150e0ff430283d31b8e070c5dd852d16d61474511405b80522dcc1d38b81074a2edc1cd85cd000a0be410c825d1c5a016c1b3830b803a0c2a335c159008e0612185c2fd06162e346cf8bc48c031804294461b89b215e202dc5a100522dcc10587290fd21ccc30d8bc104ba36dc02d82fd16c638ac5c6461b8b36164c14885fc8c0f1734002821900522dcc105836306c2197c0a88159178e2dac2dd803906f6089439687c30e0e05c4301c1ab079d1736014835716e500160148b73000a0d5e1698bc2800b0e045e3837f16d60be410c8357000a17341b483a5074e2edc5c082fd171a0b6c05d82b08b9b00a45b9820b0b760dac01c82250e561f643de801d001e052c6e480f10b9a2e322e8c00f003a00a45b9820b0b7600e4112872b0fb21ef454385d1171a2f0c35d86090296383c31345d185b610a46f78e1a8b9b13045e186bb02b71824313400586ae00a45b9820b07022f1c2dd836b06fe2dac01c82250e5e1eac3b9872d0f861c1c39587d90f7a08645438b5703ca00142e88b810b9a09745e0860306d2003c012815102b605d428d851d1776181c2e084711b8e175c2d546078b22181c26084728c0700a45b98381178e16ec1bf8b6b00722a1c1d483ab0c0a12146e387088ba308641d38369002e09322e6cb57000a0dfc5b581e506ae00a45b9820b07022f1c2dd836b0072089439587d90de21ca43f4873305f2086430d866b0e8a17342e785d117822f146e282b90976030427d84790c051d1610c802916e6082c15c801d01820da45b1839b00b60912335cb57171a02ac718461b96ae00141bf8b6b03ca0d5c0148b7304160e045e385bb06d600e4112872d0f861c1c39587d90de21ef439487e90e660be430384c11c62168c2c8802916e600e410c820b0006001c0558175171a146c28e861117762f1423985d1001e09141cd83688c0f181c0148b730b763872002c37f16d607941ab802916e6082c1c08bc70b76)) (q (ReplayFast.packedGroup 6 0x8547064a23842e288a6efc5c71bbd3b8e2f08dc49b87085c6e14d9f842e367a11ec213047908ee109823a88d711342354471889a11c2332c5170cc9057e28c815e846f084c11b4239842608e211ac2130469094e10a825284ab085412a42b1842e0ac2128c21504a1093e10a824e849b085412645298a2614a2296c5130a5912fe22884be88db1134236446f889a11ba241c44f09050ae610b82b88567085c15942b7842e0ada15ac21705692e960028ba486cf08641b3436984320da21b2c21906c90d8610c836086c708641b14d8b8432362a73cc43d1cf138ce3488e328f770b643dd4ee186423b0a76fc47b0a993b760f5856709d13b6e5058a0d0c3e12bc2664ed98966137a76ac03f01353b2e2df867d0b3617f2750c195074112562fa84949d1b11e42a64b6b895a032c26f47ed832a2efa3c2c51d16291de62f484a28a4f187c29347778666194238fc7770e1a06bc29d8193092e26bc2878e8c8e273a843bc45378f5a1e12293c6290c9506ce748890d0ab2251450885f10366149c50785130a5626bc10288c706820ccc03b8ed516d638ac0b08667035a219c352452b8a4e283c28985590b0a16240e681930ef6199c2958e2b02c2282c0d8870b0e261fcc3d6871f0f461f940f586a301f61adc29b856b095a12bc6d18a0c8ef7149c50785130ab2161435287dd0fca1fbc3d687810fda1c4c0d8816116d614a450584530c3e1afc2b281e509a9149e2ac866f1cce397c35241b3928a17c45088e91121a282403e81b3141e1256289807d0ab23b2c29e8539036a1c4438987cd0f5a1dec3f284950d4a114c33385268f271f3429c877b092d06ce2ac81691cce3b643c9853d0fde1c340d94ed98ab219bc73386a19cbe1a82733c5590b0a399a75ec55900fa17d475e4e9194223a44769c40914093a464a28207118e0d041998ed3141e144c7488ed516d638ac22e81c11daf12ac25285bf0bb217f276ac8c71422282c07a861f01a22fe2748c945066617c47488a089da7080c4d781cd128a17c45088551083627f47408a011d6a1f6c3f9871f1b1d3b467408a009d9f07346c74ecd8d1e1a7a765c5130ab217d476586a30a761f8c3f287cd0f5a1dec3898495035a114c0b085289d97156403e85f5036a219c3514ec98b12064c0f64e4184263902763c1611c593b162998eae9d87090465f4ec18fc21de275fc55703691c763b5871c9d7b3ab40da4ebb885e11223a3c7d90e8d3ae628c854c9b73075c6dc4eb78a721a8a75ac68f0d453ace07480268a4314442904eb182ce15fc3398bbe9ccb16247324eaf8b1211243af87630fe61f8438f87df03da3ab629e86a29d571f1432847518e461f843a88e4a9d5304dc3bc87e10df93a9e23b84969d4b1e1c37c4e718b0639c2751c6530fbe3a863f087c88dbb00243d586dc9d0310fc7404e9f87da077c6f2c2171bc93a760c981b09d37077c25b85789d3301dc0da4e978a2205842914e958d121a3c2a6819f1401363e2c48d8e9d27373c3884e918c0a143c69447038ed61c0a747ce3b0df92de65e58b7904ba2e1a3c3c7f30f0d06de01f80ee835b06dc29981ac9d1b08144634e8b8e9e1d7a744c5330a620e82743c5110aa205bc339857f0a4538ae2898e2a9d0b034428181349d07144c5b547cb8f9a1f2a740c34d13bd379e34b8de71c6139362a98e4c9c9709041d04b73863a11223a1c7cd0e85277e1e38b7293bb144c7254945928a277c20a89dc9bcf1ac421f81db1bce39e26d7c1670ce20eee2ac83ba8e1f160c068870f1b5e079a73fc5590b0a14440b4866f0a4639f672f869e9ccf14440b48e669cf7060c0bd80269cf3069c73bc1db040139d62f784969ce715242a383bc9ce303440f34e6f896615e2736c399074e0e5a1ddc1b110ce1a7a1dcc3b90a960eea735c57f02d2064c5df4e439c861a6a734c5111ccf19bc2914e6583da398e5c084489cc30cd409b4dc7887e371a72fcdb30fb9397630f8ddc8e9f1fcc3a74e5b8fba1a7a3cdc7f30f3614fa72cc6910d2a16aa72bc75308453956333869e8ed31dac3b44e53864611223c6c7cd0f1939460b4866f177d393e03c81b49c9b05a40d84d8f8876363a6f3cde707e5392e0c0852a9c9315542f786a29c8f145c2bc4e45817a009a721c539092d39062e182368e4f1dac3934e3f8e460e7471ec7e10ea138ee3f0870e9c730dc43f9874f073938de35786ad0b5538ce28b86ad0cc938c635884410d9938b6289852a9c5711742934e258a26149a710c15906c1387638c870c9c370fbc0d84e13834a028e23e854c8143028400580a29c1f162407f81f09bef0c942244def869a0fb26e4c34d07e12efe2a98511177d15762888553032605b40d8870b0e1a1fcc3f7871f0f2607b42ae85229b8f0d341de4db7823e079a6c6c47909512f1e3f787ec978b1e4c3f787768f2b1f843ca4bbf8a4606c45ddc7930fde1c325c6c7930fde1c8238cc7ef0e312e0638f87f30ebd2dce0cf8697077912f60ef84bd0af1088601e822096d711742944b638ab206d25abc4bb1b45288e05d8de48bc717942f1854c82a308541e683b50a9a17940a848e3808e03da433c7e50fab1eb438947bd817603ba3d7c5c50a4a1a1a3b9c5bf0bf917fe2e085fe8eaf04fc0774005800a2eb207cc0c50af103d607a800d01f11b5e2f086110dae09523a4c5db04fa) (ReplayFast.packedGroup 6 0x2f2500ca110a4e256471689fd83023d223d9c52712b2080c4d781cd0e4607ac20481971da228120d9c527141e06cc0e0852712b2284410189af083627f42048a051e6a3a0450081970f6506ce29389591422080c4d781cd141e154420d89fd0cde14440d985850b12081c4638e9500e20264504850f0bde3b4c77b872308aa10245058a051e6a3a0434d8a010fb6065c506879a9d2b28445078f4b0a4e072479881910a8a3a543d9ca110cde154429389590b0a080c4d781cd040e231c07f81eb0e421c8c6d987810a3e1a6c22987b29e97149c4ac81b307963d2620d89fc8e4f1c9c3f34f478cba19fa506c47514193d1635886cc9e87151c2544f4188f213e279fc5f10d49134e2b284d29e7b1e04760870c9e2f187c78b84cc9e7715d426f4f398216009a79bc06704a9283629d847703d6283407d8da69e6b149c3478ed09e670d6c3324f318a920722769cec10f023b4a340c4770d013cbe2e48e109e5b0e446ec83989e5714ec2744f29894a053c23080e3004d3c9e21b81d51dc93c962b381ea9e47114c3338e248e331c640f34f21832a393278fc453099d3c762ea86349e3739f429145cf8b9e148a78cc4d31e2f159435f4f15834e1a5c22183bc9ddf058429444918aae199c29684531dde1242789c04501393c4634b84430d99395672a8e2c9e1f005c0c24f0d8f1a1c92051c06501453a5e3338e969e17011401f84e29e13011c0774f05896a16aa486ce870ce639f23dcc4b509b51dee34983510cc91de622987788e3f119425246b5869a39e41f883ed0d6a00e21f5c3eb0af1149e5088527118e24344ac8eff1e0a282403c85570a1e1dec2f7871f141e144c3dc8f079dd6219c75a471f8bde155c0b48e671b661c7a77fc8c71416143477f4f0592b22844293890d1e02283c781c7ab1d06117402380ef096e136a780c1691be13bfe4ac8a11118e282c07a80d10c3e303a773c01d03091ee650086970f723b9a77ec03f09b93bee2df8d991df3166c33e4ef789322f165e2851e9d5b068c7564ef5818237923d2c7230f161e92779ceeb10ce364a778c61d0d7d3bbe29d81b49d8f199c76344f58c1e13d425f4eed896e1372775c19503693ba623b84e89dcf1f0c04e4ed38cde390e2f78e428fb30c9c09b477b918e0cf41938b988a5712d42bc45278a4e1dec505850b1412140450687d9012e36342f48205135e2564486852b14211eb60d487ac8ef71dec50684b312b2217c4308a111db204f407180e91b4e13f42a08481004e1b0c2bc81dd1da51dee293850514123b9c3ec8097040a26bc4ac81cd121a064c065877b142136c633383ba8ef736c45078e2b08ba199c3d9877a9b6316140b48db11ccd3b9e2938505141208144d78959039a24340c9810703d61c846d98a110f56399c5074edd832607340f54edb89ce192c371c6e30f9d06860d080269d6f187c3274ead869e057a72dc5c508dd380672f851e8d0f12cc27c46818c5e13b22c9c6870b261a026f8c5530cde15f42918bbf1b6614f472d4b758ace13a259fc5e104a91fbe30786348dcf160c0b48e4d08aa1b9a3f0ce3b0f0215647568e4c8f6717a42f784ab1411173e5dd81ae8a4f24342e78559040a26bc0c981b50faa1f943888dcf0fb2149c04b8a090bde3adc24b47a7848e3802386c7ef0d35173e0388527921a08144d7819312b2073450885850ab2149c0b081b10e161c343888de10e321f2c0f581ed03ce03ec065814f062a041c1878a0d0c9e1ecc30f8a0a8a4f243410289af032625640e68a1116ea283c2ac85291c5a114c33385cf141217bc35287db0fc637846e787cb03d6123c07d847508ee28346d384ff0a4e282a2e7ca1112b224342ac8205135e064c20d89fd0b122dd450785850fb214ac74185e914161f843d384a90c3e0f143ba8475167e280434785ce96eb16140b4866f177e064c10289ae8fe701442e4823c8fdf14e424747eb869a0ee23f4c04f08dd1f865088a0b0fbf187c6a846e797761482369c6d30dcd1f660d989588f9b11e425147c38082011429447b983521ed6031854c8f6712cc0a584de8f5b068c01347ab88ba138a3d4c4cd09ce1e1c3bf47a789563634229845d1db51b461b786d08f4b161c76e455d8b121572110c5bd044110a610b842886f716d41bd46d7842e1b5a3d1c25f16e90d1610883448f43082c6f8476b840624e20f7c58903dd0d261088348868f08441a3434b84220d2a154c20f0551115e225845688b3112c22c445b8896116a112c20b044913a62c384e88a471444291451f8a22147a0f9c58903e507ae2c481ea83e316240f844ef8b0e13ba276c58709d9139e2c384e689d7161c27542238416088a10ec20b04391ce63b587388dab1eb436a47018f5a1c023bec7ad0ef909163ec82448dd31f6437446d38fd61b4a37fc7cd0dfd1cde3e687368a7f1f8429f47818fc21f7a36cc7ef0db102d63f780b48eeb1fbc3c0460b8fe6182a376c7f30dd91d063f987408ebb1d743ba46eb8f561baa383c7c30e0d1b3e3f486ce8c171ee4305458d8f6616323cfc7b50b1915ae3d4856a8f3b1e9c2b546ed8f4615aa36cc7a50ad514fe3cf853e8dab1e8429f45cf8f3a14fa05ac6ed0169002636c8008848b1b54004420d8b9e08341224ee5832e07b62c481ec9b271a3c6c94d918b123642710c2191c4100e610b80389c1b))) (q (q (ReplayFast.packedGroup 6 0x2f162e08e10908f2ab42a646db908e2124013469d8aaa160422a866f178a123a2c6c6db0b1914c634e85310d49380670086a4a00f0e641c8865f06d13b6e30f85ef0a1612bc23b8eda9ffb08547fe4dc1842a401a6a7cdc11a9d3a662ac8e989de715647794f3f8ab23cfa783c5591e0d414e2df8e069f9f01047e74ed1887e3b42828c5591d693bae2ac8eeaa06717148194ed584f63b527ecc0bb1fb13f160218fc4a09f03041584221841608821bdc03706f5413633085a10b3618d433186cca0970d547194e518b0a3942278c4f10c6913d62bc80c309e9371e34b8dc6a093018c24e84828f5312bc3d4502fa05e0e623ecc0790fb1411e67c82bd1a5541162ce85950bf9330e0808c409903113422884da96f31134227859d0b2a128c25280970bf92db65b68b7904c609a46404cb7889a169c2ca85291c4a060433f4c7d9ae634a431d8d7497070a1411c4b6d9796338c12d8cb68f472db466187a318fa09945c1504381fe2f42820c21b05a63f5a1f2c3e50af140fe28a844f20771a5c81d4cc396da2e6c647825b198540f61439022a077067c2a65039834e0f02214c0bb085140de11383928e27141475387130ca540d608484bb09f53ade2868eb6a067149423850318baa18342d54e1b8aa2148a21bc4371c350e7e2ac868f032a3ad43ed874f073d40be1c8865f0cf940b64f8866f13e540ae1c183f0a053185c2d54ed582923b52813c0610135409618b8944a047170c810c0490471407e0a28116a03b195c1a5501b806a403a80cc5c3051a010c11c500d8502403280bc4c712b9404e8098feaa02b01fc809c6eb0e5d389e0198e26a02300d4053900f9ffe0892129c5db04a540362ed806104a5402e2f0824e884b109406b87598dea1d62804c0670499401e2ed8ffca00b0184128500380c20932800c0610bb609427ffcf7d01ad3ff6128801b0b553fee13d80611ff3178412843478cae0d1a7fbc11d022d3fd608e80f09fe703046cf4ff193e610244f34fef8d7625427f6c5e11c193fae01a821c9fd30e4c292839081b300dc22b876f01b13f9e036806709f53f9601a8d889f7300fc09d8fb89fc712842e0804508e13f860338fa49fbf15542f78f3c9fbb0acc15c80bb05d13f6e02285c1094211ba6a7cd511a1e19146a74fd985ba012407b4c7999422ebc12d8cd096fb12142fd4b6d96fa099c130826b16d92df663c826904ba2df263ccc7916dd3f5e7eb82c305a2321a7ebcbf305822f927eac00b002e061a7e9c1f7017e04427e8c021002603da7e7c1c101353f3600c801b1cb108de2e382369f97012411a4fc98c220aca7e3c085004d31e61318c789f8b0a1411a4fc3803a06327e0c0bd1f2a03ba7dfc5e11e6d3ef6087810d004d3eee0258fb9816e03c27dbc6671c553ed605d80f09f67013402885289f6316742d186349f5f17542fd8fad8b2218d27d2c2550d2a17843664e0f8f0238ec7d2455f9c563a0c33381611c1d139e2af84e69f571c1c0ba4fa98e4a1e343918589020211dc29f855f09d11c6638c87209f4f15640d84f4f8ab23d3a7d2c5591b263b1c0d84fa39f42197c6c58fa29c1f1a3c7074f9d9c4a3e747164fa38cfe17142944fa19c5a3e7e71281591f3b013c0c24e1b8d1e156479381d50e46386c3c08e5582c239527cdc5e304a93e666cd8f99040236ec2ba848109f53e662a481a509f612ec0134f978b3217ea7cac047009614a27b8c5591ee1022e0458081004d3e4e05b811489a71afc06984d29f2315cc26d4f8f8902042c27d4f8d940a115a7c5c03f01e13e2625784ea921b15444864f8781fe0c9c09a4e399c721c2a7c2c66306c906860d281a090c321843514e7d8cde39f27c1c09709513e060e68ec89ecb156403c8eea9cfb39f428f4ee59eca07ca70dc1971c363b927b0c68f1ec13dfe35786cc9efb37cc3784f7b9ef60b2416082d117d53dee7bd8bdf0586320a7bdc2bd05962f7211ec5c704793de60c98e1b1d913dde0278e109eeb17642eb854c9ee706540d84f718bde3ad27b7c5590f0238ec351853d03613db615685aa9ec31544337857d1e35383e0ca83ba8e631edc3984db79ec2128a3ccc1971c1d063e03b81ac8313063c00781888f2319bc34f471d8bb609522e7c193039a154c0b4857f0b9e148c3c887991bc21c746db81ea9ed701240774f698182009a7b3c089004d3d9678684ec9ec702ec15a4ed580c23b527b0c0451c213d7e22885789ebb171c33e4f5b820e07aa7acc07b026d3d5e22984dc9eab18bc2754f538cde3bca7a8c32701fe04da7a7c0790bde3c1a7a6c5d50b7e16aa707c43b1c1d3d2e30a80c705693d260ea8f35887207ba795c04904793c960448093004d3bfe2fb85f90b551e7e3cf860708ad3bde2fc845f09453b461a68e958d620fc2748c0771e7e1f943ea81b49423040479284ea941f04040f54a0d83aa10e47644a0b8c3e2572504c225140b1d743984a018c6618c42d549fd839a07b24d7c48f12b3374434d48c789061532350c6a10a3d218636a87e48f633cac0f547ab81fe07ba293c7b10ea906ce0d98a110a4e25643d589fd0a51217e2df8d990f67166c33f47ab90c2217c293820703663bfc4ac8e910f5628242aa85ef118e143c5008667040626bc07f8a1108a63cf43d98f488f57144c04c8e8308ba1eac0bf84a5095603bc23d85f91c6e) (ReplayFast.packedGroup 6 0x14ec5ba519b832607c2873c0ff21cd466621981f0a32f089c1c851959e5a0a828c9c3c5054146462188448819312dc0644f5f8a2a3d7a831c19320c5463e7418a569ebb3d741c8518d8bbe18d28c5c5170d05415e1ac9056a0e308648385189810e07228c3c4b309f946160c98fa69437286c525867314391dc63838770a30711a42944e438a8e01ba276c10109d9284603c8e4289db284429d84eca30303fc3ec517f8cde1a6a79ac1d51e6945f62598f40a2f712cc3198e478b5636f472347b1895e04043d84f3581fe3cd272fc6731d0e397c29851418a0a45028bcc4b7023539162a2819d1c8945de23f854ca2eb3dd42fe5173809e12928b8c5e90c9545be2f88eb49c971a3c725516d82d2148a758c1931d6145ae21c8a36a2d302f407b5141863645028b3c15922cb01340c65033809e40ca2aec6730ab93a7e34b8e9e9caf1c5472b47278e4e392282cc17720b1458e6ca91619bc21d7c8a5515f832e10c40f8515d82fe014a8adc219042a0f0a8acc3cb05393efe1e28fbea2af07340b38f78a2ab08c41705153848e41528a8c5f1066219428a7c219042e0fb28a6c1cd2209452e2198df69ba3123c6e88e48a29317042fe51478be245163478eb50fb61d3c725c1970876392a8a1c6711d991d460cb843b0ea2363a8a0c477020e4462023c047030d444621f91109d3f10fc768834d1d3e3d1289fc227227b0cdc17448618ab21a3c43046ed895a1bb278fc4af1e3d44ee72c854c9dcb18bc772513988d213726cec1931b3a07aa89bc45d09b9180e03486028ef719e43bd5135895a137a899c7cb0c9944c602e80268f2315443c8512f8cde15ea78bc5811e2d44b62a8866f1d9944ae0c98197122d44a64d2899b08aa2682869ca5721a6296282cc1dd20b1449e33385e90a61449621881971cc9448e18e89e8a243064c88250cda19a07ba88fc6b90db11cc62d882248c5b18b43158730a23b0aac1fa511b8196138a88cc62f0dc5445e2de82249b8f0f146e35115878a0942889cf9501e1014e23287c31f2a3ecc0295111869a3b441f682171c3d39a62be8e68a21f1414328510d81d6138a885c45d1c6a020c252510988ba12aa233c4671c49441e206898a8dc7194437184eca20b10cc1928e649be305b46f8430b8a520c2c7165103a0ce2592880c7b3211a18d2701ce030a991a962f785550f021a9429c8e488af7142c2bd50ff865e1122381c6530e061f4287ec5f10bde27aa87dc45521f515ee2bd84550bde1c3287dc5510af6147a875d0eb0af13b7e34c8edea1f31f0c0e450f78d2e10fc7a24ec5866217c476250f5833e1a5c1e38dcb093a0722386c5550e1943ce0cf83c903911a862a886a0885b07542168e6303dd1e5e3e7877d091d1c3628f87971b66373c3ee870ca1e3072c73250ef8f0243b62f885309bab375434f50eb8d6241cc874c3f3097f185425f50e7864604d2833c323032e419a872c34d206d438e229807121c10ea61d4854ca1c311e425250df8326430a86ec22707a138d62278e349e331dd45e38f18a1b71be409a50d9878a1e9a86bcf951cb536de23c8db71b1943562f78a269e470a441e946a58f023b043528f23091d434e22a8a5ca1a31d8c22450cf8bd20a72866cde302691e4e3c98710a19712b407d8da290cf156403c85ef036a219c298509b878a089c19b909aa19305847d350c783524272862c097029d430e191906683631a3c2ac875f0ec61d3c3c08e3b073a364c1b981b0a18317bc2858650a17f14040838f8883e7140408381f31e1a3e2285ec4791f0542ee2cb85a90cfd1ece2c787b2a1730dd465350b78b2a169c33f50b58b2a16742fd50b38b3a0942858c5970b3e17f278dc5511e35242605b8908a15f067c1e0490980ba044244fc90900f6227a069c32d01a53cbe0288f2e9d1f3a3c09b50ad8b2216642fe50ab871242a6026823aa14f05641b350a5849a093c03585e2a14734e41648cbc9cb738b472d8528a14318ec6a9509f818e0ae284ec47d1b95426e0408247052d156e109821705c1135e10c835904951346268855b09ad341e1b78d06a1330a8414b85db1b31425e03b85f11e0d42563e58710a12704840f5509182b20fc2734c5511cd111666898d5b0c823542111c03d0b7a1164303872f04421064111508f83260eea846c5910b4219fa845c05d013542262c885a10cf940862e382df2041328e6ab8ca304d22ec2708c04b1c21421e32f90749e731a3c0cb83ba8213042479c50858f2a1e72841c2ab07e542062e3823a8ba737843cc458d873a0e841a585d30b1941fe34787811c7a364c1ce866706860e5283ec153069541ee23c8dcaa0f31bfc0994fab948a01e44684a1b8cde19c450d40099f56002283bc479206941d62e3867ea0e71ac46ed83f289a72f1c3ba85810c4a134a838c213072141be2f484aaa0db0cc419a88c4a0d718bc7c486e30c9d3ade286862f1f121b8c75b4f898c5e3e22834c00b001a0442833c0ff0866398c0f84ec583aa10b47629062a0cb3a8c351502586624092745c4491d160e72831c1d5085a3992830ceff1ecf11e425184a9008a3d9a29bc5590d45034e28680d30c46135c32985370f9d417e64882c119dd417682e86710cde28b282eca2f0ce629c282dc0e101ce009a700c5511c0141661a990578336057a645cc8b05a6348a82ac47d00dd)) (q (ReplayFast.packedGroup 6 0x1a3c0ca879aa16f38941c785288a5b11340098025030a42dc296485590b6215420a880a83df07340f7521783ca04d27adc193039a3d6a90ac28b2155329e90a8ca690c30654430521587fe0ff442851e18cde22428e5c1071e91410622191e0994f20cc2048894992f18bc61f4bdda0822f7244bcc97194d22263588f5e908b222444b841510893d7e0ed8f5e9f633ec487b51b1851a472a8bfc56f0a99395616c8b829ba70a24840454f8a9e17bc8bf4dcf801646c2668d04d06c91c7614b871d0541281e2868cd0940718a407d918693ff43440da49b18d1e0cd47248dd32321258e25484ab08c238d2487c0790bde143c72487e30fca373c3ea84969193156472a8e9c90c727fc501886312c606cc46489b11bce281a464c8c9121e06cc4b192138326453284ad0950eed48462ba84da9c1f0f4c7f683c093ff06cc4b189ff142f1d8c6fb49ff9192243c0ca8e3b1c9a383c50b48c9840e258c10189b1119206cc8338a03140e10348db89fea2170344885520f83d20822906c66713b9482e35d864e9f533ea429f8563141d1c5e0e687171ce148262198e8e9c1707f408b48c79c16231a668c1cd01fe3342901c57d2405481e5ca8b7f04b22dc2902c0b71b0d387670e8e4c99a30c9c06890cc84cf33441338cbea407153c2914ebf80fa3afa8d4c3ad20153a3e0e68553235106ee0dd854c8ee301e47478e4e89d3040c27441ff83fe02fc312d1b5022d0f8e02583e282e714742da815302e618943b8436987aa0da219cc291067140760a9901c8eaf02dc3ab4b8380862e0a342c5a10d0903d615d80f49c2f121404e403b8a3a00ec0a9865706e6385a8b0d1610f5548062198f78a3ff01e428785ef08921d8c7608e3b092f125c72741b1832a06c28fec1951c1d28165028220a3f706842a651f98a1e3d4407f86f90dfa3784760849703e147de58886bb16290fae0b4852087d30fa41f5516d8afe45b28fac18300a5079e2bf816903cd0d1e1b883469dd3141c7744491892205840d6408f811e0722885c7ab1bc6439a38bc7b10e2d1eae21987aa826703ec09950d19c76434233bd1f10aea3a0c89b867702ae46b4071910b1cf547ce2a384a4a3e315d423080e909b947be2598da908f2137409d84a4a2eb170c8ba50a98b8e42a28f6c219042a0ee2742c1db0d6211041f944e9895e3a14274519588ba136a3bbc5f10eed46360e69124a233086410b83f6a173145c1b3508382064462812d02503660ca419688be8187030c08a49b9886610bc21589b8a01f1b242a642d585aa16dc807501f8a9a183c8c64e45833639127f2c50f0bde34a2504c03d1412115a629cc5306f242e264bc377192d39061b88ca691d30a1c72048dd804e387c84148b78a12007a3b3c4f7022d1b660fe901e8c5706fc2a6415182a24292305c5b705aa3f922c6c8b711b914d6047817d045a4652277c7210e4a1b643c6853509dd159e0c985590b1210c43479191224a103c6ea875f0ece158c2b3856903a219b43348de10e9e1b542c681f1074218ac30c82ff0c1514ae29585aa916f23a420a88b6a053371c81451eb80da09428f4c5170a99479e0dc81550315479607280ed004d40a61b186971fda0f0a493d14f0d621a5c1f987a71c3d1e7e225879e91cb176c70648c38a2a145c2b6856f2051227e44f88c300fa01dc472489f913e249a8f1c5c108e105461d981509faf0aec19c4e118b8238423d0c2d30f4137a60558c9d8c120aa2633c5c31bd1316e0e6875098a331441ba837706da319a628cc5106de0de464e4c5198a20dc462d4fbb802a003404d4a0787fa10545034bdd9fae0b5c1628bdc8693195c1a44fb99f763ee425251e1834e0d8c2bb8200a3bf041c8eec19703e1393e2ab8e4ea3b738d401380870949476602784dca3af01747c950db834e1a5c78883c10c6638323ebc101003e436a3d8c7871bc207343d84677812a1174741915d094a05e471a80e31dd905ce0a9851d0cae05cc3eb86768ee305cc3b8845aa3ab054c0b840f38042004c07951d38b7e19fa8e8c017003a04528e7c68f0ea147361728234a397010c8e4c5c30475471e1918ebaa1530e3c85451c580ae00ac08f807ea3870a3c0e3809aa383030415c51bf9cf638b28dec05d013a46c6006811497bf46c45ef51bb8882076c8dcc6b121d5125e299853b092d3f860ed86b11c623bd41f94fa59f4a3f840d2820082eb07940ba4d3d8c260ada653cd3d06da329a8dbce81041146d627c84fd090204428d9c03303ca035a840c38b210132266448ca104c231ea8d8c2c905a60b445fc4bdfa3620b3416b8bdea36332441658be4918f178c46351af8c260aca752c4af0a06040c2758e859d4a3a128d6c15703091f6628787d8a35702646c64df7885e37da1b1c6970d990d861b08363002e166c12a4c5398d60ddc62951a982d23de27aecf5d0729469e0d483bc803f1e1c6f084ec8033006400f81109f1314047c4505783ba415a799c6931e65427e30a909e9f83144c7e04e918ab23a42769c54f1da51b4616186d09f53141c7d44f538aa23d4a79ec5551e791b9e2a986e6a34b12d430b51a38cbe1a128d0cd611abe18dc6ae519f886603fc5574ea99d52125a4fbc5c70d09230e461807913ed4676228844d09c1135e1ad84d697a72f4c0958c28a333041c8cc4b758f0e378408081f103de) (ReplayFast.packedGroup 6 0x62c7048b0315822be435d851d146908d617a8ad9046a0a2457a43398196145c28c836715e605cc17a8ad906722b8c2de8af504e61a0c17288548d0705cc57882cb01962b040f282e512a516f617a8ad9046a09cc57a433982e643ec578420d82e62bc412f805905ea2b64289820d0e6a1bac03f8485091637ec57c417385ea2b642de82f515b215c42b785170a322bd40b9837d06ce0d9411bc3a507e505ce57a82f515b205cc57f82df152215b42898af3046e0e241c58ac11606079435d803b067108de17a8ad902e62bcc11a856f0ae20fd457f82df152215b47048af909c213245108a290ada382427083fd12d908d617a8ad906de0dc456090a9160505ce17a8ad902e608d411b838b15e908d617a85bd15b105ce17a8ad9160605cc11a85bd85062bd211ac2f515b2215457a417385ea2b642b8856f0a262b0457a82831bea2be428e817315fa408c4748a9106fa2bcc1fa81e500762624203896082e72b0417a8ad915ea0a0c6fa8af90a3a16f453e802d0a2615042f4848b094e284c34181ab113e2a44024823515fe0dac1be817315e5227e2898a130ada032c44f84dd14e9227e06a89988d0715042de85e9094e29f457c848b0ada144c44f814b15222bec26e84c514e916f657a82f515b2010c14285710ade144c8408b0303162b042de8fc51bea0df457c8aff15e60fd428e86bb0076297420288628b7b0bd456c818b1582010c1429081160615b428982df15222bfc35d81e5134a147419ccaf9038b137c797418b8086144c28c8389038a062a17ac33915ea0bd4147814d067d0bd617a8afd22162bc217ac5bd05ea2b022ded07f06710bd657d82f505760ce42898fe315f200f42de8375044a1cbc30386830ada23844728a9109ba079426288b30a1e115a472c56d007e02dc26d80f091c32be42b6854109f62bfc26d84c308ae121447046838d06086c17a8339029a0b82341c147067111ae24280a086730ce453e8af10ada144c57d864915fa1a0c242848915f217048f1846b0096137a341caf5026200bc13286830e5e1bac898807f15520164571827f11c90ce657a8339052226a657e8afb0c862bfa19cc339067d1a0e17a82bb1b1208742dd85b106d62c0c3418afc8673052c54882f514fa0aec57a856d0a822bec1038205028a2aa427d833916022bf4254848d13ea041c4d44b018c0a0f4c242836b2026471219cca7d0a822c0217ac5410672095c17a8a7d160309a412d8afd15c618142ed914909490bd619c825705ea05341a0433985ea2bd419c802f14fa0a3c720894486730bd419e91c3023a2bd417a833915fa2c042dd89451b120a3c13c872f14fa2b8c375805922a601fa8e1c2f502960b44548517b8b82129250ac51d09922852580ce4116011a0e28b85130d052c065818af50ae215bc0d98b0107020fd4806c86307fe10544ab4b018a26164a17acaf1059206cc2238af705ea1b2c58042f585ea18fc57e42f58592403457181b3088e2bdc36582f5160143ee17990faa01b0b2457a827f128a099453e900d075a2bdc22381b2a2db013c0c35153891a2bea898c057024a01fa885c64915f543ee17c8aa8a0ff144c28c804120fd43d601f85150a3202dc89848e191c22bea83fc1c1030d390616982c115fd2fae72082d7058a2faa720cbf9058633ba399c2bb06791b660a281fd0db21b24720856d0e6541ce2648b3683ff13e40ff84f29c83051436581ff0db21b1427986cb028a07f472084f8a0d7131c59c503d8036008408844f38a8213cc2bc4ebd8f0238ec75e4c0198063004602501d86d6314462983a50799403e532845514e130062618c009fc3005c00e81109c8315b425d8fe10221225e72088969fc30194034900e8d0716fc34143e78dc2189a1f2c3e707c90d861db83609f6305640c34e9583b63a527c6c66f21f52f0e2458bc29e730c9419387fc85ab00d416a4f3388823f820bac03302e9232619388c8913315f444c4221807a08822dcc5591ee500ee2dc803a87d7154c1f54eb7829a470a22dc5bd08b50dce1b9901c921304ec4844e7d8aa645b23d0c3750f4139ae32d91d28f7f06a43df4dd38086374a25fc2df2079031e06384be994f18c48bd4a118aaa2842644c19520fd092e8f6824a98f7140483548c982063ada44cc5511cf922260c090f490d7077c83947bf8112454a22dc03d08b51db6286910a8ebb1acc79942a98c1202ac3b686070eba37b43df86f70552189c20480dc844316f47c6822090ab01341c48234908b32841318c7a84cf099c4228c8884cf099c63d484584b2097468846858b221a1217dc84519ce0bec610484585ea0bcc624482b998a34dc1868c2a890712142414823939e19bc4e647ff90aa208c0e687ff10562254404884524122262422c8090ab211342948161240120ae42a88230ffe11344228807111214a471281610cce20ac79c886a90573ec44154889900e22443378e6a908b105441147ff908a215441181e90b4e00842ca801b196e19f410381130ffe225444887fd0cde04042848c408fff081c44484150ffd222620a8515089e0cd48c6903b10d921d61a69037056921261138f2c904720cc42a882b108a3ec4411868f0862212439191de909321443c08e3b0f22212465b88c91005215642a882b994e20ac43a841510f121564448854a43714a41c68e24a433)))) (q (q (q (ReplayFast.packedGroup 6 0xce01981c50c76191c5a141c5969619045a0417395a22d3428e8b38824315b428981c4806705cc01d812100662a8c2b6854105e62afc27d8ee2806700cc0b9821d007504860b9803b0066048410ecef5062a083606582e8824300cc0f2821d041a095c0908aa5154e09942f0900514f10486019817300760c54065836b014e048417482ef04a62b5c16a8aec84b30e9c805420d843a0b2c019820d02e600ec18a80cb06d6098471486f11be63fac56e825915ad098618a8aad154e09661748252843b00cc10682cb04c20dac12c821d0e5e1bd436582cb05e20be2130c2f31549094e2f08de50dae005488a403384a605cc01d82170c221a0c01982610cae2b3a130c2cb07160df410b86110d060c5428a85130a3215040f282eb063a09844b082b505e6147400a8ab11e5e37ec6fa832705123ca44534261844e109413082f3156d10964a882f30d762ae218ec2f315750bae10b86110d060dac77a8ff3044e0f541758b4d0c8a2d22175c1e505d62c7458f82611fdd0bae0f282cb019615b4289815306e61d2c38a86df0ea605d4211851d0d76071459c40338596094c175842502e600ec1c5837d06d62bbc55f8ae503ca00cc7f983d515da0dcc35d8e5680670794165831d07aa00ca212c273235100ce0198aef15ca2a9c1b98e290dea1d2a18ec1e500660b2c1b586f31f92367c5778aa7044e02940908aed0d76254418e842485d7094c1be817300760dac2b8856f07e23fcc37982cb0b7a2ba455f8ae5154e111c01981e507ae0bac71446f38c22085c28b85150bc216ac1198fc884a705cc01d82170c221a0c1298b2a8d07145c28a85d50b8616aa32bc64515a116f617882f3155d0be65648e27155d0bbe0b9803b0c22085c18a839107323f241a686d705f20b2c17742f98a2e14547a642ef8532099c4a242bf9652191c596420d806a00cc55e417382e62b343238ad082e7079415f80cb05460c54172856d09be2574106836b0a260bbc17c837d070a3cbc19c8b3d168a05cc59b4339898a41aa17cc033057e02ac28982f9025e131426391b315c22ce45a386f11fc637cc544826504390be62898b3d16822b7c16a84c902562cdc7f18a8685df0dac15f80cb05460c54172856d09be257410682ef05f20e04431833916820e9635d8b44867300cc15f80ab025e131c8d98ae10de237cc39842f9965a131c59442f5876e2cfa177c51312c20df41c28f2f05dd083610682bf05460c5456281e51636032c2b68b1f05ca137c80b42ef965e1474592420d87ba15c42b782a306860fd41778ac707ba15c42b782a306860fd410682ef857e02ac151831501960dac0f2895705c2089c4a5831f063a46cc175c759083d08361778ad3041a0bac55f420d841a062a135c2752009094e3228b2c841b17847df8e0c83170bb455141738b8605cc065803b057e0c5417280cb08a615b42708513047201345638a15165905ce01d827705d62b9a030c4850c0900ee17a8ad9031608340c582f515b200ec57a838b16061aec57f403b95ea05cc5788aff059a2b0417a8ad904a601240c585710ade144c1be838b15e60fd45818863044e0e9413582f907fa00ec0e3814715f2026c7f1806115fa2b8c130895085f309ac17a8ad9031605cc5788aff059a0e2c431822716060df45798ac10a2629c417c8169038e2492135cac115fe05cc57882cd03160bd456c837d15e615bc2b883f507162c0c4318227074a0ce457b823304a6084c53e826b15fa16f41fe89f304be2b8c2ed91a9118516f617a8ad902e62bc4289803b15f23cbc0758afb026222e21d2c17315e20d9e8918a548673111c1eb8a5484d729f40b98af10bd209ac8a9823513f10be60b98af104a60bd456c8aff059a1aec431851300762be479780eb11720ccc4a8425382e62bc454882cb03160bd456c82f9001608c4021822d128a06cc53e826b04be111c57e8ae315ea2bdc1d6825285f3144c28c8339030e0be21a4c14121150be657a8a91158207942b8818b02e62bc417a8ad90ade144c1be838b15e60fd4581836715f20be47f1868285f3144c17a8ad9158215c454881e503160df4579856f07ea0e2c581836715f23cbc260865702a60844019817315e20b2c1b58a7d0256037c37886ef0e8e0d2c1a483d707362bdc17c817315e22a4453e812b1552015c05386cf029e1fda1b3c51d007626241ff8992867305cc5788a910596062c1b582f515b215c42b781ab06722b0401981e515ea0df41c583c715e60fd4581815323aa195c38287070e2a1bcc1a58e2907ae2aa417c8af68673062c17a8ad9041b0e2457a418b8a32145c2b7857103160fd41b283f3074a2bd20c5c17315e2145c28c836715e6083457b844707ae0ce40c58af514fa0bd456c80490e6a2bf411a915314990ce628c82f515b2144c8b28a910a2e14641b38af3041a2bdc1eb8ac103ca0dbc4b3420d8a2e14641b38af302e62bc417a8ad906720e6c2de8a9105962bd41d68ae3041a010c0268a7d1582097c0f2836f12a608a44a3420d952205cc57882f515b2473439a828915fa29f4095802b041916f617a8ad90a86151402485bd077e26a413b91c88b7b0bd456c8aff009205cc57887350b790ce619c8a9105ea2b640248af513521cd614591c88d072bfc2dec64515f908d62a084a8831708d457a8aff05ea2b6428982891ba6) (ReplayFast.packedGroup 6 0x163436e8203066a26f44eb866d1bed1b76103858d066a463420a8a4a89d702d41b984eb04061b72336c62f0cda3a944cf46dd87fa10344e18e81136919b63af87650f0e1bfc06644eb839a081c8b0858c89630904744916e86e702d41b9820313990dce05a82070b1a07342588a411d9e321c3918725133e1e0471e878d0dfe392c4f8819708761a3c103858d064e22444468373073a298c1a180cd14da2bdc8d591271c6512c605a8afb1d022cdc5164373832e1a3c2f7850f1c921f6c3f18de10f96283c0f58651140629b2153c34314ed05961938aa682c70c9c06640b5816a058c20a892c82c702d451a8163149605941fe8a5d0d1e06546fb842f0ebe1d3c57e4165832a45344ed4163882a02d2066c62f0a12040c2758b6b026902d651a8a410d1e248c0ca8a711122223457d80b5040a163448790971b5e298c4f88a2d019a267c4648a6d083a239474281b306aa0d4c15682ab20c1033634782050b1a243c531909713e2076c448888d019a29b48be84791c190336193862f0a12040c06687e50f9e482c6c940cd8faa1c0490b85b8816b28d457d83d514821a3c49181950ab229c4447888b139a073421d8ecf0ea23de4390872302ca058c3c08e3b1c7a39246c990511dd60e841ce8a630cda19a42f485eb00e2090c1b98d8d0e961d3453686eb0dba1edc083807f0962033415380b495ff1c142fe44e78b0e1a3c2f785051c9211dc3ed88610f0e139a57dcb4b14a52bde8be84791dee280251ace4115ee2bfc20a8afb13b6076c768840d1469388e061854c95f72bec4964e0d9dee329a57fcaff15ed32868f88e1e95ff081420a892d2426276a57bce4112462bfc2c68ca1133e03442868b37145a0d344728af7139932862c68697111a483c4e681a703b6379c7688e270312164c516905d02da31c257fca7115fe388c538899f0c3e43dc3148697087e224444689231c1a0d346ce8a6d0c6610746f78ed117e606cc15581dd1f1e009c82d8231227a27c412885f106420f0c32685490f8a328427d4d9da17e2d267868f5a95ff43dc31489230ab222444468e23039a38341a68e5715fe27c42f88b4914da3d6c39187250f021f2c79f86bb0c992d264f890f70d2e10fc3588891111a12cc7c7863304a20f0c2a285491cde369c70f80fb23e22d246ce4aff869a43dc21f8dc7078a15240d483b904922bfc2598da71d1704f426f4aff9dc618d451284b515fd395e1a6843f11220c8418d89f10366426c1e2822701d644441c88bf323b139065a58a53082a297229bc5f11d3214f429b4e29878a0ef41e08005050209ec6944e2791222234287850914c629b46d48e8d021a043c28c802701da3b62711c2051399387608e82089c1b106c5164de38972185a688c6930779341e7da82e2994303ec6f08edc991314340688af781fe2bdc7c34c878876281a641c59f0b4a18d25f9c5730aea0fc25f5c5ef08ee2f8e1939082969710241fe8a70969301f45314681820e1a0259bc40d083629c258dc0ed22a92c0e1a686b120512c061e287ea95ff387c07484de81c7038c7594afd873a0d0c4724a77885e0e72534c5451ced267e5348a77082a267a57dd0df0b192be628780ff23022bde6f18edc95eb2bd416982d717c52bd660982d119692bce12e8b7e84cb09945d74a05818e0f9242fcdfd216d1fa642f85bd0fd113ce3178eda818701a42a0857909e6030a22dca0508b52bc65748827904e21dc20a887095d32ba442683fd11252ba61ff8409105d0ce61758ae885df103c17742eb85d60ce232bc913082a23c20b6c65702da23da574ca1f145e10244b44ae7898e3002572c5131f2a45a2571c44f08a213e43ff4adf95be2b8c15e82cd190d2b8e64882c519052b7e16482d320bd2b761a98e04856f02ec15b4ad988a641ba56bc55922ad2b4e0e681931c3a079a567cd0718b92b265f582bd059a0b2c5f94ac1802e002c0c6415d82ba078255ec00d1f852ade2a2854307792abe18a8131024a2f4a556c58f1df12aa62e185fc950f1fac87b834d0bc22a1a553c62f1d492306460861f11892a961f68f8507e52a462ba81dd1c461382543c24f04a21a5c8d34a7d833a462253cc3550cc909966888265194129d66d98e7c8e1f05a43878e4c944b1ac41fb4a21864628562178e8a942738ec64481610b7127e62f7850f0ca127d60c48fb107250ace15a8f4b0566077c2bc49b9937227d421a843b138127d68b589ba93530acc43582b4811f0f2c04749459cf63a0a3f4ce250fd238b2474cf731c76285a472c4411d2923862da803708ad230e0608114916716c41348d88913f18bc47e4855827e3e4a1d7c3af0a991fde33d8e2c8eb33e740c4473198a6429c44b4705a2f61812379c00b1e1d1b7e07584de8daf09241e0465782de059c49143f9801a3b9a178c65707f2102417846838d06225a178c3f90cae0bc4358841b143d1a0e0e18c508caf0bc44b483f905e21ac4201898082db05b44c943f987f20bc44ca415182a20f0a2dec5c10b7e38921fcc3f905e21ac428ac40114a9109621c8a0687f30bc45174339944a0ff44b942f185e20ce44b986b107fa289219cc6b105d60bc620782f0863b019c7cd42f9886610ac4e2415187920542178c6b105df0fe488342eb882a0ffc4b342618a3242e2129c33920e62d0210ec3c70391071628b85130cf9)) (q (ReplayFast.packedGroup 6 0x5a41fe811d13d20cfc2f8818f00ee1f84388871b0dfa1cdc099826f03ce086c10644b194b614243178103096227a41e2888b185e2ca46a9824903ee1fba258d095031d0c461fe866d136a28e20d6c323081a06b44db811d0aa20c4474089bf0d1e10bc22487630f021a8c2f4916f1c9226b44e983cb2356045c4ec8509020630ba188ce1d035b0c940ed86b108824464101811d081a014c0d688d5034e1a5c73c8de71226062406181690a9a15b45618acd1d0a0b6c28684df146106b60ed86b108824464101811d0aa2014c7d2892d1d0a239415682ab18820c4450d891710da0d541a98169096224ac5249061148a3eac2f7850f121e1e4c0d6492b90da18bc7528a471252202452249298a122faa404ceff1e4a258a258c917023a0f4419f89e518ba01dc7ea902b1f9e481a188c343125a0aac15185510d1e12c41a983110e83065451043118d1e20242178df714421d7c3b181910e821e0473b86a322de392407d85e9121624a41888f670c5e24aa258c4b1136b10bc4da4c418afe310448b8169169531062a8860f8d1e183a5f1cc41187e2ab4844863496972efc29e8f1a966f014c05a4a799e3e14a252ccf6d07e51c5e2818716943b14245f142ef85de0baa3d8c5030f610fde35883f6916700bc45948e18992238250bc6b314f107162df81c494230e1484343eb8afe0faa2b3c3ff0acd14d61e58534924f10fc49349c58a1e284243cc44321b521de2ac921890b70cd48ff476d8176444a32bce35095113c632f830a89d302f488942f984920ee210ec6b30ef503360cf821c80a7014c1018207082a033417c84f1066a060427481cd231a195c741876d148d195e0c0852908a627743338a450bde143c79e87230f5513a619a81810a52114c4ee8667137e1a3c32b89d31d0627542c1850d01a210bc6fb8dd50ec21d9429787750dfe13a42678d972196276232bc68f066a199c2aa860f885e3752278c8bd22c6234217cc20705f20cd4278918d143913c6101865685f3103446640cd882a014c10182070a2640ec06684f103020f1c2948f31111201c43a5885707fa295c2f782f923f113c602980cd0e9904e605e84dc819b1ac41018207196e144c8db90f7087e1a5c81d819f0bbe456c59b835b061605fc0e183c100da387c2bc860f09e1014e029866d07fa105402980cd035228e2066c053138a105408e8209019a29643a6850d066a1a5c22181a71b9611d42748a5b20f6120452b885b01a2143443b8879066a365c09c80fb00f236ec8fa8a56819b0cd408e874d019a394c2138a1714723d3c2af8a56942f3834233887710f2144c34b81a71b96285c4f489bd092a23a48c74a17834e1a5c1e2888b0f4e09246dd8e371fa6030a066c5130ebe1d8c3b2878723fa285c37f8a390bde1a5c0d38a571d1a033452d49c580a62714102874a938b014c20a866d00a60ff490989c4942f1e047b78ec70a61216e35286fc80a7014c08e820903b6144c35884410af23d7c88c885b199a12e425d8a171696002c0c191bf0fee19e472c8a011c612d2e2898579097612e47cc81a1021e39ec5a54a178a26285a666c1db0d621104744485b8412388c42d405380a6082466688d51cae10540d488a09caf10544684e238882076c35885131cae39bc55b4ccd80a6216a50bca1709eb076c3588e7909ea43da42dc20910b6285e7d188e490b71ac40ed85131cf21a5c0d38e2280a7081402984150352458c48241a9a3fa285a029c2051d2e014c20a89bf22564532029c2050a2633340c8914d0a2633340d181a9087e453c20a890510b624b4888905b0306014c89f89d3092a26b274bce97242612c250ec40d14393a5e10286569c7f065c71f8d949d2b19ec2318e249d13144c8754e578a26076c3588579096a12dc22091191ebe38340d080271cee01a46e58fcd08cf19ec2334e41870638b2713c5bd0bf538360c191829b5f05e482b44ed8e421e242764d9b9cde120470f4ccd869a10fc34b8dc7137a0f0a5ddc513096639bc7c781dd01c644e470f4b738fee16aa5b5c69922ed2d2e28980c30fee44ea59bc19f02a305441de42478352091c1df4b038212369257ec17f2305289670f80270556289257dc62f221d2ade8e88d9a954f01a427b88c28a5736f429541e389f61ffa099c1cb03c604cc1004875878a21d252ec3c521c9292e1a68def07722adc15685e31ff928d60be82310721283e4de83c0940715c410049db848233324ebc9bd077d274627184df08be3c1223fc4b31fce094423f85e10d0d270e11390371d2e0e424dec54d0bc647aa4dad0d11e4126ae0d487ad1c3e4472496c411082a218a48dc42f16e5023e0be808e91d3069c221869711160dfc1e148d588862352340c5050d0123560d38b031cf1223e2bf8e4d17760faa446c29104fa222e34b8443207121662ea8fad1c0d0fde22081db07ed1bae2cd86ea90af0ff420a89c48f6f280408b43138206142418981370ca208fc03890ce8e9b103419c474b87fa105446a46eb8b4218d236ec55302d223a2336c3fd082a246a32bc40d082a26da275c61f0c9912c6206865686e7161488f40b586e602d427582070b1a1b74336820310b2215c4de868f085e37dc3af87630e9e1e042588e49135627448d585e90bf214c435186670a6628841a18e331dfe280425c8f408cdb0dcc05a84eb040e) (ReplayFast.packedGroup 6 0xe627c5cfb31f2a0ba22e9c5d30fb51ede00c903d0f6d09d62d1827487df059c2ac83ee9f0b0c9c6874e21912e38846294deb97e6136a552c0891bd50d7e5528dbd1c3e009c1f8835f0db93de61cc815907253dce44590f71fda39e20d7c1930e4638ec0d74ef18a1e3bc27b1c6b11c3e0fca7afcb571f153d6639b87109e9b0e2471643ef9d3a0fbc76e4f49884e466a552c1df003a2a92450c04111413ca60108015001a00741dc4e398be20c8469a4e058b021afa525c1950b7238e41dd48dd9f4238147ce406b80d64272132c5f104c90ee68a788dc836b064c0da424b8cf2412a10ec34d0772087400d90b2843b37bc15682ab069a087452583910726060c0bd867b0495292e6f782ab229e08c411987ad149509d62c8859904e93c96347854e9de30ccc7ac46758cea3bc2047cdab011e3f1a53ec387070229f26dccf05090236e278fc90d14853c7610c82130725341e68382e89e3718dc6964f138432165c10985a90cfa0e4a787c69106152a961558aa49e0b144c7374cd1956e334277ec61f145d3be67db80b49def15047374ee780a62464769c40912493b1e0298ff09d67014c526840914c93abe0298a6b1d5710245274ea580a628dc2048a429d430e5c86e83948d6b10f435a4d9b80a63c8451e440580a610742028a548d6b076c35a4d1186a2344213ace3706c6184417140d783c63e62015c02b01ad037e13a80de889f113c6cd49d1a33a27420ffc1ff09f90aa616382a8834b402412681a51ced395e0838e5687ef086410b83f710e13a5e10b8f691b752a1e21f8a869d13188418d864c8e731ce43f34e758a1e01e43c08ec11c7612444e2490d8d1e24323d2c1070f4905f61e3819f02fa02440e44a318a36014c0b48a309cc707544c047a588ee15542c481970d1e3ea43d249a39346014c5374943939e014c4a14e578d023c347a44e439e263bf271fc0631b4d2d2e2be8b4a9c6b14f47244e238f8602746cbc05f00c6372a6cac053081e25c20d7c55302d206ba4e6c207115125062868c0e9103014c421483f9102014c41f493b939a014c4a0493780a624da469c8d300a622b2451c8bb00a6228a46bc9c700a624ea458c8d700a622c26a9c5551ce93336286850f14bd319e7ab83ea98bb07344e0479f8f3e147a620c5911f2d30462b8860297d70834532440da0ee10325e8c9291321139e31784e69703452c5c0919a96f71a3c7504b75a2962e048cc432b80a60cac19a88a6876314245ba43af87620eba5b9c7c90ca5125e2f780790a1e125a5a8ce6f02352d2e2c0899e966f04a40978b50959b04b45e848b3816a264a186c307061a2dea228c45117b204b461f402f805e09a4246901511651146093811f18210ed61d983b4827704ec8eb41e3889e11440f14a5d8a8a072252dc27718cd296632d907494af0aec15a4a498a96390a523c45d0231291605d82dd1ed528e616f8f2a8f6b017c3da40ef857603ba518c16d12211cae8fd872a943712cc7f34a0b80ce21524f4c0a31f2527963088f1c93b306f42a6466586fa1992485c0c7140a242a4eac9051329274e2e18e069387068410040df8086409a06dc0db0002037a237c48508dd26fe08e8110936f02ac16380dc936b18444d6c2db1ec5258e0178fff116524b603388c2876b0ed42a640d9814e048c06c42cf806e0b3c26488e10ede037a06cc487098a16bc06c40d7814e047c06b492b8206264221ac92b130210d44bb492b885610bc4ba4917864e0c9445746138c264702489c89d123a01ec48348db922603fc08388da922722ec08189ca921703e415c49058cde264a468c9c90c3e273a311c8d110c6188c4d048d18c42282a466c0530b06161453548c594a619bc52a48bd80a622ec06889c8914306148d6909090db28447d044f189e238b2274c51309d1219e0f48e1c90af24a453247ab922a081c46747938f2622fc03e88d68f2701e403b89ea8ea3243c29e88668e9b07dc6d1474b8356082236ecdbd14b11b5e02981b28cdb03444f644b18d321b5a20ac34308231a3c0ca8a76881b1eb483d43fd8cce19bc4ee80b487430d344e14313916e142475543118b7a17f2121c6af207e06045b9420d8a1e1a920ccc243033107b633390ec833306641d041e78afe160c4cf41ad8d1e3752029c1ad040e014a0d6cb37035a079c2198e8f0cd9079e02981ad040a215a029c1ad00a61d2a0d6c1ad040e014c20a81ad03ce073459b857f0aa210344668e81086623443478d951c7e1d443908343118a36cc1e584111386218a0f3c1ad082a014c1018207117906b60d681cd082a2cdc20681e7241215444898433064a399475781910be2371c48541e7839a105459b8433225607b43918de11c761d7c0f38df7122d079e2a881691d3906b620a8053166e15fc20681ad21ee10fc314820d040a24144db8169069a0c945a58667125a3b445f98a5d039626b42f887e10e361f240f391510c9a032c26384df13a9083646688d5117906b620a8053166e06b41068311040a26fa188c6dd166d08361028904835b228419289b511a1014e1918052831f18bc189405380a607342198e630f5504ce2878ed280a72cdc20a81ad10ae0c8c101857f00a60c440d3869708860ff4496874d0cda05a45a58667096204cc1e28227077a0e641a78187009e01048708a570bde143c03c8e288267))) (q (q (ReplayFast.packedGroup 6 0x1b7e36f807299033e2c0394013802601ca3dec2bb0f790d7e1af807284eb09d40394895912a01ca633cf2900e50ee61dc8072843b08740394c519d4201ca35ac2bb0d692f8689f8072836f0aec0db4bdd85763c22572c2bb15c92eee15d8fc08dbb1b740394a35946a01ca1d0c3a100e5219643280729707465c039485190a201ca58dcb1b00e52de615d8f6a85670aec1594b63a21a01ca4d4c2bb13512c2e15d902490932124039475785761d5a57bc2bb17050f8e15d83e28fe70aec3f94ae38576379a171c2e300e52b7e15d8f2a95930aec7994ac3857634f2529c2bb235d289615d8f4a847b0aec11e4a2385763a7a500d09b00e5200e4018072939340dc03949c3857640624d5c2bb1de9258615d8de492bf0aec8274039857600e2471c2bb11c5257615d8a2292b70aec6fa4229845201ca118c23100e50b7616e807285bf0b7c03940ed81da01ca16cc2d900e50b6e16d8072855b0ab403942af855e01ca072c0e500e5089e113807284730aec11c433b85760cea158c2bb056103de15d80f6845708ac0394233846601ca170c2e100e50cde19b807281c3038403940e781ce01ca155c2ab00e5255e0d38ede85d32f7c174807292ab36cc63340eb81d601ca4a9c149036d25161a68392927b251449e8d30928b0af41668cfe927b0b1467649318a92151c4eb4927844e0f141c848ef8c2216aa009c0131ed90d7e009835e914f004c6dc489580264792448c0131f79023e009808e8773004c1dc488580263a5a206c01308191cae009872a9103004c8fd487d8026270a36ec0130db914ae009852a90cb004c512480980262022431c0131775214600989aa9087004c650483b80262bda071c01301c520ce00989448117004c04541098026042233bc0130ced068600981a09043004c722481d8026249a40cc01323b5205e00991be902b004c65348138026391a405c0132221135e00984d6900f004c7b348038026416a3ffc01320c11eb600987ac8ffb004c81847f98026387a3c2c0131dfd1b6e0098a008daf004c73d467f8026396231fc0131c6d188e0098dbc8c1f004c6dd45fb802636fa2d5c0130b55009e00980268b4f004c7b1433d867a0b4c16b8be08b47168c16482d31a61168e65a82cd191d167665e82cd192916562a484a48af7106420589948ab7290c30f8a3c8a5b2724029893c89ab004c2a280651c3e375c013444d8bc60efa218cb0b0f0a2b0a1a0c2df1be90cf665882d1181d0cae020917280471a5c10a82190886069c1e140118b52084c01180110b2e086440e832b030a19fc628432b903a084c10c90bb0d050bce0298820856b084c10b80f283c7085c109855b1ef601ca079c2e315be01ca012c58f1f59008606584d48037004c10b8f68802732042ce859500262de42fd801b10fa225472e88848037014c2ca859d00262de42fd8c8110a2210c30f8ddd1075004e0098cb71902168c009844d004214a4712852d1b0e0e1c1c7833d065606a415c801b112a2214419861f0a1a0344607401b80a6437c472880a802703cc3ff844d0026320400d90b5208a2de4870828d0526341a00dc4311902014c2ca87ff1b6e20ec64081e30862014c00980250042006c1a0857b0db5078e440843081e7168c640802101e60ad47e881e3028a0b92079cc8101e60bca218c89523c2320444285950982169c33e87ff089a10c430f8b7921c236dc79c9045052634e2218c891225e21f21a0c013004a008400d88510cde1b6a19ec80700a6200a195c7f900a61ff2179c1e315c60cf477a82e595920b9403942e794a6293422a8a4e8367014c219893283530b9c5ee807280eb1d8c75d40738dae01d40d98073086624c2039c20500e501d603982051262218c0d98207081e23bc4a983ff0326255c192910500ea072c768895480e706cc43181a912620cac1ff840f12ae254c46a895500e61544337860e83532584453407590c61564039866f035901ce31f834100e608140d98053114d01ce31181b30c7e0d044318053114e081c477886500a618fc43183ff12ae064c40b881306d606a44ad82f3230a2d8c74f807500e625548fe87231b22074c0e88008835310c433380530ab2064c40c8341114e20548fa832508662dd40d48dd512be2554344840c886338b40b0918505e738ec3b1870b0e9e3784029886307fe255c74f8955086246448af82f316f50d067d583410c471b5c49843418406144c7d981b300a638744ad8f030366014c4ae811d10c6188c19a850d1aa234ac1a0829107fe0a3c4ab8d8d23753c0e0d980531f66256c08e8f029f6706cc02988ef0366218c2f7850f066a1d4410686bb16e53eae0d9811d00a62586806896120ce25524b0c86303d2014c8db8865881e254a31fc1b300a62582088c3150c7e31f2061c0c3017e01a4088485d80a626720a8c697033e144c0a8481d90ca014c40e480f90ba014c4074f6d842e3db278dc9a700a624ba699cd7f1a5234c431c8d329aff35fc321863d1a6d35fe78d8d2a98fb31f432086471afd18fe31f86491af131866908c610a3a34d26e1c0c11e96370c2bc47bd97be1ef456f4e41870a39027d4c6bb1ae53e760bf90f88e33073438c8f80835f06bc7c04b0395c62c0a356c6ad0ef53e6e61e8d5f05ee34aa7ccc04f094a42627cbc0ff020624fa7c9cba306da2dc23b9c7731552) (ReplayFast.packedGroup 6 0xe2424282df05b2097c01d44bf952e062c592443188622a741668a9288630b2c16b8b1085db03d42a082ed20fe129a176c54113861292092c2c505862a7207ac971024a03d42e382ed15ee2c4472182d719562a4a176c12512de03d41c582ed00760b6458342ed92de03d4092822707160bb48108b0685db121412fca97164a2cb40c5c0370b6a132415488e0824b25bc07a838b12e2049401d818b042643d42a085430a8a0bb4423418b92de03d4019838b152d04964b7803301ea171c6558a9d0a2e150425188ef0c762a7a07aca25031603d40928a25195600ec58a896f057a2d341138049124610c4545825f06fa2cba12fc03b0ae215bc28c83f516420f741768abb1b7e2bbc12f88c1066a279a218c0f5024a2894655803b162a084c87a896c81eb28944918541097e0b7c253814901e9049609284310a262c4435d8a52824b2894655803b009225bc1098125057a089c59c86bb1a3a0bb4558851921ea36fc5428de715d5062e10985190a82129425189c3190904965128cab007601244b7892304260af41138b8102e6147435d8d1d024a43d40c541258a3229ec6a48125154636fc55f8de784be41b44f94d4991820cc446f4d1d8a32150464284a49957248c7ec4b81944a25bc10985130a32089c4b88c8517021632642c08310052e06199833513e12cd655080331629294e4d2805314e12896491851314a6014c4b98ad10d7629c4535825314492b4654e81e515a1294e491851314a6267c4d28ae104a62a72570caa709921aec59d4aa78d762a82529c96f139a12140b98a53144a25bc4918173090a273452986bb151b094c4d04a5396762a8401b88e10b6a132401982a908620b6401d49cd939a2a340b98a5305ae2a82546c513134a104c4c949cd92e62734529c17305ae2896546851d153127362898053083a29c24b9cad503ca2a821bccb2f06f22b1a4b8c541094925be2a084a50a8246c4251496d85da2aea491c56d09b523fe491805311fd25ae0d9891092cf0c648214965830214a2453d187114e1a1a499c48d09123022453c8a7018523c62a285410a32379a160c2c1058a0b4c64242c199f20b0465848a9981e0b0c67c481f903e2fc416b8cfe903f0b141618c1285a330641688cba90372a741688ae081f3144c07c42b1944a0f9407cca2514a603e41584709836625a2367c11d01dd158e3d68eb9004d031e06380f285d7047407a41b380a625cc175856311521c2449980ff03661b3c34b843f21ee483c0cf881b0a1e14244b5896f20f63a344b885930cde2cd240dcb31186a1e963b3854c8d9f014c2b188a90e12440c499456380a625cc029811d0e1224cc40d881f064a158c4b285671399158e02983250e1206cc2b1811d05e224cc40d881f0022081c4e6819320c61564209896722962dd473289ff087e1d7c3b1896f039607440e98de11c760fc48cd918506b604140b0802d0db60c2c36785ad12e2164c394866f1a92089468e83d3050632aa2b1c56301f6014c38481b3023a24cc5c089cc8ac7014c1928709036604744998589139a064c831896722962dd473290f70ebe25bc2b1896510ee11d427f470980a6080c478870912ca00443d28205115214342878509212e25b44b5896f128e11e46d4917d107607ec28b86c70a991e9602982030e1225941e78339085e11046a24709840a0bc478882ef1cf23a14553869700a622a419a8443034e080c6e5897311e2383c2a689710b2619bc58a8b2f0ea21c2414784a912d50d767bc835c8ceb15f433a45078a0e1e92571c02315c5249e7ee80f28af7014c4934417882e15ea74fc13d240900f601e91169b7f08546df48ef842e23ba74bcf7b05c139ee78e80109cb741c40084dfd8432197c2d5418f864e063a1d0c3c50741090e35682428dbb453c36e444f8a82113a640cf750ba12f7e29490d71cb637f45ef8c809cb319ec40b4e4794c201e4490499794c2014c4cb4e459dee369a721c03b057a0b145884e3f816a26221a4cf0b069138de1a98359079d373e08e8dce9c43014c20e8417145d36de2598db6935f15544d74e1f9336014c5324df58bd21a826f3c06f004d379605e8b789b87314c44b8f9f03113656789801092272ec41628b8a8f271e4c4894adb9b2a2b6c1668ae09b2b0b241698b1096bf263420d8a64955f28944b091b48e631cc40148aaf16bd31f60298d9513492d7e63e8b5e939b27344784bd38a923cc47ce8cb689e3070c716838109e12b366e18d2a8e632f4c566435d8e6238841ae88969baf0f4c1a683d096df375c16682d316dd375e5ce82c916ed370e1698c8c99b319e44ee4bb999b232a412d8bb897ef303c1668bf69b7f02dc0338026966f1fe41fa4aaf966e2abc0144dbd944a15e259bcaaf166d23be2ea88ee9b77288c039c34d00e536e651284de9b6f3644721809c9b23017471f4d89966615326c3c63f0d9931f6094812316a52f4e0938c7c959b2f4c0988acc9a7b3ffc6c44d33864e2272683ca1b04a933b634b83c289df161c277497580a625d265bc179004d329e77388f68847259c0298a1e8843108c029842098fb2abc5e9811f17ed254e69c8d2f0c8634d2202c40512a5056e2da815a822334cc088864518f9254e4938981080e2652493c41307f6262a15dc2bb12a50ade15d82b680e7249c0394ca185763f2a647c2bb1b85)) (q (ReplayFast.packedGroup 6 0xde47378cd086f30d9428987fb08ce3834176824b0d62076c220852b1cde21ac34a81a1203e38c21b2c39b04061fec28982ed237623942208fa310d60d9440b800b021e035a1b2c8af06ca16341b3c20311be3c0407a43658d1e199c45788d90406237c07a861f06ca065420d88d30776232c74288e503ca1db41c08c0486cb0f54176c15b115d03c638480f114560bb410388cb0a1204e45148341040626ca09cd15d0a260044741845d1c5605e40e084ab103216fc25b8f4702710d062c180d10e2e1ec40b0877f14f10bb610388cb144e03c44948a2a81e303c457e82ed145e1c2428980110812108c1788f0f089e39bc6d3854d03ba1352176c20701e22bf4008851303720bc419c844f0a9a1b1c45340f1945e081c465870914521434068861f05da11e48ae8c0f01e23ee45ab42ed840e232c5178a290c3e143486a87e91ae50b9e6798d5b060e30c2167d02f0b250b0e134825d17090aee5c2825d1791098e03d802884c331fc65a826316ed094e130825284e30474399426185ae0b145f6425399e60b0c60242398132456211bc22f05e1056e029815a846b014c4a18a4314d6321c46f41e7924e062e30880f282e72134029889282b7234c20488de827f22b41ff88ae824b100c20d898082433e8432f8473061503d644e8053113501be02e8026809b1c8c6c740398072052c39982de807300e428980331bf615b4270899f04a62a6454e84c3153500e6289851900de013407a806f0242144c0198dfb0ada04941c2803909c2273416c803b027e056c35d817315322b2c0f28a8c82e7387c89484551d5d056e550897303ce2cea09fc38506d60f5459786090a2600cc6fd86bb0b66108470f87530eb637b43708c9d0c4e02ac22a8a98807303d4109804905be0b1401d87bb017600e457b88f1027e291201cc0bb0f760b7c02482130b2200e415d88f0824b03d409282df15be164416289ad0075049607a8513006637ec09081250b8e462a092c56d09c20de40d98efd145103d60378513006637ec28b80f502e6171c53940f58a261464026c04d07060632037c121165a15b428980331bf601bc27081210ae215bc07a82710f7600ec1fa8125031642a411a8b2504e242a42b785710f760fd40ad803a846b144c0198dfb046d062e3dd803b024a15bc2b883f50ada144c0198dfb09c2048454b8513006637ec0c58b2503cf18242da8037099226dc4c789850dee0ffc1f3418b8a2600cc6fd805303ca2b2c56283dd05cd03d607a856d0a2600cc6fd806f09c215c42b7818b05b200ec1fa823503ce08de54c8a95154e0f748694235809a144c28c838f0319079e2b7857105b20fd401d81210ada144c0198dfb09c22c940adc0370992056a0c5c12100de08da0adc0ab1d5e26dc37786f71bda1b8464e815b07ba1aec59040f58ada144c0198dfb00de138409085710ade062c07a85c71caa00ec1fa8b25152e13245638b1703ca08d20c5c06f02422a5c037856d0a2600cc6fd84e1047203d433381210a8615141df82cf164a0b6401d81210a2600cc6fd84c90316079c143826083cf144c0f3894f00fa2a020f3c05303ce05a43f68a3c859f29742b68513006637ec2708b2509920afe47d8053123d09865928a811656122c25f4239824208de16b8a9680df08e416f8049042615c42b785190a8215141fa82370f7602ec2c8802715ee1d5c0374239847200ec0908b2d058a0b7a11cc2df0092084c3dd80bb0852257c2c88af711e10486090828305be32841be80490472164420282378ae215bc4d683f482430484289851904c2459411b42618a2e144c4fb42378a2600cc6fd81210ae215bc28b851901ea2734130836505b208da090c38906fa0e2c07ac5710a2600cc6fd856f0ada13844e682d900760fd407a812115c21aec4b98b21046b0f744c241218a262b4458f817307ba262207ac513006637ec090805314d6295480780f48243144c0198dfb2252262c07ac3dd163100ce15f803305060b3a019c0f5057e00cc4ad8289051608d2019c0f5057e0d041c5837d0242144c79782130ae215bc01982dd01d600ec1fa91f705da2c7c5a083dd11a604c40948a8921ea2ae2176c647074900ce1a082bf07160bb40908b350d762c4415f834107160bb459a81210d7600cc54e434181ea014415f85411c121cd44b642ed81ea014415f85130a320e240c642cf81ea144c797856d0682137a12fc325064e237a090c0f500a215c42b782bf108e1cd4145837d12b6248c090803b07ea0bb41b38b05059e097a1b3c51301ea3cbc15f88470516256c17680eb05160d9a423c0f5057e1504423895b12db0a24254484781ea04844238b0f167a191c5a3484781ea048442386450c922d02423cb0d0c862c4215fc0f5108e0afc583812185be0482491c2dd0241211e07a884712b60a1c4b68b06908f248c423496d859a2cb2491c0f512b6248c59587331652192458349238a823e0a460cf830411211e4238b0705be0bb2423c3151a9d0d9e19288df063e27ca167c053059d0bb628980f51e5e15b426f42cf87ba295212fc5710ade0b7401d83f507ba262a07ac485124625bc07a8389071e0e0c176822704be211c5838b25165e2c5c35d836700760b7454b84c914d627ec029832f059d0d9e2b8856f05460f741fa8366908f25bc07a83891659097e4b782ed01ea) (ReplayFast.packedGroup 6 0x1544029868f032a3b341ff87db13061d3c15388e48e2f1c5c02988f90406235a38bc8d70e2e014c28991bb101b0ffc4c1471780a620dc2898205116220343b18e53084e0ffc20789830366076c742886b0d62119c70686f70af218540d087170b39203610288b100a606ac28987811c7647f429b897902de069c34b8443118e0f0467683c505e23e843e980251e211de62a0893082df2034029880f13da05bc4f586051cba27ca0b7c80d00a605bc4f0841b13e505be406805313e62034029880f13da1de40b78965040e222445f89e30406321c4d3416f92962034029880f13da1de430f91f502de1a5c863880a82df203402986b1120e203c4f183d123fa1c8c76789a7040a05bc2748c048ef3203402989f11066203402989f1205a203c4f685830406269c204877913cd203e4068053102227cc2c288a5101e02d4816892f0406269c4a587798b12154428880531d02278c34781971d9e1c843918db30f0214fc28f869b08ea1de2497c05313e620ce7808906901f203402989f3114a203c2898e8308ba38ac2048181070e3b5c4f388e50d623a6c104808310652296029841b13c1204640888a5067d2046406805321fa18144f58811117e22964068053040e241c4f989eb101e3b1c3588205134e22944f78b490d0122964318f010169204628783271a5120364a58811125e28944064811929a254440888a51d02103c4a348a5929a204410388a520ce2522408c1e910220822512c20311db23946eb8f7290232534192880d12a2081478d8433040e103c47681b3032643c4768480d92a2252c4a4880d125e1a3c4a6820311ca23b41a18195040a2884452480d929a2034408832520ce159c452820711d9252e4a58ec7129a0ffc4a84a158a12264215bc2e9056e03ca4b8cb5f081e387a4a4c94900a6278a165c971059505de0cd8177039127ee729875f0ec637843c08e3503e1273e26281e50a4127366a58d51099230024d6c6d909f5262644b8d8b18a525f66e281a88c4b0304312464592a635dc3228d7a857b25f415e8b9c92fb0b141668b8892e71fb45ce497185ae2fda165cd2b0596303a4b7cc2b058a308a4b6c47b1101259e25a88088eb305543ac477f84321dfa4a5c9e700a6252a4a7c0eb067d24f625086049137017409d88c305c9184e35886128f4b1eb41de46f7888221f22cec2b90cfe38c229ac2ad01de239228ec05d1f76045218cc6c70f490ace242903281df16fc6fe40cf8e6603bc49188fb00a610747108e8114860b9402989cf11be033c18c843b12ce2fd470580c1155d03be39986b10dee2b6c35888fb127a02ec077804b17ba2eec05a86f700a614742ce90890565147682e85351616226c28e8c8a927b03cc37bc6f7148a2de472180bc9247080c47dc6b10412076c7428dbd088215142a18ac91ced23c60ca832514290ce619c82ef0249206e40d82d305ae2a3a46ecf9510411d5e5e68757197121163188de284d331e41348af316e109a6134884491b32ec45d584c916a922b619b82a080df00fc05b806e915300d469e45158db63b8a092c1250a2a2652453c6d9187d22767be82249137318c1698c4e912706cc078485791520b5c1628bee909b0d4c013482b84ba331217dc2fb1055211e1658b5a8fdb0b3416b8b528f770b1467542bd857a2e3a3d8c93d059a0b143218cea8eff0e5c00843838706459a3b6d0ad14ad16762ce90a28ebb1ac4561459d85a616723adc2b91b3e3dfa3abc25b19c91d4e60084c515ce353238bc6c71c0519ae0e1866a8def00e46f246e18dc2190c31e8cba8dc332c431b8cb28cdb17bc2aa8dd089e313c40e78c5c89e3398c49c417f82fe32da20bc25b17650f3622183cc85c302f406282e0880319fc36643ef81b637fc6f443cd834e33b21ddc0b512f90d0614883cc85ef09044bb416f8cda22fa0b3c16718ca0dd464c416786de0db462a4151945e26540b38a710b2641740b7815113460bdc46f850918e2062455e8ac10406250c0898cc285ef2654517816714e2081c10289251d62250a0b3c99502a2268c0b382070406237c4a1834114d604e442b4167932a28bc2008a5502a20bc4492816705ee290c21f90f72202237217bc68f032a292c1dd84270cce23720a8ca2f132a1454517899502a229c478f8a2f132a05445388e871b661f7482e859305e205cc21f869706c61d7431890ed13e6105c63382f71c3e11e43ff85190346153217bc5ef1cbd054617884f10a06250c21f83630c5228bc4ca8173082e054449288dd02ce1564333820915ae3a741f788630e221b9417b8a6b0f961f9c86090ed0a62387c4f985e92179140e28981db1e0a13d220bc417145d13c62818a2f132a109c220894315ae13c44924503945e290c347899505e213c449288dd02ce06546d844f18406081c46f89431486265411a879902722fac39141518a26067c21f8daf20760544633848109e23e7401343418a060d0232fce21082e1c22313c7ad19d916ce01380c5818a376a2c8c7ad078513867ac826e89ab43a42bc44c38afa380225fc98f0a022642214c9210a02247a201c9a30a0a387a1f3cacd059a0b2465843a58a1224fa1bcc8cf0a1228fa1b3c5090a1e29821b2c8af0836237a0adc15b0b1a0d9c457415b915e0d9446788df0836232c46a815a86cb0bb422088e503b61ac41cd851306ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34a2328cbd1115d0e86047820711ee0e844c7850b0ca226044ca861f225e264c2dc897721ee18a476d89910c66389c6ee45b9811e17bc2aa868f1ee241943f283150faa16e40b08bde8ca3265404783a1131e04cc49c820711ee44bc4c98495086e05bc4bb898f0c3e160435583d5105e28342038721066e2f1c35f83390cce217c500881701c20ba21d0c651132212cc1d086b10d6d0e86328899109660e8435bc9951302101c36f43a1811e04cc49c865113220e842f7882f10c6275429843a18d6e25dc10388f7032617bc41787db0fba1f8c3f28de11b661f2c3ea8a0d1d7e26040b790f710c6265431489931d120e846f889688d6f081c47b843b1ee21f6c6f08a0d1b1e466c4c081cb01f61ac47224651826624e4047822b8a0a11dc2f785550d0245043c58ec1091e114c5b14133811e08343288133132224a41154133841a194410188f70266023c102815b0a1e01e435b898f096636dc29c81ff8d961b140ff46b7841a1944047815b0a1e245c10188f7132a17bc30f912f0ca6264c73a87c88ca3083424b865104062492328c20d092e023c32881a714863dc43f287d51eca08aa328c497040a06ac106808f0bde0544099815b00f2143c7a78a4308861a5c29c80a104be38a229ccbb707ae2e9224bc4090265083609983ff00a604cc04782031202083410288b8841b10ac42d4133892e08340298133011e080c1028901117214e44bf8e79064a03ec487850f0a7a1dc229cc0530406240447283431eca1c2c3a78410892f04cc106805313150836106822b840a056a106c133011e2954101822b041a2492115c8d502a108362f780791e0e290a099c08f040a0834469822b1302080c48c80790836143c2f78f4f143e28dc0d384430d2e0c9c0998629208203ec71487d902de3af437e422b841a0814469822b011d12462f783350aaa01e43a886bb0e2508ae029820311ea01e4287890f0a7a14e47278e931aa50836102808f11ca0d0c101820d00a6124411588ab01ea1a3c0ca8f710fb61d3c53b422b840a0834115849191aa0d9e20781b284570814106820300a61104047832304563d143448e49121e1f9c479831d8ed23aea115c205041a0c8c047855500a6080c314822b0bde27e43e787c90efa1e0424b8eb511e508ae19187110f9627e2106c22b1c6218a40ad8203011e083409988f6841b08ac101831d011e34cc71886290bde056c28786510f921e0410688b308363c9448888d512290836106808e863b023c1158e310c52056c099c0790a1e17bc19386510f9e1f243ea877d0f0204cc4e28491116508ae34b815b040608ac0b7879307a2028418f833f172908ae220854b1cee1a5434b86890a86056c10188e503b61ac40478579095a1adc1b38e6f021e08ac51e855b1bb908ae35881db11ca080c0ad85430d121a5c34a84410a9639dc2bc84ad0d6e1a447428c8f002608ac18e808f0e2e0a74038809d0f8622cc7a9912f123d1c5e35881db11ca080c0ad85430d121a5c34a84410a9639dc2bc84ad0d6e1a447428c8f002608ac30a831d0182453c1e78e3706fe1d1440885cb1166114c44c4367811e46f41b380051252391a35bc08f0aaa03ec2f48e27116615f4337869b0d421f6c3f284550f0e1f5477486b71cde46f41b38e4700091ade4c78d9b123d140e11882e889df2214006875a854f0c840b741e98d1e23c2047c2a7011e014c277899b011e014c458906712f207a41ff840f130646dc38442a7811e014c27788b111ae1adc4c186b1040623944cd88f906861c5c15389990a0625e434787408d6f023c029899b07fe023a277c08f00a6266c10288d7011e014c277820711f113be0478053081e1c2419288351072418c0c98567130644144bc81cb1da10e862a9857d0741060e2a0856d166226b4586408f811e22c40c182071239060e04788b1030626342778a5f14ca023c458887b1b3a265c35b8a630812293420d8a27049620cc7c0872323fa28ec1a68ed1087e43dc5f981df101920ce1258513011e22c443d8427087621ac51d834d21ee2fcc406c6db1f1e396235bc98d0326394453244ef931a299440688d7106e298c419845309b607342c284ad0966265c0838f5b0c5e13bc39086b714e920de4c68a650812293441b8e0d0836289a41bc80d11ae2634532841b144e023c458851310f61ac474d8863132e3d6c39191fd14761a5c1a687ad087e231c6764833901a235c0c9888f1319203604782051161060e10289c6811f299404789c7131a080c48e81831e02298a0c1c98d011e271c101891d0836289c08e887b0a26203452688d503b6033c4728e850d62110451d8fa5055a0aac2bc909723fa12b44f5878b1022060c36b86f701f6043c41948119c8238b43fb83811bfa167433f85d51c460a72406c4091319023e433881114c620dc5328513131a073443d8409101a293452f8e8120b21ac47068e9b1476009c8e7819d011e27aa41bc971144d20ce4cb83671ea9204607f898d102224742a98edd02d21c8c71d8e9c902315444c6857f039a0474532841b0cde289c4068a5f0812293474080cf1476473c767843b13d61c8439283cb044e36cc37f87430f96147c0c784531b42265a406c98d190e3acc7408a3a8e2f014c38b88d7101a080c47c480d80a62664153c053054e25e4406880f91aa37c438442a78cde) (ReplayFast.packedGroup 6 0x26c142889a85773a34363917c85430aec13042998a1a14244ce4265854209940b74267926a014c4dd41b780a623aa07bc29904cd011e17480f3008e2dbc05d8147036d011e56d80f305d202ec20282c900961ef407b84d907d2081c254839701e60ba405d804b01ee2b6c3ae83e507c638ac02344a981e60ba405d82c9009603dc3de8adb056a1d741f183e50cee12f21f2c0f305d202ec2548a56859312b403882c9080a2b6c07982b5099e0f9c244808f095647cc2fb85f9142e188c2d588ef0c2a0f9436644cf81e60ba405d816f0be21db42d144ad81e60ba405d84cf095a238c29444ad899e135433c867b00e20b242028adb056a12b404786770b2a320429544d581e60ba405d8bdd0a51133e07982e9017612f68448a56895b12241f344a9811e31042f785a28593322c1668c8b059232b2253cbc31acd11364a1841d12710fde47b841d12490e8e34c844c873b347c2458d2886e3052c399436586ca17dc31f43658ba218fa1abc10909f90d16253808e860b17c40b742b187163d32129c1a90506094a135c2b11351073e466816f048a014c1048133090a03d411181cf049a10245788eaf1d4a034428681950e1e29c48fe871b0f0639c40b08e2d0a521fdc33c84530f1e133c53784ad0dbd09360298ed28447014c5278a55123228dc068850d0c3e10747808227016a47f43c184d108a6088c90d8c9e848b014c104813307aa23ec35888e508823a140ed83f706a60d5463382ad0ffe20243c28aa509aa230c534423b8f921e042f8823b124a3cfc3f086671c5629c211dc7c90f0207b4459866f21d907b60f68e2a841f3cfc7808ef88233046410786290c5e45f44c8420f867e05bc1028995028a053449c8da90be22644083820f1c56275462388591899083e0b785f10cce3b5c229845d0986264a018cfd705be0b645f8824d068a2f540188b59008608ec2c7826b06ad00c616c82df17e20d145ea80af049a3824604844b041e304c02b8031060a2ff41ee8c9d0e7a1cfc122860102a62f6c8548c170d760dc4210430585be0d141828bd486af0bfc5f34345849a382416f833f028630342558b591266023a126c2df067e09340a28bd4849b0b7c1b28be706d60b645f8820f182602bc1ab8bfd07ba327439e873f0e8e180421086bb182e42a45ed8153068a0d2c1cd858b200609345ac8055005a09121abc2df060b0d945f382d917e20c141ab85e1060e30521b2c2d905be0d92182cc07060a0c0c60a8fed17a90d965f882ff17aa0bf436c8c0685db0f4411383ce855f00ec1ec8b30847312a404741e99b1a023a044c089011d056e23c808e827f257c3ad82af238103d609f88df115e03d420d88ca81eb04fc0ad820901ea04fc74082ec81eb04fc46781e901ea056c34788bb115e073446f8e7f009a16320f4c13f119e056c45d88af039a08e40f491cf117d08e609f82ec83d304fc1b288cb0796233c457815b1176033c76787211b6607a44e48b830cce05840c0858d0afe386a0f4c13f11be04fc1b288cb115e033c11388cf02b622ec21d868f032e3b3c3918e3d06860e8c11f81e906aa1e0482c86b10ff60ff434d85510aaa1634047851313ba08e43c284bd22ba29f401341e98bd217bc11c808e827f04fc469805307fe22e20d9c5e90bde46ac047413f80a604fc45181e9036622aa0f4c053236e0d9c45c41b38866014c48b86b10d1e37dc0cb875f0ec62dd48928de10e9e1e0445a81cb23ba0e7472480fb0686023c6d683f0827f014c09f88e5040616341a180f51172203c0f488aa827f014c0d9813f117106ce029879303b61fd428988b9081e06cc358820d088221ac8dd91f515ba224443e479383b6014c3fa85130d620834101844111ca15e47828e9b1c5611747418ab7209a12d41c388a110123b5a1d0c50b0741135e15682ab09ad1e2e4e58053127d1dfe8e58a548ecf060406645159bde43dc12587670a2a2c040b7404da3fa01323b8cecf23fa1c8a3b3c24b21ee0d346f78515092a189c8fa808e8ea71a5c87b843f1da20d346f7857503be210c8f885910e973f9c77147418ea62732395c29507a11c7e23c8fb91ebd1c5e1ea89268467084c11982310ff2204a14dc7a3053605ba0bfcbf307e23e3c3fc417982f205fc44a8df8808f055c02347138a2600cc6fd4095812a023a32ec65d0cc60e522d4c4ab011d165e2cb82130b5219f43bf4711930e014c52846df8db63d0235bc697034e3a32336cd450db230ba04cc099011d19464538d2c881b11e4328869708191946046871e8c9f1ac4431451d834e17542ef85e112ae12a41e08ab5161a0a3c28e43738c9e2acc89a83728c4b41a43b386c30e5602fc737460588f236a431986310d8e174c05b8ed88ba71cac40c851708be16aa23bc1db087a3722201c4b307433d04047426784ce05ba11bc08f1346100c23b866c8233265404783a1115e15540998939023225dc7a788f7046e174c34785ef0aaa3c9434d920d132508de4bb893912d2174c8a1411982660e843a588f7011e194408c898f0c3e44bc11b89928633090c1784237915e143c2f789170ca61a943e44119811e22bc28785ef026624e441780ff122e030e25981ff033e04cc30283c9018612c408c8da0818712cc0cf8b3d1a5230ec81d8b6b06321ccc7f086250186120431f8895046e06a2302c605067e)) (q (ReplayFast.packedGroup 6 0xdca15dc0530bd217bc04785f102de0a6451f8267122a36747ad8a3d0e4236cc1048e67012e442405a4299a35611e4460425f98be0dbc68442478c8e18e468a423d8e62053e0a780f4846f1a542a642358a2623740cd85b3035108361d583a883f32fe431c8bfa83b3076406a812712dd07661668131208d07562b6871309b5073e255808f039e07541ce8b9883ab121c2468b96839f12ac0e7808e835f07d40d741cf9a522e6c2448d2083631e142e841af83ee07e430741998a8a280a0bfc039103505ce1c2823c82d3217453341518a12143414c805314cd03e64b987ed108d03563dd904680ff03d40a2813d05c901360b4857f1f021c6439080cb12a900ee4ac8ea6803f01fc029801f01ea00ec0478133128601345358207124a064c06a86e714e1035603f8053003e03d401d8207124a023c0268a6b0a1605440b9885f092a05bc06a8a4301c6288c07c82c081c7217c500833705d2200c0bd90d681ab01fc029801f01ea00ec0998943040e1dc4492404d809a114c01d8133128601fc029801f01ea081c492819301aa223c53840d5803e03d401d813300fe014c0718943011e05440b980d5027f1ab423384b30db63a2c8c340e3809a114c01d8133128601fc029801f01ea081c492819302e6290c347888f016a08dc21b864f14a9013601d8133128601fc029801f01ea081c4928193011e01345218f710fca1f547908fa71dde02d2026c69700fe014c00f80f5040e249401d81331286023c0a88173009a29c407184dd01962b4a071c01f01ea00ec0998943011e12cc06ac22b1345013624a921b0a5238940b7817b070e091c0718eed0dad00ee00f80f500fe014c0a881730076081c02680d5016a144c22e84671c1a1ab43dc85ab232a3b7c25b87ac81ab01fc0298173003e03d401d8151040e01343a98a55040a250c4928ad3019615fc28881cd0b12064c4478e8f1c9a0f6c229870b0dda1372026c07f00a624940cc8a428077007c07a820500fe007c07a894300a6081c49280d515a602d40e6803b009a290a01dc07f003e03d44a18053040e249406a8a6b15a602d40b9840d0075035603f805314d6250c49280d5027e295401d807f1286014c492801f01ea05cc0bf80b5081a10dc521417f839a3b243908db3035e438c1f5413f80fe250c0298925039a035476487230f02064c2ac8a6b003e03d40a8817303e6268c23c813f1486284c82883d102fb17a4460413f88f21ac40e68ec90e4236cc0298a6b119a10fc1a6840d02fe29c41958169139e31b206ac07f00a6249453580d50196250c00f80f502a205cc213843b148610e46ce8a5513461ac4768834d08f215d40bf84fb04620514174403b9b3a268a00fc07f00a6007c521803b1286073408e843b01fe04fc0478507046a097c4d1850f219a058e0658ed8827f00ec4a1807f00a6007c52181cd239e05bc08e8173027e268c23c82350d0e369c41d86c70a2e189209fc07f00a6007c521803b12863b3c39286ff0f1a04740b18234803f01fc029803b1286054409f8053023a0594284862f14d6007c37c91b702c63c343bf413f827e00ec4a1807f00a604740a881731346082423c8053023a05f4740903b14aa14642b684251e821814535413f8076250c03f805301fe04740a88173011e097c57c850f0bde24947408a55084a395c53580c3134500ee03f80530362290c0a888d514aa069c2218133039e29ac01d90411b5208044d181d90a12040c6cf8c3507b2309201dc13300fe014c0e78a6b0362290c0b9815111aa29540d386970886047409f81f70076268c284862f055e407c6b083d919f500ee34b88d5088604fc35b917d021a043c28c8517007618c44048027054a0cfc58d41cf80fe014c0a881b11486235452a8697088604cc286816513461adc2b682af027e368a0d8c203073604cc08e807f00a605444928199212e073a0ccc19500fe014c2af8a710a223c84447870b0dca114c3f390510bd21f3425189a308ea161c43b418f840e03d203fc07f031e080c4a1418f80fe081c0d8898b132a10cc0cc897f0d2e01fc0b980f51e6a1c843928db30dfe1d0c3e582ef078e3b141fd816f044e063c4d181b303aa268425981ff21b2277c1a788951db107564ca832300fe067c2868f5121ce194c03884c9099603346d58161134a154429041b1932a10cc0cc897f0d2e01fc0cf8e810e1206c407a832301fe430c22485330a7a1d7c6ea89fb076219cc04789a320f626920d8c20700fd066603f8995040e080c07a9067128501fe4ca832503aa25fc34789010ab201fc4ca842f032a23c46fb81b11baa0d0c3b187090cce054e71d90c918a101fe0ea897f132a0c5c03a81d512fe24044ca868f041a10bc0ca884f10961e0471d8e3d1dd63e9c2088b7b033200b40a98343048223944a18209023a3924882807f03a61b4a106c57b1329075615d81d5132a05cc571843d1cf20814358820d11ca3a145128c6706b60d641568785154a1ffc08a41d5932a24044c5842b03aa0c944a18449040a08343b180f50f0238ec29b816f05920f1417742c988862c8c6a286b70a12268a15dc94303ab24044ca82bb03aa262a15dc995064a10cc4808193087e1ac4732844903961d8c76883f11c761c241ad8fa70aba05841858c7c83ab0754890409d813a07ec104409d80ba010c04e80330576) (ReplayFast.packedGroup 6 0x1e2c0788f4f01e903c60298853003e023c20489c10d62218c29688d10a1616e2063c053018e03c40c741659db6007a078c01901e2114c047810f009a014c666801f0bde05ec79e87230f061fc478b8ecf0a5903c600c810f009a03c4103845301ea023c00f81651c5a199c0d2c50f064e1a3c2f789291fbe26bc39187c908ea27e431486871d9e1e2a0b2c0530302069209cc6bb003d03c602980c792ca03c4035c41b003d006600c845d00d6259409c406b8032043c00f820908ba10745b14019803e00640638165040e1b2c20e833700d60f3c0d8861f08b106c6029841b145101ae0b280c7003e025c20e8337056a0064087806b08890596063810f003211143588427009a1a3c00f80f502ca065c5038ecf0e461e048fe82bf02f603fc50381cd00a614c434f81b30a5e05447728a6682f7014c1fe867101e1031e0878019088a1ac4026868f0a2605bc8528241018e316c0b240c7840e1b2c1e88cd5199e18e46694019803e144c087804d00a600644dc843b0d6214b40b28207018e240c0b783d1214a088c8fe8321048217c40a287c9183e0c3c275416580a6234429680f5117a13a44a040c7a29e014c04b841d08360cdc4d9806b9d2a092c11381b1055a0b8a00cc513021e01340b28019018e08ec0bd8097009a144c08781650032031c11d817b003e107419b82b500d505ee0b790a513b501ae00f841d02ca043c00c80c70476144c0268223044e05ec14b871d0d8e01aa0bdc10f02ca0064063817b23ea2c0c00f841d00a608ec1038e95009a089c1b288ad052e1b342f4823f23e63fa41a1839f0852351211dc17b040e47d474a801f07a20ac41bf838d012e38cc20e8337056a0ba41b281b1027a0384401818b0cae1b3413f8a48818f043c0b28019040e014c8fa8e95003e144c0268e2d0cce19e411d824507a20ac404b841d066e0ad41b284090362062c6d286cd018e152c7a185790bd209fc29890550fb61fe46f08ecf138106c60d885aa848b05940878019048a052c6a28d0d0c8e351a122cbff03ca31a211dc513009a04f40a2841d05d20bb4113822382de429477040199d2a08240c08cd90446006408b87b71e8215cc25c840084470824289822308f2369436d86c70c56396a111c0f500a6236c0a88c3482cb007c087804d00a6059476781fd883626ca0b2c0530e4647f40b281a5883603c20b2c053024b106c488410f803e081407a810f03560134099848508363c0484b80b502de157c20481250446108a092c8e5048a3e8a087c20500a6043c09980b50a26080c40281251d2a47d4126891903b6248c22086b104961b74633869512d904960298fa312222394092410f8266080c087804d121a014c490880512d60594204891882cb081407a8327009a076c491844111ca3a143588fa518ce2b741aa82ad0ffe05bc1e8833f1d85043e026890d040a03d41938509040625ac7738441048a06940b7833f04823302084c66f003d01360268205009a014c08482031229042607a8053021e28f42868109003e0c9c02688690356106c50c841d1d4a0594358844111ca3a1456e8c6706aa0ab43ff8dd7067e343a0b2c01f092e0132087c109003e013424b8053003e106c50c84b310d236a48be840903fa043c3618a3709be2b7406788948213007c07a8053009a28fc1bc862f125223240478a3d0406106c50c8409146e09140b7823b0eed013600f804d0212099c0e6805310d2059448a8ec908361c843918a191b661e047338a410a26102451b86b104960824177820f1d06117474d816f02f61ee440442ef803e099c02981930212106c50c81cd1d921c846d98e671482102451b824b009a3a54391878110d228f40f9841d147e41dc18986db002e369440b813d0cce2f8479f816e82cb007c026810904ce014c43481ab02ca1eac1038299140e28fc51e81ef857645f4006801d0c09013604781ef04ce007c029804d05de28fa026c08f03de0424133804d00a6007c0478a3d0a1604740e687ab225e3b2452082c98d4a1c8a026c10904ce007c0298869040e12cc48a804d148210243278a3683df042413381cd00a603d407f83270a1e281c0f790cd147a1c94065878d0d023b6451f410984ce073400f8053084e26e435881650212023c18b80f5019e24a4193850f18ce28fc1ac8a3d0ab60344164435981ea143c19380ff0aaa12cc8da862913f21f143e78de10efa1c040f58f870a76032c7ab848e862f023c00f86b100a621a408e87ab05de28fc1ac8863062d0d66029801f083628640478a3d0ab644bc28580b5083a125442f816f066e0ba409e8f9a85df18bc76d822b1479042600f805304ce05944dc86b1084e21a417781ab0836286456e83590412042451f862f1eb61c8439187251b661e043e58e67041e3a2405a816f18ce03ac1258967226d04266d491ef08c204221acc42700a6099c4dc86b1003e0bbc20d8a1915ba21a451e8d9d147e322407a8313062f3c045204313849647d474a86db16050bbe00f805304ce05944dc86b1084e21a448a87ab040e0c9c0678c67053228fc15d8a3d0ab6034428682c98e063e1a15dc4791b5245f436390691fc218c431985d285330c9c317831282cb099c02985e90bde17c4047816f053228fc08382bb0356081c3d5811706f205941938a3d0c5e0b060e68589116e13b43e287d70196))) (q (q (ReplayFast.packedGroup 6 0x14e51e805312f5068e48a805311e505ee0db8902827f293c02989848267246402988f4824b25d451b410f926e2702086c92100a623f2071c87f00a620f206fc86f00a62092068c80500a62002067c2f310d1030e4418053108102d643980531051028e8a788648117095c852406b8b4a09d200cc01f08120062011c5f103dd00660118053018601ac051808b1382033c00c408b8186028c035801f0032014c10380cf123221c404583c50169022e0298019018601ac051801f019e21c41038919011602d60b78f01016a103424a808e8117007c06180a3003201ac1038053019e24640c988710116109c4fe87211b66399c05a840d027e1074071408b80321a5c00f90d901160d3c1a880d1001a12ec81a83570a821b0c36d80c5017a08bc0d440d18eb6009c116841d10060cdc74b408b9ce60ef417c903503461eb4045822d083a22b41c9839106563662067c697069a3b4421f90f70aea07740ef914f1bde18c431989611f1e009c11980cf078a36ec0458875066e39cc7cc40cf9ff20f0c2a484fb028a050457f829a814701ac06180a300a61c4406782071241033e0518053110e007c00c8ed1087e43dc0ef80250a2a3c04536406b803e028c029806b01a2030c00f8019019e106c06f801f05e20044431840d0fd206c472e808e81bf25ac00f80531e0228b2068c2070187008c0618208819f106c21140c381860ce406180df003e034400f80f5064e03fc0e68019033e004401180530d2e10fc17880cf21ee319c314810d024a023c83d8e8d016a164c82e810f0a1a2d12092c1cd0aaa17bc4fc87c50f9237843c081eb0a7a153c34d817b0169043615d808f0bde0d62068c02300a607f2061c02300a6030c4e082091d020062061c019021a3a0408680f501fe037c00f85850032014c43883270186293c068850d0c3e3e1c37d8f1902f62312061c697078e067c07a84b303fe0f04688847f107606cc047850f01850436011820881bf007c05180530e22106c5158019004646da035c41b1455008e051801900a601ac0118887034a1c441028e79040610f435a834d1bde11dc35989211186030449682ad003e002c3f58591078a1a64780816f0b5629b424a8e95011d008e00c80230a2600ce35b8132804700640198023026602846d4917d0d6e18cc28b90f513a100ce00c80330143069c34b8023026611e46c690e10d6e45fc2e085170db63c42019c01900d6080c10280df078a02847dd871f0d2e110c46a86b70eb600cc0d440df824a01ac00c81e31d5a080c10281a71cb61a5c0998443111611e410080df22fe0434796880710f1078e00c806b040608147ea804101363ec41e28f14824b04cc2ba874c80d70064101806b034e014c34b813320f602d482e81890b261adc5188ad480d7028c029806b1455045e13a89268147007c0518117040a049208bc01f0146045c279808e822f007c0518117024b232407a4117803e028c2c18117095e18bc280861f1f1231ec3c4878706421dd43e2816f099a192c04b8ad8822f006400f80a30982139402981070a0210244e090f711a210fc6af8303061233e47718cdc818f335420b8ca48147031c00f84e50032014c31780a3033e080c10380f511b6045c19385091852102420d833f058227046e389b281471394063862f024a007c00c869700a6028c0118133040a110c07a83270a12040c20481e50a3a371474281e30671079634b8f11168641042b989e909bd078e55b80250dd614742d589d1096a22548ca90d91c2619f4462833f1629049620e801e8147007c02980a3024a10244e0412580a6028c42980c7003e0064092820908361d4c4d94125803210fc3588c6709ca43dc01280530146240c42980c7003e023c7d785ef0a0a24a407a80eb181a106c0f289b318de0d3456e851522da37aa051c0c709ca041c0d280a3011e24a411580f48147007c00c80530412028c76e880512321d4c09240a3841203ac00f801900a61c843918db30f02028c0f1816f041e07b440282230169078e19b90c48147082400c8697028a078c11180b50a2644dc05191788447014c0848e691cfa28c43a98918834b102400f40c7818e007a0bec20501e9031e063810f01ea08142968207057e399c5c68f5a821f19bc00c8053021e14b420d85cf081228a415f8e81149d043e00c8053081206c446a8a4e818f139402980b50a26031c8dd8eaa818f139405a80c701ea24a40478513107e006402981170a5a0a6420485f1149e05bc21f87bf23721fe48fa81b0818f20fc00c8053040e0afc0d88409149e43dc768843f004a077c28a404d8db6167200cc053009a043c00c80b50d1e14442a8801f1e0219bc06389030b12065c76791470e4605bc3c0853f1e4a1a6c23a817d011d031e103810f04120064026810f018e023c05a868f034a3b3c39187810f22007a0d2c05301ea02d42bf801f1046069429688bd11a2143478c87dd225907be0d9816e834b014c42981ef00a6208c07a878b022e236c317850917c5031e07a804d003202d408780531252088c063843b0f1603c42968823034a114c6d0422381ea24a400c80b5009a043c07882231d9e1c8c3c08f25003d088e3c5852d096607fa078d12f003d031e28785ef090a02d40848d631df6357200cc019011e013434780c7021e03c43938ece81e3023c029890309ce) (ReplayFast.packedGroup 6 0x35621f1c65f01d605bc199894f07790f6e35d837719210ef600c801f0e121ecc33889531a5e17642ea840f07610eae7ba8b7c848f116412383aa876300643438a148757428468743a9987e30ec31b8c3c868b2eb408f8c2e836306c40f783448123315c63983751971021e0488086873f078c81d439d8a9206f411c4379a2ea08e21b9c6ff223604d21b2c2571c5d0d668fe8782862f140425784cd0f521dd423a87c722e208e2186c0e70a050c26448802c85f7081c7124087810e009a097c19d062d04a609783091c5e09c416d812905f609f41488c330c72309c1808c20825304bc184827105b638bc0938129061a0d5c31c863d060e33fa1abcbcf0c862f2a186c27d061a2e4417f8b8686130c9c184812702522e7c31c8b9c86130c9c616863918550bee1b986390c7a310a094c12f05f604a40888e2f04e209ec16d83090c86338c17f8d008613339c17f8d04825307c4287850d025200fc1ab80bb0d9e2c4c0e68d2503c60b74649822104ae400466383091a3634541d781c70e550d5e67880f314b60bfc66342fb825e18e431e83571c5e044480082fa86af0d5c088828105f50d5e138827b05260b6c67082ff19fd04be1ac8357025e04a409183650c7218f460981f117f10d96091812917f638bc1498c150c863062097c35906ae0d945ec812f185a38bc1498373988a190c624436586b20d5c32086390c7a310c0f88c2a86b304b409384510c722f5a1abc3570c720d640918b5a86b318e45b2435796ba048c5b343519c3a0d3e7988238867f30d467a82ff19ad0cee2ef8482866f08ac195c1b104710c8e1918413083228aa191ca6f081628ca190c0490d9d090e36186c7047630441f941f1852638ba0e9c2e302dd07460db87b5047106ae00c841e830700644c7416b8c3e007a09fc0190e1104ce87b8008824b02ec7fa411787da0022087c019086904261f883d7001104160ad820e82070cd408185f116e5037e5868a9302462aaa05ac6db09f101d634b8562805b12cc1774009822e146c03a81090ab202d406f817d021e064c00c898108660c948a5910513fe1d7c3b181d103a6007c6f08e3b081e466c8c28105005a002208bc07502fa042471f810f003e15f433780191302064c2ac80df177e05ac2198325229644146ea87610ec615a4346868b1b662f1c3c086750d7e14c430f86190bde1e7a03ac019021206ac03a8e1c82071e0471d853680eb007c4c083230212045c71f851300ea04940d38697088600cc0998dcb0782283c3d384b10e2211d424185091192040c31786e31a1e04fc2f4827b040e16a203ad1fd00e904ce289810900661c4424888c9027e103c103921b0845045e4c08323021237c42be866f0826108c0c18133078a045a0c1c9810212156409284350359045e2be866f021237c42118117104e069c34b8443014204cc78a8711044e43641a788c909de04fc44a81a8822f209c08480711de604942218133044e0f14445827b022d04ce084875102de38bc74885f10a762874700871108a6056c019808f038a2c52084c133031e042409f801f066e0c840998183024a008c084813f003e187c195818f066a194c18e87d0830704cc0118109027e007c30f832b031e090c19d82030c520064193810f0c96260407f87c50f9e10cc2078de10e02060c21181f11cc240ec29d807102b61a743b38e3e84871a5c099819f0656209c2b782f122fe11d40ad869d16d6090c71f433b8266067c0118109027e007c30f832b031e0d8c7888427021e006407f83271302194c0c1840f0f8e1f3c81d84231b661df4380847502b63e346a98ef11c7e01c46d5816e866f232438841098266063c101810f066e042409289b106410426099801f0406043c19b833b0e2212cc0c7850f0bde209c00c83271302103c219842323f2060c1e38071207605dc20287670902225471f84dd0afa0424229870c867704cc494818e866f04cc0c78203021e0cdc38881010a120cec19f80190866260219fc2031fee30d219dc133031e043c38881010a121b2c7fb8c96866f04cc101810f003e063c0ad80230d0e1b2c3638019064e2604833840f08660494211819f20760f1c6c48b09215e09f4717432b826614340c743218032260218bc1b70a990c4e0d8808e861f056c27f42f9840e14a2179c239178a083a177c15b09f5047608e8e16813f047404f409b823a026a089c11d0225045608e811485db047423540f5823a0cea046c08d01e9025e04b80f48107020c07a4095812a03d2075c0eb01e903a607480f48297052c07a413d827a03d20a2c14501e905360a680f48293052407a42e3866e03d2040c08101e9042e08580f481c3038407a40e781ce03d20a3c14701e905060a080f48287050c07a42c78b023c62160c3e109ad02760a0809c8577085c2ce425384a60b9213ac1db0ded093629a8e84848b0b1c1f7424186d6370a11dd14f0b4d08ce3578844845f0dfc335422d8b86485204fc485013d08ae242847084471214236408f8946023a107c4a5011d0826232808e840f1174047420588c2023a046c08d011d07fe24e808e83fb126c0474097812e023a049c093011d07be2fb808e83db118c04741eb88be023a0f2c5f9011d078e24f808e839b128404740838106023a043c087011d0246048808e836f11f404741b188f6023a0d2c0110b55)) (q (ReplayFast.packedGroup 6 0x17cc0308b9a8153006c1138e2e80c7089c00d80510136017400a821304ea387200dc01b00c502968408065a15638b2031c0eb00ca018c0a7406581d61ac411382d91e760fd400f837d07e6109c18a816f02321b2c22485f10ec61e0429886bb05cd006e0758f3b01d6172438982130036019403480a5055a19fc2a6401b8e261ac40758051003602960a282e480370aac00d835311ca2d42031c1410d62089c07580a5127a01442e4821300c602a472a82ab0222009c3658adc81532cdc064884c80c71c4c02885c90426020c02f80630456092c11b852a814b03ac79d4007887e0022000c139059a2ec40008b8b000e0b4c16b8b7116aa012405d86ce800f2ec40b580a907aa00045c5841b05b22dc40528b6906ea02ac39786f50e5a1c1c16d8b55006a2ec406e8007014e05d45b0851b1fe647045d986850c6e0e446ec8bae815300045c5841b05b22dc40528b6906ea02ac39786f50e5a180416d8b55006a2ec4210861f01ba029c5d880ab0e5a18040008b8b08360b645b880a516d20dd421086bd0d721cbc37a870705b62d5401a8667062a0b3453f8a8301ba001c05680a902ea05c43ce856b0aa61e5437f81370a3e18e422982d502462eca052c0ab0e5e1bd4394871500022e2c20d82d916e20b6c5aa8035015e17142928db5016213045d18f9301ba001c05283d50696195433e40a580022e2c20d82db16aa0b645b8803501561cbc37a80af1b6a130406e80a50a4a03ba057c16101561cbc30386f50e5a1804394871500022e2c20d82d916e20b6c5aa80351762199c53f8a8317562364470837b01ba146c0528007015a02a405780b117463e4c05983d501df422415c40b38696108432c86bd210a480a058c387234502be2df82d4815700045c5841b05b22dc416d8b5517620b341b2860a80032ec415180ab16e20aa4000873d1be61e845b48525175a18e43218bb3175e4224077400181fa02ac5d882c50546000439680b101f602bc17f8303060e32745bf8ba905ea0d841ea83b7002e0e1c8034001871e2ec40558b710b6e0b143d0822516d2000423983d5193902c65b0841b01620f6436c8ba8816318041c782a3015606a40658bb1058a106c18a82cd14fe2a0c64e80b10166108435c86bd20f215aa1c7c2a90b8a02ac5b8836b06ea468c2928b6881fb2ec415182c508360b345d183dd001232741f680fd0db22d82154cbb102d602ac5b88bab176216dc16282cd05520dac504850f17590d162df87d285532eac154841b1c5e0b32154c0ab16e22ec4162825708b6146c2c940ab97620b1420d82df05522eac46c80aa85530aa45d882c508360b7c5aa85c70c1201446da8b690da228445d142a9942213040558bab00a22ec4162841b05be2d542e382130c120a8c5d183dd0da200245b4838f0a4a27dc548859b0bf502ae5d882c508360b7c5aa80ab0b6a00dc15483e906f61bbc28d8ded1bbe107464e42d5975a2ebc5d584870b510b3620d8bad068a2e2c1668bb105b218e43218bb302462eba166c2cd083e2d541a28b8b136a0b5220fc2d717610b365ca82cd17610d161518913068a106a1b0c3d507b20f745d4836117450d1616a82e3068a2ebc8298138868b2ec43218bac85ab2ecc5d68639176103be2ea82d501de04e216acb8b17460f7400486cb07d9048e5b88bb105a616dc20d85d5150226d43088b55006a107c112872d0e5e180437a812316c23fcc0608bad07aa131c21080db0d761b1c5da824d0c0626fa091c41b136a2d545d880fb014e0b540918344883f2dc41bb8f9301de2ed220ec3dd1745106e5ca8bb10c8e2eb209ccbb502722ec2183cb6117160c1c5d940198032406a20cc0192021046600c8118882f006450a4411803222a217bc01905ed091600c8244881b006425f43a580320e92205c0191255102600c89d487fb00647cb43ef8032258a1f5c019120900ae00c802a81b3006406c43e9803226da1f2c019113d0b5600c82d487c700643b543db803220ba0b8c01902e1037600c80dc81b7006406d43bd80322642142c01912ed09e600c88f6849300644184229803220b20bcc019127100463d98010810b01944df401187c6021427182290cbe03ac00881791a9e0a24048c327039d004600c808509c6197c07580ed003e1c2411492111f220f8c2cd858f14720b6c1248279051e16a419c83f5002202442878005094e122c35d8d6884f3006438488970022314a114c0190baa0f8c0f7808509c61c2400f865f0ce203ac2878d7b1afa0ce431d90f71aaa0d041de408580320f8c04281ef04521c2400f865f0ce209e417480eb064e0ef213cc29105c6143c6aa4229810a17541f182870516091a042c01907c602143f98709003e08a4088828505c60cac28785ef0ce235da114c58f010a1fcc1f1822903aa17742ef854d04f238b41158239050a0a246a7427983721d62042c08502f3006432f801f0e120ba4075832707b6254a042c0190e120f8c0428c5301220a3c2f7832a810b00641f1865f05c61c24124859b009e004444b808503860f3a042c019003e1c241e481890ce2081c2f7850f1aed00460088d8b02b206140c683c902f2021414e42498b3609242f0811104f226221f1c01902de007c38483e309c6382470c87b30ce217c434a84df0ada0f9403085d51eea081410386cd23ce40721f2c0911c2a) (ReplayFast.packedGroup 6 0x46a0b6c16d09c50616023865e82f7006c0d44177855600220bac2050b5105c6240810b09f505b600d82e882ab1ed408e4151a3420f6467c8cf70c6e33ea08fc11f181904e633f85e70271053e2ed832a8283025c0a741398cfe361a09bc20d07020f3a098c2bf11920432095c62f0779049e0ce820904690496341813e824710cc2178266810b068404240bf817e005c0eb89be824306642a681f50af1046e6298399027d044e17480f300960492060c0c101fb017408a40ef982632d420c8c42817311bc02582e8816724a40864063830623241de401b816600a4031801b10da387447283388167006c2c980510036382401480630166387479781890b920144115801f027e3824389821305e202e41418289079e037411c80a11e2206dc0d78dc50c360b9205cc67118d6103c0b640b3803e04fc14391b10e6a164c00086710165018e00d801f027e114c03180b90bd2103c05240b9803638242e4805100c608ac04b80dd1e5e03ac171823902b602e206ec1ef0655018e00d80291c120b8c2e4805100c60b740a380eb08de21b406e8735048e1b2c1f6833881bb084c11c832b036e0ce43fc85fa80c7006c70482e300a200a4077827305120f3c06e806306b60482031c21301fa018c31340fd887e0ce206ec01b1c120b8c0778289047a00a41e7871300a2172406e817d06160694379818502aa0fe45b5811a81df1c4c028801b0052172470482e301ba007c09f867102fa03bc20780fd04f205e418581a502c206140ac81550746423c347828481fb166c00f813f0ce2084c19c840f04f203f41428ef300e208f479b829e81fb1a4c06440ef8e26014400d80290b92382417180dd003e04fc338817d042617a413b91b10a6208f43ed80fb1bc203bc2cd80fd1c5a29643e98f470c060ce40898851077d044e00f813f0672103c1af82791e9205e207ec1850a4a056471940ef861606940c281551ee9037617282ad0671032640e82ab058210fc3d240b985ca371408840b5802202d426f40298036007c09f8671005217bc0c7850f0b920144115871301721ebc50887b316fa31bc1b78d3e8173063c2878e2d1aee06e41d540298036007c09f8671005217240288e090e26084c10380990b26080c17880c921e602e433f812f01ba1fe419c40dd831e014438982131cde15e430d84b7004e044c0cd823d0506072205cc203031e084c25a857909be0b7405c809f234a08cc09786cb02261fe41fe89b9186d032617880510b921c4c0c6838302ae38cc2bc8011016b12d40d240299e5e00a405a81c31c5902d638985c900a211bc00d8e09005229646da8a11050604fc0c7862b02b60c9c0a8825e80533cbc00d8e090b9201442378099003e04fc1098029050e19c4178818f000202cc6da8a1103922b3c46e81310256300a059cd550262345a014c01b1c121724028801f08de00a46da813f0ce2007c09f840f0306187c0c7850d1af500a604c834e8037006c01482271c5e063a00dc01b1e5e00a42e482270e26084c7208cd90562063c0b780b3063e02d40cf869713ad02d60b790a505ee32fa059c16f065e343c0a886db048d02c61ff83e302de0a1479390ef0e4502b6220800880cb2394004402980363cbc113821b00ca05bc70e8e41003e00a4472827907fe002204fc67f0d8e185a032c2130e261724028822700363cbc2378065013e002400f8e4102fa0ffc004818304f205e42788193086e0a1435686970ef2275c21c87ad03e60ef425d80b4813f089c04f843f0439027e113817d1c8205bc04f8427054e17c405684490ebe1d8c3a7878121da199c62881611ede05ec72581a2815b09e40bc82850ab2451204fc22704261ac44358add004e06dc04182390622274c2eb8f4480cb006c7978051044e42042e48064805301dc19985f10ab200a429e809e805301dc19985f109c23a6200dc029040e006c004822708a605bc055c01f0be202a61ff80a5803e22cc20484c280531724028822b0052006c004822702de125400f83ff04f1027e13787390d4500ee249852f093100a601480710b92014400d8009044e063c0b780a50456027c28785f313ba365c6c8801f0cce1a242aa803b07fe0ef2052c0290b92006c3898213040e07fc0e68203073a071c4ec81c1046e029432e85ab1c32183416f8110814b084c05283950cc216ac25a857909be03940ae40a58cb60e147ae40298b920144113818f02de0ccc01480ad014a0cac11c81b70a8e089c0b785f10156089c1099081015216ac00f84b509be0b7c057cd310d7634d2055c21302ee225405540a582de172402880a4815b0144389821322ea0674410819b015737e40134029844e05bc0c785c90036084c70c82dd05be080c05580af0b9200240c7816f066600a405580ad19d60f643628d18815b063c09380ac815f0cac31f40ad831e05bc19985c9042607f46e687fd07621a1c21683a48053084c0148b9d1712190c31c83dd17362e7c5c986630ff902ae2878262814b08ac03d80a5000102a6840866480c70b94060823c8037089c0318e2f0035018e03180a9044e006c0b7833320b2084c0288027015a067438980ab036e0de2056c087127a143c2f98d288153039415582e480c702a4031801b0d62089c0288713042602ac74d8e1d03b60684737857909b208f408a806906f102ae0b7833300f6)))) (q (q (q (ReplayFast.packedGroup 6 0x43340b183bc80d70794000800b00b60b54201815b0d8e083c1038d9510921b6c0dc91e88003016c01a806b02de021c13c80770001021e005806f87fe007a035c00b05aa007c01a8ae9055a0ffc113806f03de079431f8e1d00d6105c016840302b607ec36391e90db501ae0f7800b00b60b5404380b1111a02841b1806b0c6902c60878d44810f00d419386cb080604ac205865080df007c00583ff05ae00d4193805b0bd2143c03c8b9904fa01ba02dc035064e016c1498035010e143c0588b0d051a060409f81c1037a3cb47ba8a4712c902c600f800b07fe00d402d828100e217a4037ce1d111601ba043c05b050201c400f800b0bd200d404c8e1d11160ffc037c2791e0e0a1202dc03502de0ccc005806f00b60bb404382fb003e0ffc2048d16810f00d40b78333003e002c829840307fe105c687405b803e002c02d8667038a01841cf80b080b701bc0058e7b00c207340f1808713b2175c55490ad0d82016c15b82e0810f14640ce808705aa0392037c1f10069016e73d808705ee3de409f404983b6086c2a186910589002e05b85d500de012401a81170a1e002c01680250c6a320c0838417042612d407682771c3a20841d284db0d961b1c8cf805a801702dc03780f903be00d40ed89bf001602dc03786cb048503e610680f58d96081205bc11700de00d42878403025209dc7fb406f809200d408b850f042e05cc0bb806f035e02dc2018129022a03f47fb800b036e080c10785c1040e19fc0c681c5110102de2ea8dc51db201be0248177042e00d408b850f01da0b6c16e801f064e01bc12385d51b8a00b40ad8085016e26fc03382970d8e414c8fb854c816f012401a81170a1e02dc184406f806a045c287806f080604ec094406f80920b7410b8035022e143c2ea8dc5005a01bc48480b780ca09340ac811a809300d408b850f0a12012405b812f017600d407c89ab005a03d207cc0bb006a100c07ac3230642011a05bc049006a143c27182071fc609c401a832d05d203e411e812d135607e2024c035009206a4172828701e9012601a837101e601244e182bd03b202dc3674117806a045c196812f01aa045c09782cb0176045c01a812f06420f9a097c2710069045e197801f02f60b6c08b812f0b7e17047c89211040a1cec36581930d7633f466f83011af9064e67c8cdd060235e2097c32f022e05ec16f8181027e0b6c18a80ed019617a401a812f032633e432987cf0e021d2466e82ff0269064e00f86bb19fa1d2466f82fd1ac60c043658d7c825f071410c4117865e05ec16f8181027e0b6c1c883930b7e045c01a86cb04ee08348d281931c5e04bc90882b303dd086610c8035070e376417c8277041a38745be88211ee906061b58c9f06ee0db46aa83451a7505ee7c28034825f00d45be8e1d025e396c0c08d94825f19fc2d5851702f6064c51a812f04490ce62608c8d0442347a197c03509c6006c0d4817702e6170476c89e505763fdc1fe8c2e81930f24142400981920022121c24300110cae4768008856f0f5415b431b88ee0022126c24d001105761ea815c86230f5427841e787aa079a183c94500110c0e71b800880e701cc00442f787aa0d7217acdd700110b9e59b80088147028c00442d787aa329a16ac3d5080908ee11d80088497092c004401380260022169cadd00110b3e6338008859b0ee4004410f87aa043a162c52b00110b0627a800885732fcc00442b191aa0022156c3d506710aae502800885530f544dc42a3950e002214fc3d51fe509de742800884eb20740044273a3760022137ce770011099e40a800884c7453c004425f87aa427a128c86b001108d6825800884673d1400442258ff2002210ece810011086e71880088427188c00441dd83ba00220f0c3d503c1077e0ef8008841b1ac400441db83b60022102c3f3001107d61f8800883270fd4004417b86aa002208cc3e1001104361a6800881d738bc01a40e9859e046a055c3cb027d00d6055817b03ea03ac0748205023205bc2f98fd7035e0c54260801f006a14140c7817d021a1e2c2ab807d0866064c4ff40359ae63034657861d01b6103c01a889c840b0b8c00f862108260ef428288e681d707d40bd80ab01d208141718287067a03ac00f420580c202aa0fac0e91db107ce6f7800883af0a6c1328ee314360e9c59f417b81d204f61728db902d903ae2828413077902ae07480eb015605b2063c80b001102ae0a680e909c604f420180c701d60b8c0b7812b031e05f407481af062a114c10382050156002487b812307a211240c687630cce43ba063c18f027a03a407581af05c605bc0bd8141215a3734271845303d602ac6e08009018e43dc1e841af8036138a0bdc23906562db40db825082e70ab40044141840e138a09ec0eb01d2051401681070b520cac00d897c820f009437588ef02f6138a075c0e9003e03ac7eb84050826138c70c8f3b040e08146dc801f0c42215c0d483f307ea0a1c0b9881f0c7a1b2c2048d8481d703a407580e909c60ba4172811112b626ac0a040eb89c63cec17482e508620734647823c81d303ac00f814b01d2188418d813d082600b41de817d089a041c61540e981d2052c075801f0c420c6c69540e981d6007c074813d080a104c1ed8505077a12cc8c384fb0d86113a0d2c095041d06762b684dc83371734554418d93ea) (ReplayFast.packedGroup 6 0x3592000c011001600d40008e2f02d900060068017000a00440008025009200b42d4823903d615040d48e1909be031425a82ba805b004476c85ef006a143c00280011aea2f0403c83e4802f005c0068025005a150c36086c91e160124008803503523cec10b80c1018a21f2016c00d005a09ec1478049003e001410d888b021e0ffc01a8417081619b2016c01102790096008800b035d0036101800500223b6403340058022002c00b8c83001a00b4002806b0036016c4be85dd0bbe1b2c361805d1b9600940dc8048804b005c002802d006a01ac36186cb0022002c00d897d0bc2016c37580011c5a0c2c0128e2f053a06a479d84df0702097c0fa402580020a6a002c02d000205d400b80250dd601ac02784690cfa002c006802d00d6006c00b80250dd600d42878011000202d41cb80050bde047c034402d802e00943758011000200d40168043008a01044be85290bbe0c9c33e808f1fca046c1478e2e805b005c0088035005a144c36387b502820cec03b402d802200b4271407793b20552016c00d002e009464180110016006c115897d03fe177436586c300ba01dc0168011006a14640138089064e38bc06f4077802237e202ec199024212dc440400d802e00943758011006a3fdc1018dcf00ee03f402e811d096e1374103867d001901de01a80171b9e00447fb81fb001601ac00d805b12fa144c2ef823680d70044271405b802e0094008800b003625f40008336801b004401a8ff7040603f4060805d013a003474b8eb7031900b64ec8048802f3b64008c00b000200d4008805b064e005c0e7801b01e6079c14d826503ae3b8c2f08d0714363fe403283c90091005e01a8327002200047f2805b0016000400b801b03aa48441898da10fdd005e02d8011001603940768001006a062c00b813b09ee023c15a81eb0cfe01aa00bc01100b6062c000802d0d9618d436186c70bc2177c189801709b20484024406b810a43d43e0405b80220004088401781ee071c14d4011802e0044101800b01ca019c02d868680cf000401a8ff707fa04a41d4405b806a461c24089be802f1b2c0088203006a005c7fb8e2f07fa019c03481b700b501a600080350a1e17bc61d4067801603b4008801719061b0c41086c7006a38bc10182db05be03940008895047614642a6901f0bbe48440ae8157090618d4824820706a242241e58124802f0044101800b05be0c5400f80e50196000401a84b31b42114c00b80fb09ee38bc4df890900b63f9c287829d026a0f2c37e813f0ce23f7a00bc00b05b603b46d38481047600d4016850f1b4e151c2a480110406002c16d80171ff6071c1e082a9067d005e01a802d0a1e369c2a085490022080c00582df01ca14e403d816f0d8639bc0f0815d02ae059c05581c88023002c07680350022012400b8da7230e00b42a485470a82143c0aa86cb01ae09bc29c807901a1005e005804900220b6c00f8001006a005c13b83ff082e102c1d4401780921b2c00b40499c3a00d200bc011033218a400582db062a03940768001006a320c01281a10c1e21f42ba85772422114c04f888103a211d428785ef13f215543cb401180160b6c0728001006a01ac07e8ff710aa004403481f70db209dc00b87ef055e143c11c40178002007c01a804902a1004600580110b3e16642c7806b00ce0b6c16f80e501da000401a8e2f01fa3fdc42a8085053a005c03483c50db204e42cd85dd1b9609dc0c38aad06d20e5a035c00b01da01ac28c851300ee061c2cb406b80d601dc36c8ae904c501de00580ed006a224470e406b806a002c6d080e5002e02fc4df861b0db21b0c00582db000200d4201850f02a209da033c00b01ca03b401a82151daa282c0338dbf010a26fc28c85e30142341a02dc001013208e2005c12f000200d4196800b0222016c287895d01a9016e00081110016257401a800b0002044402d804b1c8601ac36582510d9d01ae01a832d00021ec41528cee80b700040888035065a3e44908806b01aa142402d815b01ea101c1fd8a6e80d70004088895d0015016e000808e8017000401a801f02220b2c17284130a1e26ac01684168003016c000800b07a200d470e832b215a01ac00f840700ee006c38b407780ee016c005800106920f4401a8e1d065601ac0cd8f9101e60a7c78840778002016c00583d1006a387422181a70d2e06641008f750aea17fc26d406b801603aa02dc06b00b600d4005816f066600042f4806103860f8c17c80a50812114c876820f0fc6056c1de841702020dca035c1c70001016e1018035001638bc0058001006a070c03082f91d96007c0e381bf02de0ccc207813f078e01ac3378b150116016a035c93b20ce0eea02dccc917422c5412d91751929002e00f80010bd200d400583cb079204fc33885310fb6378420783e30f320a12005c0351c3a000414a8291006a002c02d850f064e007c01a8b9907fe01e413c405b80020a54145829104ae007c2f48035064e016c22982070151016e16a801f006a083c19c815b00930ffc20b400b80020a5414881db001607bc0f28277042e012413389e4801700d428781db041a0194002807904f20cd45868e6f01650006043800b00b60b5401a80010a1e105c201802d02b60a7c107801b01e638bc03582ac8003021c005800104060c441f185e9006a0c9c21c80ff0532)) (q (ReplayFast.packedGroup 6 0xba42e38f47003629646e9908d05ca1ecc2c9801f006a187c1568513005218d403c823280533774082400f802a199c007801f0052164c32f82ad005e0ba46e9801b012100be00c861f0a1a000418a8063005e06cc7518530805f144c1e780771c3900a600082490452007c00c861f0a1a1604333836b07160f141e582e9050a09e418a868f0ab2364c83287dd0bd617b45e384d30d7e00dc35386a90a4e06aa007c029071a003c10f402981960054333801f0032000400780b70a1a187c16387dd0a6217bc014869f0d1e0a141e2859305e2144c294820900cd00a62ac855104f222cc04c83cb21e6224c29487450052059a00ac0150cce00ac0c74015802a05bc00f83d107a60e2c34b83810cce17c429887e50faa1f8c3e587dd178e00bc3d18315006e001c09983c30c5206442a484eb00863afc11c40378d560ffc01a861f1c0900be0b785f107a20f4c1c0869707660eb44de856f0ae22c740848b32802b00540e3869707a100ae0b7831f005d005600a81c707a20f4c1c080710cce007c0b785f10a621f743f187e5178e1cdc3ea802b0c3e160435f8b471a821ed41ef80c71bba0232015c5f1006a010c198855904da08fc1e681b5013900560e3802b007e026c00a80b4805f007c0b780190be214c430f850d1d4500ae6e98e2f05d100660378034800700743248643000600645ce80371a46013400d82e9009602ec6488d7f0bd2085c017829b04ca015402b8b3f004e30ac0f386130d960e9c0ee81f48033192401b86430006348c026801b05d200740a34003803a00dc02682db05b201d43218003181632b42d8801902863fec61c8cdb014e097420840198c8617a40288bbc80070134171803705b60b6403a864300062f9400c8b5b005e015402c8ff917d1006602682d905b6190c0018be505c600dc03a8ffb17d209740b74003809a0b8c01b82db05b201d43218003014e00642d883ef082210642fa825d06ee0db40158ffb03fe02545768cd319d204dc665402b85862ec412c8ba68033000c053804d05b2190c00c8c5923661bc4374814d16ee12342f891c48033013416c864300060b8c0248cbd029a00dc02682db05b201d432185e916ee123401586f10e8e1ba48e28ca304c20964365900b193632a41cd83d7068d000e02682e3006e0b6c16c80750c8617a40018c1d02863fb4130816e80070134171803705b60b6403a864300060dd41bb801902863fb4161816e8033306c0248c4a800716c402682e3006e0b6c16c80750c860064001802f010605345b240838c8617a40a18fed054205ba03ac63d0c8617a46b78c190dc200742d88075083200646248003028600bc1ab407586ea0ddc63a80491b0901360268371009a00dc31e864300ea0b446b7895b0506356a03ac04d02fe18441354051891a16a2026c0370c92190c6bf8d231356257417485c900a2256c11e801d017e025a01bc6490c8600dc0268d7f135630ac06c895d17f1013600e85e908a6121c2d48037012e3f5a01bc5e908a6121c2d485af0c7a190c01b804d05b60b6460c8be51ff62fa412e82210a1a074a026c01d0c8619242d78487006e2fe416e8c911afe17a422985a90106025c0b78ff9105500de00e84c5006e115c3b780da8003007c000840f027e01341e5806f0c3e01ce2868d5080df01cc04e801f00de00042079067027e0874029407384060002026c04d003d019e05e80b4809b05bc2f88001066a007406690ff0ec61d943c087cb21da194c33386710cde187c09f89dd0089000602680d100e617a400e80250bde17c40b7801f1c3a01bc056820d00ca0b3c000815b047202240498075059a068c181842f1a89013600f8367003e0cd4026861f016602c40338053032a1a3c2b3809d07fe01941a18a2080cf007c30f83ff21be0434032809c809b01cc2f8816f003a01341e28d50809b007c1ff804d1c3a1a3c032834311e1013603985ef004a013470e801d1af635441c08064809b033c00f86670cde0eec2898e2503da38740568277046a019c1288173009901ce00e8025066a01bc06a801f0ab20d9c06b81030ca641940b787c90d1e1e047b7853102c2199c33780731c5a0eea06bc61f0d7614c43f3876921be471c04e82b100a5035619a801d0086007c30f86530fa21da4037820d081e04fc70e831b1bee068a066c0d5019a0f4470e801f07fe0caa066c0d5003e080c0e381c3081e048c066813e81ab0cd47178d0e8003000409840638002018a061c001022502e600080b88183000470840bf800211ba05bc00105d502d60008ff48167000406140b18002038a055c00105e5014e0008052815300045e240a18002103204fc0011d3d0276000852c81170004572408780022d2a042c001107d01e6000890a80ef0004160406b80020aaa034c0011e5d019e000827280bb00047ed405b80023dda024c0011b690116000899e8087000415f4041800205a201ac00103050076286801d005b00040c180258826007a00ec0010a1a060c19a801d1c3a0afc00f8559081e04fc01280530d1e06546fb842f035a23c43b186670686054a012c00103060ffc158401d80021434101852d000214340c1801f20ce103c1ff8053043a04fa00bc10d057100461e38306801f000400e800f1fe900360368b3e80170004025822308de171471640098d2e0022002cd4107ae) (ReplayFast.packedGroup 6 0xf42007c003001a0a440b78005003e002c01a861f00c2003c2898e251c5a277402e801b03fa0f441da83af005e23a45dc843902f1003615a80050006007c005800d0022144c7128e2d0b82006c02782e9017e03cc04f822f1c6623bc18783ff02e601ac10684008023003400280030bd2007c00580870026187430f80450cde380422983ff00220c9464a840f141204fc03083c507960102009c00d00020014001801f081e0ffc09f830d0152004400f83ff041a103c09f800b01e60ba405d800500020c3415a80030bd2004c31486cb0baa37141698325004e34e432681710cde1f4400b831d0775004e002801f0002000c207813f061a02a400580130b5a0c9469c8d231a6e3244334844b041618b401e4013803e0ffc099820d081e04fc0058235000a03cc0b982e901760004001830d01520ad400982bb0cfe10042ec8119072e0c948fb8d391a46342c0dd866f0896084447f83bb0ace24ea008c00d0002000c2e1828b13a601842fe85d903360694099872a801b001400185e9003e002c01a861f0b02003409f86711a7214c43ee87751b662f1c35f8565002222cc2a8852306ea32f414582a680233894229801b00420ba2006c00d001f0dac00f80350c3e160400280030bd2002c45983eb014a154429887dd1b662f1c29180370d7e06ac35387551be61d1c01e907d197a0df46a1400d803e00d430f8005000617a40058e251c5a277422985c1003605841bf82e9013e09e405c80f31ede38cc06588ef0f060c3c05084d0800b000c00f800b0cbe0094310800502de0ca400681851a7208b471683ea801b000c32f8fd7000b0a2c14880468007007c005800f08a6000c002865f004a101c0528e2d041a0e240458af4800b000c002801f0016005400e800b003e000c0078015003600140618111015e191c65a8d8106ee04fc1e2800d0d9637746b284470069000e002800f003e002c008801b003203cc06181110006191435d8cb106ee04fc1e285ef0019006614782e3000200fa008c005001e114c00f800b0cbe0094310802d078a0f2c2c0828507ee17bc3478899116638b41c48047051e07a405083bd095e0d642664005801e0064002865f1fae011a002c01f0016001418282a7015d00160b785f1001e00a4008801902de002c65a8d81168e16ec1bb813f00622f2412d8ce1214a0e9c1d68005005d00c60a1814901dd00be005810d072e08340998007009e0b3c13182d3002e07cc051874b0c4d004601786430c72002c00f800f0032187c01a802902de1aec20783ff1b0604fc363814d0eae402c7fc83b31cda00440368dcb1fa900be00f800b005e0c1435d8d76805f05bc2f88d728053006471780c28033256c00d40159f5235da007c00b001e012c00a801902de0a2400f800f006a187c005851b07d635c422a85a88033003c005801f1c4a00a200ac01f001e002c00a816f0032146c014c0350c3e0fac2f88d808033003c005804a802b002c007804b003e003c01a861f0016144428d83eb1ae22d3c65e84550aa200541e283cb050a09e43478d93032a1f9436a8475011d005601a861f0a360fac09f837518ee3d840648188801f002c014802f0062000400f841305c619bc00c80150bde003a00ac00108260b8c00a4019803e44bc000809708260b8c0d8801880831544337805300863d8476681610fb60e5c3a78414806300bc00580290b96007c209816f066219bc2f890ed1ada32e46c087e30b6a103c1ff861f0f9604fc0428a09046a2bec02086db1aee18e46c1402f801600a400f8031005e103c09f8397003e0ffc000804d831e0bd2018c031005f000400f841305c6095c0058325005e17bc05740318016007c000816f081e0ffc09f837f1c4a011430f85f100ca24ec2198d65031e001c1e84029803e0134014838906cd00a6000801f001600a40b78331082619bc2f88d8118c20ffc30f82d9006209146814029882600a2026c01f0826002c014801f02de17c419880af00623894022861f1ad613146b9401d803a0b8a017c02f02dd012e71288b2807f018c2f781e8805f025c2d44029844e0d9a00cc001081e025c09f82390536464c0db8254802b0c9469a400f864a38e464a82211a4d002e333800b0bd2007c29887dd002a003c14582e9019600a400c850d0c3e0b1a014c0150016003c145818505d216fc073802916fa02fc556921b0f6500a600a800b001e0a2c17480f3017609fc15a85bf01ce00a4735908d0fa6063c1e785910e2e001a014c0150016003c14582e901ce07bc07980bb052a0ad433385e9003e14c43ee8bc7071a0e042df8667005219e405580370a9206dc013822502bd00a601b8012801f005415a800b0b7e199c76585fd0056144c3d985d70bb20e2c023854d05d20c3407087ad001d0056333800b0bd2007c29887dd178e00dc333800b052200ac2df8e070266003e0c783d08017003c00a801f001604fc32f82e3022218a420780350c3e16046ee80970b52114c11c831702b60ef2005c38b002a003c00f8029078a00bc171811103160ad407380e107020e34333800d001617bc90d8531155a1f745e380370c6a083401f8081004e1b2c169403f82220a6c59f86cb05723f9a006c0970536003411c402f86e2011a014c00f002a00a41c582e905c62bd4129804d067900a600f813f081e0054007865f05c6))) (q (q (ReplayFast.packedGroup 5 0x34004850b001e09e40058133003e44bc459851309e60ef4019817905922832005c007001218a400581650779002e31980070012002c003801f0c3e37742de8b7c801f063c003816b000e00242f78555001a067c28583db07c6003c23a8541003e000c89788b31f3a00440318481064e03fc754865300e201ec3e28bd302de37840628f3504e9004600186970d8a0c642f290ae801f001c006819f00121a5c6e5800b81e222ca004c007001a007c30f80130012063c81d850d168100260038013003e187c00686970012143470e81a716821532004c01f000600341ed8011001e005404b80dd03d204140f2863f001616ac004806900b603a2004c0030ef6082432f82ad0011005600383db0026007c00180110c3e05bc15385f11aae37346898145029a13fc38286da801f003c0034013803e056c008400d803e001c006861f000601cc0be4011800e028400187de801b004c0038285001a007c0bc8011000611d42c4815b0a1617bc0c78279164e2182008c0070b02187c347847502f2065c2c48017077a056c2aa85ef1e9e44bc13c88b3002a004200bc4e500c500360068013800e0284007c0030fbe007a006c00702f2007c2c0861f00060a141ed800f0a26004c0c78279086e47f410687230fe2363c0e585690af21afc00684bb1aa2199c09f850b1c4a205c12581ed02161b6c27f4013800e003c0bc801f0b02187c142868f032e0f6c28680130aaa17bc7a78279002a1a6c3ed87dd0fc637845e382c70f961afc32985692125004e00f8e1d00260056333867113ba04fa009c0070046143400f85810c3e000c015809903d2083c06e81e508a618fc0698d7b0036012409381c8801f001c00f8581050a1a3c4598409225e004c70e80230d42114c007820e80271a3c0098071012a3bcc13c4013820a07a42298df480231a6c3ed87dd0f362f1c2b086be801f0264015400d800e187c2c086710d7d002e003850b0a1a168425c83a105de23bc03f4007803e00d41ff800b013a02c40598035064a001c029800d0ace010a006c0350002063a003c007006a002c04e8433064a00040018413081e343409f82e30545002e01a8005800205f2001c005003e002c01a861f055a04fc001800d052205bc18a85e9068204cc33890ed0c5244cc3f1400b800a000c0068001031e3c8a002c00f003e0ffc007800d00060a448588005001608340088013002a08c41be803905b245d40cd805f05cd005603090ad000200540e183d11faa04cc06385d50c6a02340824015809a0e5a009d0ad2162170400d80c10cfe381c02d81a9046604641cb4011800600341488005001638944ee801b005e) (ReplayFast.packedGroup 2 0x48c009814f0019004e127877304d100461ff8008801f002400380030826006c08d804f031a144c120813f072605bc002861f060e048c852800d835204645dc400b800e002400183250c3e142c2fa83ff0ca61f1c3e787d10eea2f1c3be87691e2e103c01d891b0cce04fc03e8307034500160028009800e)) (q (ReplayFast.packedGroup 1 0x600480010296001c00280030e8100160048001000e002400884130036114c002861f05c6063c0a5814d02de000c005800f0092103c09f8391021a) (ReplayFast.packedGroup 0 0x7c00380090002187c19280031a25))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28407 : (runProg 6 (evenMask 217) (s28407,get4 s28407 0) p28407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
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
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6695 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h56 h60 h64 h78 h80 h87 h112 h118 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u110 := (R u128 (R u112 (R u80 Z2477 80) 112) 128)
  have u108 := (R u128 (R u112 (R u80 Z2480 80) 112) 128)
  have u104 := (R u128 (R u112 (R u80 Z2481 80) 112) 128)
  have u49 := Z2488
  have u113 := Z2489
  have u126 := (R u128 (R u127 (R u112 Z3293 112) 127) 128)
  have u96 := (R u128 (R u127 (R u112 Z3300 112) 127) 128)
  have good : Claims4 f s28407 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4050 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z776 u111 111),(R Z5444 u96 96),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u30 Z1525 30),(R Z6994 u28 28),(R u30 Z1525 30),(R u30 Z1525 30)⟩,(R Z2678 u124 124)⟩,⟨⟨Z173,(R Z4558 u96 96),Z173,Z173⟩,⟨Z1025,(R Z5990 u28 28),Z1025,Z1025⟩,⟨(R u107 Z1828 107),Z7408,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z309,(R (R Z4919 u78 78) u126 126),Z309,Z309⟩,⟨(R u23 Z1161 23),Z6438,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u56 Z2052 56),Z7624,(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z3397⟩,⟨⟨Z501,(R (R Z5138 u78 78) u96 96),Z501,Z501⟩,⟨Z1337,(R Z6800 u104 104),Z1337,Z1337⟩,⟨(R u45 Z2337 45),(R Z7844 u118 118),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4142 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z906,Z5600,Z906,Z906⟩,⟨(R u30 Z1541 30),(R Z7091 u118 118),(R u30 Z1541 30),(R u30 Z1541 30)⟩,(R u56 Z2749 56)⟩,⟨⟨Z192,(R Z4749 u126 126),Z192,Z192⟩,⟨Z1041,Z6094,Z1041,Z1041⟩,⟨Z1879,(R Z7448 u28 28),Z1879,Z1879⟩,(R u60 (R Z3076 u28 28) 60)⟩,⟨⟨Z356,(R Z5014 u96 96),Z356,Z356⟩,⟨(R u56 (R u23 Z1208 23) 56),Z6526,(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z2177,Z7668,Z2177,Z2177⟩,Z3462⟩,⟨⟨(R u107 Z551 107),(R (R Z5170 u78 78) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1385 u28 28),Z6827,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u113 Z2515 113),Z3722⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4159 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z941 23),(R Z5666 u96 96),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u127 Z1614 127),(R Z7161 u104 104),(R u127 Z1614 127),(R u127 Z1614 127)⟩,(R u56 Z2850 56)⟩,⟨⟨(R u65 Z232 65),Z4791,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1100 30),Z6182,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1943,(R Z7506 u104 104),Z1943,Z1943⟩,(R u128 (R u127 Z3238 127) 128)⟩,⟨⟨(R u80 Z384 80),(R Z5067 u78 78),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R (R Z1253 u96 96) u120 120),(R (R Z6658 u104 104) u118 118),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨(R u107 Z2232 107),(R Z7723 u118 118),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3536⟩,⟨⟨(R u80 Z602 80),(R Z5258 u96 96),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1411,(R Z6869 u104 104),Z1411,Z1411⟩,(R u113 Z2551 113),Z3817⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4332 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z996,(R Z5754 u96 96),Z996,Z996⟩,⟨Z1770,Z7233,Z1770,Z1770⟩,(R u113 Z2934 113)⟩,⟨⟨Z276,Z4868,Z276,Z276⟩,⟨(R Z1142 u94 94),(R Z6334 u118 118),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R (R Z1994 u110 110) u118 118),(R Z7557 u118 118),(R (R Z1994 u110 110) u118 118),(R (R Z1994 u110 110) u118 118)⟩,Z3328⟩,⟨⟨Z459,(R Z5096 u78 78),Z459,Z459⟩,⟨Z1301,(R Z6738 u28 28),Z1301,Z1301⟩,⟨(R u45 Z2307 45),(R Z7805 u104 104),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3615⟩,⟨⟨(R Z665 u78 78),(R Z5342 u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1503,(R Z6940 u104 104),Z1503,Z1503⟩,(R u113 Z2614 113),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4116 u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u80 (R Z824 u78 78) 80) u96 96),(R Z5464 u96 96),(R (R u80 (R Z824 u78 78) 80) u96 96),(R (R u80 (R Z824 u78 78) 80) u96 96)⟩,⟨(R u30 Z1529 30),Z7017,(R u30 Z1529 30),(R u30 Z1529 30)⟩,(R u49 Z2688 49)⟩,⟨⟨Z177,(R Z4564 u96 96),Z177,Z177⟩,⟨Z1029,(R Z6014 u118 118),Z1029,Z1029⟩,⟨Z1850,(R Z7424 u28 28),Z1850,Z1850⟩,Z2999⟩,⟨⟨Z330,Z4946,Z330,Z330⟩,⟨(R u23 Z1165 23),Z6462,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u56 Z2059 56),(R Z7637 u104 104),(R u56 Z2059 56),(R u56 Z2059 56)⟩,Z3418⟩,⟨⟨(R Z508 u78 78),(R Z5142 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1347,Z6806,Z1347,Z1347⟩,(R u45 (R u43 Z2395 43) 45),Z3682⟩⟩,⟨⟨⟨Z35,(R Z4147 u78 78),Z35,Z35⟩,⟨Z921,(R Z5609 u96 96),Z921,Z921⟩,⟨Z1573,(R Z7112 u104 104),Z1573,Z1573⟩,Z2787⟩,⟨⟨(R u1 Z199 1),(R Z4755 u78 78),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1067,Z6118,Z1067,Z1067⟩,⟨(R (R Z1888 u104 104) u108 108),(R Z7464 u118 118),(R (R Z1888 u104 104) u108 108),(R (R Z1888 u104 104) u108 108)⟩,(R u45 Z3113 45)⟩,⟨⟨Z363,(R Z5027 u126 126),Z363,Z363⟩,⟨(R u56 Z1214 56),(R (R Z6546 u28 28) u104 104),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R (R Z2203 u108 108) u110 110),(R Z7673 u104 104),(R (R Z2203 u108 108) u110 110),(R (R Z2203 u108 108) u110 110)⟩,Z3488⟩,⟨⟨(R u107 Z558 107),Z5199,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1389,(R Z6840 u28 28),Z1389,Z1389⟩,(R u113 Z2519 113),Z3738⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4168 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z971,(R Z5691 u126 126),Z971,Z971⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z7167 u118 118),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u56 Z2859 56)⟩,⟨⟨Z244,(R Z4811 u126 126),Z244,Z244⟩,⟨(R u30 Z1106 30),Z6202,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1962,Z7510,Z1962,Z1962⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨Z391,(R Z5076 u78 78),Z391,Z391⟩,⟨Z1278,Z6682,Z1278,Z1278⟩,⟨(R u107 Z2239 107),(R Z7746 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3559⟩,⟨⟨(R Z615 u108 108),(R Z5269 u96 96),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1447,(R Z6874 u118 118),Z1447,Z1447⟩,(R u113 Z2558 113),Z3828⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4474 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1005,(R Z5762 u96 96),Z1005,Z1005⟩,⟨Z1775,(R Z7249 u28 28),Z1775,Z1775⟩,(R u60 Z2947 60)⟩,⟨⟨Z286,(R Z4892 u126 126),Z286,Z286⟩,⟨(R (R Z1147 u94 94) u118 118),Z6370,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨Z2018,(R Z7562 u118 118),Z2018,Z2018⟩,Z3353⟩,⟨⟨Z472,(R (R Z5117 u78 78) u96 96),Z472,Z472⟩,⟨Z1306,(R Z6754 u28 28),Z1306,Z1306⟩,⟨(R u45 Z2311 45),(R Z7821 u104 104),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3619⟩,⟨⟨Z724,(R Z5371 u126 126),Z724,Z724⟩,⟨Z1509,(R Z6955 u118 118),Z1509,Z1509⟩,Z2628,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4127 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5471 u96 96) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u30 Z1533 30),(R Z7024 u104 104),(R u30 Z1533 30),(R u30 Z1533 30)⟩,(R u113 Z2720 113)⟩,⟨⟨Z182,(R Z4568 u96 96),Z182,Z182⟩,⟨Z1033,Z6050,Z1033,Z1033⟩,⟨Z1859,(R Z7430 u118 118),Z1859,Z1859⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R Z347 u87 87),(R Z4981 u96 96),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1172 23),(R Z6478 u118 118),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7647 u28 28),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3436⟩,⟨⟨Z512,(R (R Z5150 u78 78) u96 96),Z512,Z512⟩,⟨(R Z1354 u94 94),Z6815,(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u113 Z2507 113),Z3707⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4151 u78 78) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z926,(R Z5630 u126 126),Z926,Z926⟩,⟨Z1578,(R (R Z7133 u28 28) u118 118),Z1578,Z1578⟩,(R u127 Z2827 127)⟩,⟨⟨(R u1 Z211 1),(R Z4759 u78 78),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1089 u87 87),Z6142,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u45 Z1905 45),(R (R Z7475 u104 104) u118 118),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨Z372,(R Z5058 u78 78),Z372,Z372⟩,⟨(R u56 Z1219 56),(R Z6606 u104 104),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u43 Z2213 43),(R Z7678 u118 118),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3496⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5220 u126 126),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1393,(R (R Z6844 u28 28) u118 118),Z1393,Z1393⟩,(R u49 Z2526 49),Z3769⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4184 u78 78) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z985 u87 87),(R Z5710 u96 96),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7191,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨Z262,(R Z4847 u126 126),Z262,Z262⟩,⟨(R u30 Z1112 30),(R Z6218 u118 118),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1966,(R Z7526 u28 28),Z1966,Z1966⟩,Z3318⟩,⟨⟨Z406,(R (R Z5086 u78 78) u126 126),Z406,Z406⟩,⟨Z1284,Z6713,Z1284,Z1284⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R (R Z7755 u28 28) u104 104) u118 118),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3575⟩,⟨⟨(R u45 Z631 45),Z5279,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1464 u96 96) u124 124),Z6889,(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,(R u49 Z2588 49),Z3832⟩⟩,⟨⟨⟨Z141,(R Z4514 u96 96),Z141,Z141⟩,⟨Z1016,(R (R Z5777 u96 96) u126 126),Z1016,Z1016⟩,⟨Z1781,(R Z7281 u104 104),Z1781,Z1781⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z295 u78 78),(R Z4908 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1153 23),Z6402,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2034,Z7575,Z2034,Z2034⟩,Z3375⟩,⟨⟨Z480,(R Z5121 u78 78),Z480,Z480⟩,⟨(R u30 Z1314 30),(R Z6783 u28 28),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u109 Z2324 109),(R Z7828 u118 118),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3637⟩,⟨⟨(R Z749 u16 16),(R Z5376 u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1515 u94 94),Z6966,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u60 (R u56 Z2646 56) 60),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4132 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5588 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u30 Z1537 30),(R Z7031 u118 118),(R u30 Z1537 30),(R u30 Z1537 30)⟩,(R u56 Z2736 56)⟩,⟨⟨Z187,(R Z4688 u126 126),Z187,Z187⟩,⟨Z1037,Z6074,Z1037,Z1037⟩,⟨Z1863,(R Z7438 u104 104),Z1863,Z1863⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z351 u87 87),(R Z5002 u96 96),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1204 23),Z6506,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7661 u104 104),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3452⟩,⟨⟨(R u43 Z532 43),(R Z5159 u78 78),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R Z1359 u94 94),(R Z6823 u104 104),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u113 Z2511 113),Z3715⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4155 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z932,(R Z5661 u126 126),Z932,Z932⟩,⟨(R u23 Z1586 23),(R Z7154 u118 118),(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u56 Z2843 56)⟩,⟨⟨(R u65 Z225 65),(R (R Z4766 u78 78) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1094 u87 87),(R Z6154 u118 118),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 Z1930 109),Z7481,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u30 Z3167 30)⟩,⟨⟨(R Z379 u16 16),(R (R Z5063 u78 78) u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R (R Z1249 u87 87) u96 96) u120 120),(R Z6638 u118 118),(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R (R Z1249 u87 87) u96 96) u120 120)⟩,⟨(R u43 Z2222 43),(R Z7683 u118 118),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3515⟩,⟨⟨(R u80 Z592 80),Z5247,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1407,(R Z6859 u118 118),Z1407,Z1407⟩,(R u49 Z2530 49),Z3801⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4232,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z990,(R Z5730 u126 126),Z990,Z990⟩,⟨Z1755,(R Z7198 u118 118),Z1755,Z1755⟩,(R u49 Z2911 49)⟩,⟨⟨Z269,(R Z4860 u96 96),Z269,Z269⟩,⟨Z1122,Z6298,Z1122,Z1122⟩,⟨Z1976,(R Z7542 u118 118),Z1976,Z1976⟩,Z3323⟩,⟨⟨(R u65 Z440 65),(R (R Z5092 u78 78) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1292,Z6726,Z1292,Z1292⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7761 u28 28),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3603⟩,⟨⟨(R u109 Z659 109),(R Z5296 u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 Z1468 30),Z6898,(R u30 Z1468 30),(R u30 Z1468 30)⟩,(R u113 Z2604 113),Z3854⟩⟩,⟨⟨⟨Z159,(R Z4548 u126 126),Z159,Z159⟩,⟨Z1020,Z5958,Z1020,Z1020⟩,⟨(R u107 Z1815 107),Z7399,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2982⟩,⟨⟨(R Z299 u78 78),(R Z4912 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1157 23),Z6422,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R (R Z2043 u104 104) u111 111),(R (R Z7619 u104 104) u118 118),(R (R Z2043 u104 104) u111 111),(R (R Z2043 u104 104) u111 111)⟩,Z3392⟩,⟨⟨Z489,(R Z5129 u78 78),Z489,Z489⟩,⟨(R u30 Z1326 30),Z6790,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R Z7837 u104 104) u118 118),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,Z3654⟩,⟨⟨(R u80 Z753 80),(R Z5388 u126 126),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u30 Z1520 30),(R Z6978 u118 118),(R u30 Z1520 30),(R u30 Z1520 30)⟩,Z2670,(R Z3980 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4052 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u112 (R u80 Z810 80) 112),(R Z5452 u126 126),(R u112 (R u80 Z810 80) 112),(R u112 (R u80 Z810 80) 112)⟩,⟨(R u30 Z1526 30),(R (R Z6995 u28 28) u104 104),(R u30 Z1526 30),(R u30 Z1526 30)⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z174,(R Z4559 u96 96),Z174,Z174⟩,⟨Z1026,(R Z5991 u28 28),Z1026,Z1026⟩,⟨Z1833,Z7411,Z1833,Z1833⟩,(R Z2996 u124 124)⟩,⟨⟨(R u23 Z310 23),(R Z4927 u96 96),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1162 23),Z6442,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2053,Z7625,Z2053,Z2053⟩,Z3399⟩,⟨⟨Z505,(R Z5139 u78 78),Z505,Z505⟩,⟨Z1341,Z6801,Z1341,Z1341⟩,⟨(R u45 Z2338 45),Z7846,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4144 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z907,Z5602,Z907,Z907⟩,⟨(R u30 Z1544 30),Z7095,(R u30 Z1544 30),(R u30 Z1544 30)⟩,(R u56 Z2750 56)⟩,⟨⟨Z193,(R Z4751 u78 78),Z193,Z193⟩,⟨Z1042,Z6102,Z1042,Z1042⟩,⟨(R (R Z1884 u104 104) u108 108),(R (R Z7449 u28 28) u118 118),(R (R Z1884 u104 104) u108 108),(R (R Z1884 u104 104) u108 108)⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨Z357,(R Z5015 u96 96),Z357,Z357⟩,⟨(R u23 Z1209 23),(R Z6538 u28 28),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2178,(R Z7669 u118 118),Z2178,Z2178⟩,Z3463⟩,⟨⟨(R u107 Z554 107),(R (R Z5176 u78 78) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1386,(R Z6829 u28 28),Z1386,Z1386⟩,(R u113 Z2516 113),Z3733⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4160 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z953 23),(R (R Z5670 u96 96) u126 126),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R u127 Z1617 127),(R Z7163 u118 118),(R u127 Z1617 127),(R u127 Z1617 127)⟩,(R u56 Z2852 56)⟩,⟨⟨(R u65 Z233 65),Z4793,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u30 Z1103 30),Z6186,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1955,Z7507,Z1955,Z1955⟩,(R u128 (R u127 Z3239 127) 128)⟩,⟨⟨Z385,(R (R Z5071 u78 78) u126 126),Z385,Z385⟩,⟨Z1254,(R Z6662 u104 104),Z1254,Z1254⟩,⟨(R u107 Z2233 107),(R Z7728 u118 118),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3540⟩,⟨⟨(R u80 Z603 80),Z5262,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1412,(R (R Z6870 u104 104) u118 118),Z1412,Z1412⟩,(R u113 Z2552 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4362 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z999,(R Z5755 u96 96),Z999,Z999⟩,⟨Z1771,(R Z7234 u118 118),Z1771,Z1771⟩,(R u113 Z2937 113)⟩,⟨⟨Z277,Z4869,Z277,Z277⟩,⟨(R (R Z1143 u94 94) u118 118),Z6350,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨(R (R (R Z1995 u104 104) u110 110) u118 118),Z7558,(R (R (R Z1995 u104 104) u110 110) u118 118),(R (R (R Z1995 u104 104) u110 110) u118 118)⟩,Z3337⟩,⟨⟨Z460,(R (R Z5100 u78 78) u126 126),Z460,Z460⟩,⟨Z1302,(R Z6742 u104 104),Z1302,Z1302⟩,⟨(R u45 Z2308 45),(R Z7806 u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3616⟩,⟨⟨(R u30 Z679 30),(R Z5353 u96 96),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1504,Z6941,Z1504,Z1504⟩,(R u113 Z2616 113),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4124 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5465 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u30 Z1530 30),(R Z7018 u118 118),(R u30 Z1530 30),(R u30 Z1530 30)⟩,Z2705⟩,⟨⟨Z179,(R Z4565 u96 96),Z179,Z179⟩,⟨Z1030,Z6022,Z1030,Z1030⟩,⟨Z1853,Z7427,Z1853,Z1853⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨Z333,(R Z4950 u126 126),Z333,Z333⟩,⟨(R u23 Z1166 23),Z6466,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u56 Z2061 56),(R Z7639 u118 118),(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z3432⟩,⟨⟨Z509,(R (R Z5146 u78 78) u126 126),Z509,Z509⟩,⟨Z1348,(R Z6808 u28 28),Z1348,Z1348⟩,(R u49 Z2502 49),Z3683⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4148 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z922,(R Z5610 u96 96),Z922,Z922⟩,⟨(R u23 Z1574 23),(R Z7114 u118 118),(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R u56 (R u23 Z2791 23) 56)⟩,⟨⟨(R u1 Z200 1),(R Z4756 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1076,Z6122,Z1076,Z1076⟩,⟨(R (R Z1889 u104 104) u108 108),Z7466,(R (R Z1889 u104 104) u108 108),(R (R Z1889 u104 104) u108 108)⟩,(R u45 Z3115 45)⟩,⟨⟨Z365,(R Z5040 u126 126),Z365,Z365⟩,⟨(R u56 Z1216 56),(R Z6550 u28 28),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R (R Z2204 u108 108) u110 110),(R (R Z7674 u104 104) u118 118),(R (R Z2204 u108 108) u110 110),(R (R Z2204 u108 108) u110 110)⟩,Z3491⟩,⟨⟨Z565,Z5202,Z565,Z565⟩,⟨Z1390,(R Z6841 u28 28),Z1390,Z1390⟩,(R u113 Z2521 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4181 u78 78) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z982,(R Z5696 u126 126),Z982,Z982⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7168 u118 118),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z247,(R Z4828 u96 96),Z247,Z247⟩,⟨(R u30 Z1109 30),Z6206,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1963,(R Z7518 u118 118),Z1963,Z1963⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R u80 Z393 80),(R Z5077 u78 78),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1279,(R Z6690 u118 118),Z1279,Z1279⟩,⟨(R u107 Z2240 107),(R (R Z7748 u28 28) u104 104),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3560⟩,⟨⟨Z618,(R Z5270 u96 96),Z618,Z618⟩,⟨Z1453,Z6875,Z1453,Z1453⟩,(R Z2574 u118 118),Z3829⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4476 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1008,(R (R Z5766 u96 96) u126 126),Z1008,Z1008⟩,⟨Z1778,(R Z7255 u28 28),Z1778,Z1778⟩,(R u60 Z2949 60)⟩,⟨⟨Z289,(R Z4904 u78 78),Z289,Z289⟩,⟨(R u23 Z1149 23),Z6374,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2020,(R Z7572 u104 104),Z2020,Z2020⟩,Z3357⟩,⟨⟨Z474,(R Z5118 u78 78),Z474,Z474⟩,⟨Z1307,(R Z6758 u104 104),Z1307,Z1307⟩,⟨(R u45 Z2312 45),(R Z7823 u118 118),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3620⟩,⟨⟨(R Z746 u16 16),(R Z5373 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1510,Z6959,Z1510,Z1510⟩,(R u60 (R u56 Z2633 56) 60),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4129 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5475,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u30 Z1534 30),(R Z7027 u118 118),(R u30 Z1534 30),(R u30 Z1534 30)⟩,(R u113 Z2725 113)⟩,⟨⟨Z183,(R (R Z4582 u96 96) u126 126),Z183,Z183⟩,⟨Z1034,Z6054,Z1034,Z1034⟩,⟨Z1860,Z7431,Z1860,Z1860⟩,(R u107 Z3041 107)⟩,⟨⟨Z348,(R Z4989 u126 126),Z348,Z348⟩,⟨(R u23 Z1173 23),Z6482,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7648 u28 28) u118 118),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3437⟩,⟨⟨(R u43 Z519 43),(R (R Z5151 u78 78) u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1355 u94 94),Z6818,(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u113 Z2508 113),Z3708⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4152 u78 78) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z927,(R Z5636 u126 126),Z927,Z927⟩,⟨(R u23 Z1580 23),(R Z7134 u28 28),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u127 Z2830 127)⟩,⟨⟨(R u1 Z213 1),(R Z4760 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1090 u87 87),(R Z6145 u104 104),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 Z1918 109),(R Z7476 u104 104),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z374 u16 16),(R Z5060 u78 78),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u56 Z1220 56),Z6610,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u43 Z2214 43),Z7679,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3498⟩,⟨⟨(R Z589 u28 28),(R Z5237 u96 96),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1394,(R Z6845 u28 28),Z1394,Z1394⟩,(R u49 Z2527 49),Z3771⟩⟩,⟨⟨⟨Z87,(R Z4214 u96 96),Z87,Z87⟩,⟨Z986,(R Z5711 u96 96),Z986,Z986⟩,⟨Z1731,(R Z7192 u28 28),Z1731,Z1731⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨Z263,(R Z4849 u96 96),Z263,Z263⟩,⟨(R u30 Z1113 30),Z6222,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1967,(R (R Z7527 u28 28) u118 118),Z1967,Z1967⟩,Z3319⟩,⟨⟨(R u1 Z414 1),(R Z5089 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1286,Z6719,Z1286,Z1286⟩,⟨(R u43 Z2246 43),(R (R Z7756 u28 28) u104 104),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3598⟩,⟨⟨(R u45 Z633 45),(R Z5283 u126 126),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1465 u96 96) u124 124),(R Z6895 u104 104),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,(R u49 Z2591 49),Z3842⟩⟩,⟨⟨⟨Z150,(R Z4515 u96 96),Z150,Z150⟩,⟨Z1017,Z5789,Z1017,Z1017⟩,⟨Z1782,Z7285,Z1782,Z1782⟩,(R u60 Z2962 60)⟩,⟨⟨Z296,(R Z4909 u78 78),Z296,Z296⟩,⟨(R u23 Z1154 23),Z6406,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2035,(R (R Z7593 u28 28) u118 118),Z2035,Z2035⟩,Z3376⟩,⟨⟨Z483,(R (R Z5125 u78 78) u126 126),Z483,Z483⟩,⟨Z1317,(R Z6787 u104 104),Z1317,Z1317⟩,⟨(R u109 Z2325 109),(R (R Z7833 u104 104) u118 118),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3639⟩,⟨⟨Z750,(R (R Z5380 u96 96) u126 126),Z750,Z750⟩,⟨(R Z1516 u94 94),(R Z6967 u118 118),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u56 Z2647 56),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4137 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,Z5592,Z883,Z883⟩,⟨(R u30 Z1538 30),(R Z7049 u118 118),(R u30 Z1538 30),(R u30 Z1538 30)⟩,(R u56 Z2737 56)⟩,⟨⟨Z188,(R Z4733 u78 78),Z188,Z188⟩,⟨Z1038,(R Z6078 u104 104),Z1038,Z1038⟩,⟨Z1866,(R Z7440 u118 118),Z1866,Z1866⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R Z352 u87 87),(R Z5010 u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u56 (R u23 Z1205 23) 56),(R Z6510 u104 104),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z2155,Z7664,Z2155,Z2155⟩,Z3454⟩,⟨⟨(R u107 Z542 107),(R (R Z5163 u78 78) u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1360,Z6824,Z1360,Z1360⟩,(R u113 Z2512 113),Z3716⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4156 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z933,(R Z5663 u96 96),Z933,Z933⟩,⟨(R u23 Z1589 23),(R Z7158 u104 104),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u56 Z2844 56)⟩,⟨⟨(R u65 Z226 65),(R Z4774 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1095,Z6162,Z1095,Z1095⟩,⟨(R u109 Z1931 109),(R Z7483 u118 118),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u30 Z3176 30)⟩,⟨⟨Z380,(R Z5064 u78 78),Z380,Z380⟩,⟨(R (R Z1250 u87 87) u120 120),Z6646,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u43 Z2223 43),(R (R Z7691 u28 28) u104 104),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3517⟩,⟨⟨Z594,(R Z5248 u96 96),Z594,Z594⟩,⟨Z1408,(R Z6863 u104 104),Z1408,Z1408⟩,(R u49 Z2531 49),Z3810⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4248 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z992,(R Z5736 u126 126),Z992,Z992⟩,⟨Z1756,Z7200,Z1756,Z1756⟩,(R u113 Z2921 113)⟩,⟨⟨Z271,(R Z4861 u96 96),Z271,Z271⟩,⟨Z1124,Z6302,Z1124,Z1124⟩,⟨(R (R (R Z1990 u104 104) u110 110) u118 118),(R Z7548 u118 118),(R (R (R Z1990 u104 104) u110 110) u118 118),(R (R (R Z1990 u104 104) u110 110) u118 118)⟩,Z3324⟩,⟨⟨(R u65 Z446 65),(R Z5093 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1293,(R Z6727 u118 118),Z1293,Z1293⟩,⟨(R u45 Z2299 45),(R (R Z7763 u28 28) u118 118),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3604⟩,⟨⟨(R u109 Z660 109),(R Z5301 u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u30 Z1470 30),Z6912,(R u30 Z1470 30),(R u30 Z1470 30)⟩,(R u113 Z2605 113),Z3858⟩⟩,⟨⟨⟨Z160,(R Z4554 u96 96),Z160,Z160⟩,⟨Z1021,Z5962,Z1021,Z1021⟩,⟨(R u107 Z1818 107),(R Z7401 u28 28),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2992⟩,⟨⟨Z300,(R Z4913 u78 78),Z300,Z300⟩,⟨(R u23 Z1158 23),(R Z6426 u104 104),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R (R Z2044 u104 104) u111 111),(R Z7620 u104 104),(R (R Z2044 u104 104) u111 111),(R (R Z2044 u104 104) u111 111)⟩,Z3393⟩,⟨⟨Z495,(R Z5130 u78 78),Z495,Z495⟩,⟨Z1327,Z6793,Z1327,Z1327⟩,⟨(R u45 Z2334 45),(R (R Z7838 u104 104) u118 118),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3656⟩,⟨⟨(R u80 Z755 80),(R Z5395 u126 126),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u30 Z1521 30),Z6979,(R u30 Z1521 30),(R u30 Z1521 30)⟩,(R (R Z2675 u120 120) u124 124),(R Z4010 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4082 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u112 (R u80 Z812 80) 112),(R Z5454 u96 96),(R u112 (R u80 Z812 80) 112),(R u112 (R u80 Z812 80) 112)⟩,⟨(R u30 Z1527 30),(R (R Z6997 u28 28) u118 118),(R u30 Z1527 30),(R u30 Z1527 30)⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨Z175,(R Z4560 u96 96),Z175,Z175⟩,⟨Z1027,Z6002,Z1027,Z1027⟩,⟨Z1837,(R Z7417 u104 104),Z1837,Z1837⟩,(R Z2997 u126 126)⟩,⟨⟨(R u23 Z317 23),(R Z4935 u126 126),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u23 Z1163 23),Z6450,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u56 Z2055 56),(R Z7627 u118 118),(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z3412⟩,⟨⟨(R Z506 u78 78),(R Z5140 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1342,(R Z6802 u118 118),Z1342,Z1342⟩,⟨(R u45 Z2339 45),(R Z7849 u118 118),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4145 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z908,(R Z5606 u126 126),Z908,Z908⟩,⟨(R u30 Z1545 30),(R Z7101 u104 104),(R u30 Z1545 30),(R u30 Z1545 30)⟩,Z2754⟩,⟨⟨Z194,(R Z4752 u78 78),Z194,Z194⟩,⟨(R u23 Z1044 23),Z6110,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R (R Z1885 u104 104) u108 108),(R Z7450 u28 28),(R (R Z1885 u104 104) u108 108),(R (R Z1885 u104 104) u108 108)⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨Z359,(R (R Z5019 u96 96) u126 126),Z359,Z359⟩,⟨(R u56 (R u23 Z1210 23) 56),(R Z6542 u28 28),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z2201,Z7670,Z2201,Z2201⟩,Z3464⟩,⟨⟨(R u107 Z556 107),(R (R Z5181 u78 78) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1387,(R Z6833 u104 104),Z1387,Z1387⟩,(R u113 Z2517 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4164 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z960,(R Z5678 u126 126),Z960,Z960⟩,⟨(R (R Z1619 u87 87) u96 96),Z7164,(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,(R u56 Z2853 56)⟩,⟨⟨(R u65 Z237 65),(R Z4797 u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1104 30),Z6190,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1956,(R Z7508 u118 118),Z1956,Z1956⟩,(R u128 (R u127 Z3241 127) 128)⟩,⟨⟨(R u80 Z387 80),(R Z5073 u78 78),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1275,(R Z6666 u104 104),Z1275,Z1275⟩,⟨(R u107 Z2234 107),(R (R Z7742 u28 28) u104 104),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3553⟩,⟨⟨Z605,(R Z5266 u126 126),Z605,Z605⟩,⟨Z1441,(R Z6871 u104 104),Z1441,Z1441⟩,(R u113 Z2556 113),Z3826⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4430 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1001,(R (R Z5759 u96 96) u126 126),Z1001,Z1001⟩,⟨Z1772,(R Z7242 u104 104),Z1772,Z1772⟩,Z2942⟩,⟨⟨Z283,Z4870,Z283,Z283⟩,⟨(R (R Z1145 u94 94) u118 118),Z6358,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,⟨Z1996,Z7559,Z1996,Z1996⟩,Z3339⟩,⟨⟨Z470,(R Z5115 u78 78),Z470,Z470⟩,⟨Z1304,(R Z6744 u118 118),Z1304,Z1304⟩,⟨(R u45 Z2309 45),(R Z7808 u118 118),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3617⟩,⟨⟨(R u30 Z688 30),(R Z5361 u126 126),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1506,(R Z6942 u118 118),Z1506,Z1506⟩,(R u113 Z2617 113),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4125 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5466 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u30 Z1531 30),(R Z7022 u104 104),(R u30 Z1531 30),(R u30 Z1531 30)⟩,(R u113 Z2718 113)⟩,⟨⟨Z180,(R Z4566 u96 96),Z180,Z180⟩,⟨Z1031,Z6034,Z1031,Z1031⟩,⟨Z1856,(R Z7428 u104 104),Z1856,Z1856⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨Z341,(R Z4956 u96 96),Z341,Z341⟩,⟨(R u23 Z1167 23),(R Z6470 u104 104),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u56 Z2065 56),(R Z7644 u28 28),(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z3433⟩,⟨⟨(R Z510 u78 78),(R (R Z5148 u78 78) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1349,(R Z6812 u104 104),Z1349,Z1349⟩,(R u49 Z2505 49),Z3684⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4149 u78 78) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z923,(R Z5611 u96 96),Z923,Z923⟩,⟨Z1575,Z7115,Z1575,Z1575⟩,(R u56 (R u23 Z2794 23) 56)⟩,⟨⟨(R u1 Z201 1),(R Z4757 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1077,(R Z6130 u28 28),Z1077,Z1077⟩,⟨Z1890,(R Z7470 u118 118),Z1890,Z1890⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨Z366,(R Z5045 u126 126),Z366,Z366⟩,⟨(R u56 Z1217 56),(R (R Z6554 u28 28) u118 118),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R Z2205 u108 108),(R Z7675 u104 104),(R Z2205 u108 108),(R Z2205 u108 108)⟩,Z3493⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z5206 u126 126),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1391,(R (R Z6842 u28 28) u104 104),Z1391,Z1391⟩,Z2522,Z3763⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4182 u78 78) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z983 u87 87),(R Z5708 u96 96),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7170,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨Z249,(R Z4836 u126 126),Z249,Z249⟩,⟨(R u30 Z1110 30),(R Z6210 u104 104),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1964,(R Z7523 u28 28),Z1964,Z1964⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u80 Z396 80),(R (R Z5078 u78 78) u96 96),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1281,(R Z6694 u118 118),Z1281,Z1281⟩,⟨(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R Z7750 u28 28) u118 118),(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R (R u107 Z2241 107) u108 108) u111 111)⟩,Z3561⟩,⟨⟨(R u45 Z622 45),(R Z5271 u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1461 u96 96) u124 124),Z6876,(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,Z2575,Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4508 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1014 u28 28),(R Z5768 u96 96),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1779,(R Z7266 u104 104),Z1779,Z1779⟩,(R u60 Z2957 60)⟩,⟨⟨Z292,(R Z4905 u78 78),Z292,Z292⟩,⟨(R u23 Z1151 23),(R Z6386 u118 118),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2021,Z7573,Z2021,Z2021⟩,Z3363⟩,⟨⟨Z475,(R Z5119 u78 78),Z475,Z475⟩,⟨(R u30 Z1312 30),Z6779,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u109 Z2322 109),Z7825,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3632⟩,⟨⟨(R Z747 u16 16),(R Z5374 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1513 u94 94),(R Z6961 u28 28),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u60 (R u56 Z2639 56) 60),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4130 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5482,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u30 Z1535 30),Z7028,(R u30 Z1535 30),(R u30 Z1535 30)⟩,(R u113 Z2726 113)⟩,⟨⟨Z185,(R (R Z4584 u96 96) u126 126),Z185,Z185⟩,⟨Z1035,Z6058,Z1035,Z1035⟩,⟨Z1861,Z7432,Z1861,Z1861⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R Z349 u87 87),(R Z4992 u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1201,Z6486,Z1201,Z1201⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7649 u28 28),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3439⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5155 u78 78) u96 96) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1356 u94 94),(R Z6819 u28 28),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u113 Z2509 113),Z3710⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4153 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z930,(R Z5641 u126 126),Z930,Z930⟩,⟨(R u23 Z1583 23),(R Z7146 u104 104),(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨Z218,(R Z4761 u78 78),Z218,Z218⟩,⟨(R Z1091 u87 87),(R Z6146 u104 104),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1924 109),(R Z7479 u118 118),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z377 u16 16),(R Z5061 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u56 Z1221 56),Z6622,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u43 Z2216 43),Z7680,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3505⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z5241,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1395,(R Z6846 u28 28),Z1395,Z1395⟩,(R u49 Z2528 49),Z3773⟩⟩,⟨⟨⟨Z88,(R Z4216 u96 96),Z88,Z88⟩,⟨(R Z988 u87 87),(R (R Z5715 u96 96) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1742,(R Z7196 u104 104),Z1742,Z1742⟩,Z2893⟩,⟨⟨Z267,(R Z4857 u126 126),Z267,Z267⟩,⟨Z1114,Z6226,Z1114,Z1114⟩,⟨Z1968,(R Z7528 u28 28),Z1968,Z1968⟩,Z3321⟩,⟨⟨(R u65 Z434 65),(R Z5090 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1287,(R Z6721 u28 28),Z1287,Z1287⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7757 u28 28) u104 104),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3601⟩,⟨⟨(R u45 Z634 45),(R Z5290 u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1466,Z6896,Z1466,Z1466⟩,(R u113 Z2602 113),Z3847⟩⟩,⟨⟨⟨Z156,(R Z4516 u96 96),Z156,Z156⟩,⟨Z1018,Z5790,Z1018,Z1018⟩,⟨Z1784,(R Z7287 u118 118),Z1784,Z1784⟩,Z2963⟩,⟨⟨(R Z297 u78 78),(R Z4910 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1155 23),(R Z6410 u28 28),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2038,(R Z7606 u104 104),Z2038,Z2038⟩,Z3378⟩,⟨⟨Z484,(R Z5127 u78 78),Z484,Z484⟩,⟨(R u30 Z1324 30),Z6788,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u109 Z2326 109),(R Z7834 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3641⟩,⟨⟨(R u80 Z751 80),Z5383,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R Z1517 u94 94),Z6974,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u60 Z2648 60),(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4138 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z904,(R Z5596 u126 126),Z904,Z904⟩,⟨(R u30 Z1539 30),(R Z7078 u118 118),(R u30 Z1539 30),(R u30 Z1539 30)⟩,(R u56 Z2745 56)⟩,⟨⟨Z189,(R Z4741 u96 96),Z189,Z189⟩,⟨Z1039,(R Z6086 u118 118),Z1039,Z1039⟩,⟨Z1867,Z7442,Z1867,Z1867⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨Z353,(R Z5012 u96 96),Z353,Z353⟩,⟨(R u23 Z1206 23),Z6514,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2175,Z7665,Z2175,Z2175⟩,Z3458⟩,⟨⟨(R u107 Z547 107),(R Z5165 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1383 u28 28),(R Z6825 u118 118),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u113 Z2513 113),Z3718⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4157 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z934,(R Z5664 u96 96),Z934,Z934⟩,⟨Z1610,(R (R Z7159 u104 104) u118 118),Z1610,Z1610⟩,(R u56 Z2846 56)⟩,⟨⟨(R u65 Z227 65),(R Z4782 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u30 Z1097 30),Z6174,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R u109 Z1936 109),(R Z7484 u118 118),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u30 Z3178 30)⟩,⟨⟨(R u80 Z381 80),(R Z5065 u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),(R Z6654 u104 104),(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨(R u43 Z2224 43),(R Z7695 u28 28),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3521⟩,⟨⟨(R u80 Z596 80),Z5252,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1409,(R Z6865 u118 118),Z1409,Z1409⟩,(R u49 Z2532 49),Z3813⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4274 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z993,(R Z5741 u126 126),Z993,Z993⟩,⟨Z1768,(R Z7228 u28 28),Z1768,Z1768⟩,(R u113 Z2924 113)⟩,⟨⟨Z272,(R Z4862 u96 96),Z272,Z272⟩,⟨Z1127,(R Z6310 u28 28),Z1127,Z1127⟩,⟨(R (R Z1991 u104 104) u110 110),(R (R Z7553 u104 104) u118 118),(R (R Z1991 u104 104) u110 110),(R (R Z1991 u104 104) u110 110)⟩,Z3325⟩,⟨⟨(R u65 Z449 65),(R Z5094 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1296,Z6728,Z1296,Z1296⟩,⟨(R u45 Z2301 45),(R Z7803 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3613⟩,⟨⟨(R u109 Z663 109),(R Z5317 u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u30 Z1471 30),Z6933,(R u30 Z1471 30),(R u30 Z1471 30)⟩,(R u113 Z2612 113),Z3859⟩⟩,⟨⟨⟨Z161,(R Z4556 u96 96),Z161,Z161⟩,⟨Z1022,Z5978,Z1022,Z1022⟩,⟨(R u107 Z1819 107),Z7406,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u23 Z303 23),(R Z4914 u78 78),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R u23 Z1159 23),Z6430,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R (R Z2046 u104 104) u111 111),(R Z7621 u104 104),(R (R Z2046 u104 104) u111 111),(R (R Z2046 u104 104) u111 111)⟩,Z3394⟩,⟨⟨Z499,(R Z5132 u78 78),Z499,Z499⟩,⟨Z1335,Z6794,Z1335,Z1335⟩,⟨(R u45 Z2335 45),(R Z7840 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3658⟩,⟨⟨(R u80 Z758 80),(R Z5433 u96 96),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u30 Z1522 30),Z6987,(R u30 Z1522 30),(R u30 Z1522 30)⟩,(R (R Z2676 u120 120) u124 124),(R Z4012 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4084 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u112 (R u80 Z821 80) 112),(R Z5462 u126 126),(R u112 (R u80 Z821 80) 112),(R u112 (R u80 Z821 80) 112)⟩,⟨(R u30 Z1528 30),Z7011,(R u30 Z1528 30),(R u30 Z1528 30)⟩,Z2681⟩,⟨⟨Z176,(R Z4562 u96 96),Z176,Z176⟩,⟨Z1028,(R Z6006 u104 104),Z1028,Z1028⟩,⟨Z1849,(R Z7419 u118 118),Z1849,Z1849⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R u23 Z320 23),(R Z4942 u96 96),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1164 23),(R Z6454 u28 28),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2056,(R Z7633 u28 28),Z2056,Z2056⟩,Z3417⟩,⟨⟨(R Z507 u78 78),(R Z5141 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1343,Z6803,Z1343,Z1343⟩,(R u45 (R u43 Z2393 43) 45),Z3680⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4146 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z920,(R Z5608 u96 96),Z920,Z920⟩,⟨Z1572,(R Z7103 u118 118),Z1572,Z1572⟩,Z2759⟩,⟨⟨(R u1 Z195 1),(R Z4753 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1058 23),Z6114,(R u23 Z1058 23),(R u23 Z1058 23)⟩,⟨(R Z1887 u108 108),(R Z7451 u28 28),(R Z1887 u108 108),(R Z1887 u108 108)⟩,(R u45 Z3111 45)⟩,⟨⟨Z360,Z5023,Z360,Z360⟩,⟨(R u56 (R u23 Z1211 23) 56),(R (R Z6545 u28 28) u104 104),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨(R (R Z2202 u108 108) u110 110),Z7671,(R (R Z2202 u108 108) u110 110),(R (R Z2202 u108 108) u110 110)⟩,Z3467⟩,⟨⟨(R u107 Z557 107),(R Z5198 u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1388,(R Z6835 u118 118),Z1388,Z1388⟩,(R u113 Z2518 113),Z3737⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4166 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z970,(R Z5685 u126 126),Z970,Z970⟩,⟨(R u30 Z1627 30),Z7165,(R u30 Z1627 30),(R u30 Z1627 30)⟩,(R u56 Z2856 56)⟩,⟨⟨(R u65 Z239 65),(R Z4803 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1105,(R Z6194 u28 28),Z1105,Z1105⟩,⟨Z1959,Z7509,Z1959,Z1959⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R u80 Z390 80),(R Z5075 u78 78),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1276,(R Z6674 u118 118),Z1276,Z1276⟩,⟨(R u107 Z2238 107),(R (R Z7744 u28 28) u118 118),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3557⟩,⟨⟨(R u80 Z608 80),(R Z5268 u96 96),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1442,(R Z6872 u104 104),Z1442,Z1442⟩,(R u113 Z2557 113),Z3827⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4440,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1002,(R Z5761 u96 96),Z1002,Z1002⟩,⟨Z1774,Z7246,Z1774,Z1774⟩,Z2946⟩,⟨⟨Z285,Z4876,Z285,Z285⟩,⟨(R (R Z1146 u94 94) u118 118),(R Z6362 u28 28),(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨Z2017,(R Z7561 u118 118),Z2017,Z2017⟩,Z3352⟩,⟨⟨Z471,(R Z5116 u78 78),Z471,Z471⟩,⟨Z1305,Z6745,Z1305,Z1305⟩,⟨(R u45 Z2310 45),(R (R Z7819 u104 104) u118 118),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3618⟩,⟨⟨(R Z693 u16 16),(R Z5363 u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1507,Z6954,Z1507,Z1507⟩,Z2626,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4126 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5467 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u30 Z1532 30),(R (R Z7023 u104 104) u118 118),(R u30 Z1532 30),(R u30 Z1532 30)⟩,(R u113 Z2719 113)⟩,⟨⟨Z181,(R Z4567 u96 96),Z181,Z181⟩,⟨Z1032,Z6042,Z1032,Z1032⟩,⟨Z1858,Z7429,Z1858,Z1858⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨Z344,(R Z4964 u126 126),Z344,Z344⟩,⟨(R u23 Z1168 23),Z6474,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u56 Z2068 56),(R (R Z7646 u28 28) u104 104),(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3434⟩,⟨⟨(R Z511 u78 78),(R (R Z5149 u78 78) u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1353,(R Z6814 u118 118),Z1353,Z1353⟩,(R u113 Z2506 113),Z3686⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4150 u78 78) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z924,(R (R Z5615 u96 96) u126 126),Z924,Z924⟩,⟨(R u23 Z1577 23),(R (R Z7131 u28 28) u104 104),(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u56 (R u23 Z2797 23) 56)⟩,⟨⟨(R u1 Z206 1),(R (R Z4758 u78 78) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1078,Z6138,Z1078,Z1078⟩,⟨(R u45 Z1892 45),(R Z7474 u104 104),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨Z369,(R Z5057 u78 78),Z369,Z369⟩,⟨Z1218,(R Z6562 u28 28),Z1218,Z1218⟩,⟨(R u43 Z2212 43),(R Z7676 u104 104),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3495⟩,⟨⟨(R Z587 u16 16),(R Z5212 u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1392,(R Z6843 u28 28),Z1392,Z1392⟩,(R u49 Z2525 49),Z3765⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4183 u78 78) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z984 u87 87),(R Z5709 u96 96),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7190,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨Z261,(R Z4839 u96 96),Z261,Z261⟩,⟨Z1111,Z6214,Z1111,Z1111⟩,⟨Z1965,(R (R Z7525 u28 28) u104 104),Z1965,Z1965⟩,Z3317⟩,⟨⟨(R Z402 u104 104),(R Z5080 u78 78),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1283,(R Z6695 u118 118),Z1283,Z1283⟩,⟨(R u43 Z2244 43),(R (R Z7754 u28 28) u104 104),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3572⟩,⟨⟨(R u45 Z628 45),(R (R Z5275 u96 96) u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z6878 u118 118),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,(R u49 Z2579 49),Z3831⟩⟩,⟨⟨⟨Z139,(R Z4513 u96 96),Z139,Z139⟩,⟨(R Z1015 u28 28),(R (R Z5772 u96 96) u126 126),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1780,(R Z7278 u104 104),Z1780,Z1780⟩,(R u60 Z2958 60)⟩,⟨⟨(R Z294 u78 78),(R Z4906 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1152 23),Z6394,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2022,(R Z7574 u118 118),Z2022,Z2022⟩,Z3372⟩,⟨⟨Z478,(R Z5120 u78 78),Z478,Z478⟩,⟨(R u30 Z1313 30),Z6781,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u109 Z2323 109),(R Z7827 u118 118),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3635⟩,⟨⟨(R Z748 u16 16),(R Z5375 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1514 u94 94),(R Z6965 u104 104),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u60 (R u56 Z2645 56) 60),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4131 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5497 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u30 Z1536 30),Z7029,(R u30 Z1536 30),(R u30 Z1536 30)⟩,(R Z2731 u118 118)⟩,⟨⟨Z186,(R Z4668 u126 126),Z186,Z186⟩,⟨Z1036,(R Z6062 u28 28),Z1036,Z1036⟩,⟨Z1862,(R Z7434 u28 28),Z1862,Z1862⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R Z350 u87 87),(R Z5000 u126 126),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1203 23),(R Z6494 u28 28),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7650 u28 28),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3451⟩,⟨⟨(R u43 Z531 43),(R Z5158 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1358 u94 94),Z6822,(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u113 Z2510 113),Z3712⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4154 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z931,(R Z5653 u96 96),Z931,Z931⟩,⟨Z1584,Z7150,Z1584,Z1584⟩,(R u56 Z2841 56)⟩,⟨⟨(R u65 Z221 65),(R Z4762 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1093,Z6150,Z1093,Z1093⟩,⟨(R u109 Z1925 109),Z7480,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u30 Z3165 30)⟩,⟨⟨(R Z378 u16 16),(R Z5062 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1239,(R Z6630 u104 104),Z1239,Z1239⟩,⟨(R u43 Z2217 43),(R Z7682 u118 118),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3512⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5245 u126 126),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1397,(R Z6857 u104 104),Z1397,Z1397⟩,(R u49 Z2529 49),Z3774⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4230,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z989,(R Z5723 u126 126),Z989,Z989⟩,⟨Z1754,Z7197,Z1754,Z1754⟩,(R u49 Z2902 49)⟩,⟨⟨Z268,(R Z4859 u96 96),Z268,Z268⟩,⟨(R u30 Z1115 30),Z6294,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1969,(R Z7540 u104 104),Z1969,Z1969⟩,Z3322⟩,⟨⟨(R u65 Z437 65),(R Z5091 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1290,(R Z6725 u104 104),Z1290,Z1290⟩,⟨(R u43 Z2251 43),(R (R Z7759 u28 28) u118 118),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3602⟩,⟨⟨(R u109 Z657 109),Z5292,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 Z1467 30),(R Z6897 u118 118),(R u30 Z1467 30),(R u30 Z1467 30)⟩,(R u113 Z2603 113),Z3848⟩⟩,⟨⟨⟨Z158,(R Z4546 u126 126),Z158,Z158⟩,⟨Z1019,(R Z5826 u126 126),Z1019,Z1019⟩,⟨(R u43 Z1789 43),(R Z7288 u118 118),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2971⟩,⟨⟨(R Z298 u78 78),(R (R Z4911 u78 78) u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1156 23),Z6418,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2041,(R Z7618 u104 104),Z2041,Z2041⟩,Z3380⟩,⟨⟨Z488,(R (R Z5128 u78 78) u96 96),Z488,Z488⟩,⟨(R u30 Z1325 30),(R Z6789 u118 118),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u109 Z2327 109),(R Z7835 u104 104),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3653⟩,⟨⟨(R u80 Z752 80),Z5384,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1518,(R Z6976 u104 104),Z1518,Z1518⟩,Z2664,(R Z3979 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4139 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z905,(R Z5598 u96 96),Z905,Z905⟩,⟨(R u30 Z1540 30),(R Z7085 u28 28),(R u30 Z1540 30),(R u30 Z1540 30)⟩,(R u56 Z2748 56)⟩,⟨⟨Z190,Z4745,Z190,Z190⟩,⟨Z1040,Z6090,Z1040,Z1040⟩,⟨Z1873,(R (R Z7447 u28 28) u104 104),Z1873,Z1873⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨Z354,(R Z5013 u96 96),Z354,Z354⟩,⟨(R u23 Z1207 23),(R Z6518 u118 118),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2176,(R Z7667 u104 104),Z2176,Z2176⟩,Z3460⟩,⟨⟨(R u107 Z548 107),(R Z5166 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1384 u28 28),Z6826,(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u113 Z2514 113),Z3719⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4158 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,(R Z5665 u96 96),Z936,Z936⟩,⟨(R u127 Z1611 127),(R Z7160 u104 104),(R u127 Z1611 127),(R u127 Z1611 127)⟩,(R u56 Z2847 56)⟩,⟨⟨(R u65 Z231 65),(R Z4789 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1098,Z6178,Z1098,Z1098⟩,⟨Z1939,(R Z7502 u28 28),Z1939,Z1939⟩,(R Z3179 u64 64)⟩,⟨⟨Z382,(R Z5066 u78 78),Z382,Z382⟩,⟨(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R Z6657 u104 104) u118 118),(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120)⟩,⟨(R u43 Z2225 43),(R Z7718 u104 104),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3522⟩,⟨⟨(R u80 Z597 80),(R Z5256 u126 126),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1410,Z6867,Z1410,Z1410⟩,(R u113 Z2550 113),Z3816⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4330 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z995,(R Z5753 u96 96),Z995,Z995⟩,⟨Z1769,(R Z7232 u104 104),Z1769,Z1769⟩,(R u113 Z2928 113)⟩,⟨⟨Z273,(R (R Z4866 u96 96) u126 126),Z273,Z273⟩,⟨Z1133,(R Z6326 u104 104),Z1133,Z1133⟩,⟨(R (R (R Z1993 u104 104) u110 110) u118 118),(R Z7555 u104 104),(R (R (R Z1993 u104 104) u110 110) u118 118),(R (R (R Z1993 u104 104) u110 110) u118 118)⟩,Z3326⟩,⟨⟨Z455,(R Z5095 u78 78),Z455,Z455⟩,⟨Z1299,Z6736,Z1299,Z1299⟩,⟨(R u45 Z2306 45),(R (R Z7804 u104 104) u118 118),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3614⟩,⟨⟨(R u109 Z664 109),(R Z5325 u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u30 Z1473 30),Z6934,(R u30 Z1473 30),(R u30 Z1473 30)⟩,(R u113 Z2613 113),Z3860⟩⟩,⟨⟨⟨Z164,(R Z4557 u96 96),Z164,Z164⟩,⟨Z1024,(R Z5989 u28 28),Z1024,Z1024⟩,⟨(R u107 Z1827 107),(R Z7407 u118 118),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u23 Z308 23),(R Z4915 u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1160 23),(R Z6434 u118 118),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R (R Z2047 u104 104) u111 111),(R Z7623 u118 118),(R (R Z2047 u104 104) u111 111),(R (R Z2047 u104 104) u111 111)⟩,Z3395⟩,⟨⟨Z500,(R (R Z5136 u78 78) u126 126),Z500,Z500⟩,⟨Z1336,(R Z6796 u28 28),Z1336,Z1336⟩,⟨(R u45 Z2336 45),(R Z7843 u118 118),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3671⟩,⟨⟨Z764,(R Z5441 u126 126),Z764,Z764⟩,⟨(R u30 Z1523 30),(R Z6993 u28 28),(R u30 Z1523 30),(R u30 Z1523 30)⟩,(R Z2677 u120 120),(R Z4044 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28407 ok28407)
