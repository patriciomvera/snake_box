import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s18417 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 837753102030815256) (lf 90117) (lf 90117)) (node (lf 57727112241189) (lf 116556689277012) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535523156041) (lf 7674674287159932289060) (lf 44535523156041) (lf 44535523156041)) (lf 3359007)) (node (node (lf 900803497552822404) (lf 86869741076510) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 92487031319406406334308386) (lf 1004396186532397094) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 8120901705) (lf 3178861)) (node (node (lf 88520417976457) (lf 810742498980167724) (lf 88520417976457) (lf 88520417976457)) (node (lf 11511025036863824265240) (lf 7674593206973476683784) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1876069) (lf 12080144436)) (node (node (lf 7969822186296669536392) (lf 1032288) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8412670172895966150788) (lf 9002803819577788989454) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9224480056519836713138) (lf 102264245534736))) (node (node (node (lf 1597587) (lf 918821190502776862) (lf 1597587) (lf 1597587)) (node (lf 57728185999369) (lf 936823495659749384) (lf 57728185999369) (lf 57728185999369)) (node (lf 14027399313) (lf 828755797172748330) (lf 14027399313) (lf 14027399313)) (lf 3178801)) (node (node (lf 1155085) (lf 1032232) (lf 1155085) (lf 1155085)) (node (lf 7852171315) (lf 1004400585250062384) (lf 7852171315) (lf 7852171315)) (lf 2056415) (lf 3408249)) (node (node (lf 1677893651) (lf 94566322274348) (lf 1677893651) (lf 1677893651)) (node (lf 1126004372998078634) (lf 828737105475076104) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 15369543845) (lf 1597564)) (node (node (lf 1302559) (lf 900818889976905780) (lf 1302559) (lf 1302559)) (node (lf 99135164195684672269221896) (lf 792723705108496420) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 2023543) (lf 79173293899792))) (node (node (node (lf 11074117765) (lf 116558836432926) (lf 11074117765) (lf 11074117765)) (node (lf 7315234859) (lf 1004396184921784334) (lf 7315234859) (lf 7315234859)) (lf 8117540287063797563540) (lf 3277119)) (node (node (lf 1171471) (lf 102263037575208) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 1044957721847988286) (lf 134702322458773) (lf 134702322458773)) (lf 1024093) (lf 107212047712272)) (node (node (lf 810731505810817156) (lf 109963377180726) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 69823216672799) (lf 828750301762093068) (lf 69823216672799) (lf 69823216672799)) (lf 13282196222757368004648) (lf 954875284275494988)) (node (node (lf 303139) (lf 900819989488533558) (lf 303139) (lf 303139)) (node (lf 13758980235) (lf 828755800662409258) (lf 13758980235) (lf 13758980235)) (lf 16846315707) (lf 94568200896536))) (node (node (node (lf 1122313) (lf 7379535385880762466334) (lf 1122313) (lf 1122313)) (node (lf 96768634470564) (lf 122607895838776) (lf 96768634470564) (lf 96768634470564)) (lf 2023635) (lf 3424599)) (node (node (lf 927828394321764490) (lf 116556688949288) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7010591510958326464662) (lf 630578721870413832) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 942187) (lf 107212585271320)) (node (node (lf 10671546503) (lf 13422755912) (lf 10671546503) (lf 10671546503)) (node (lf 565315) (lf 792710507479302156) (lf 565315) (lf 565315)) (lf 13429788191944442740780) (lf 6862900443329807499280)) (node (node (lf 1026919682631049378) (lf 102262903865402) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 121510062301325) (lf 104464342941758) (lf 121510062301325) (lf 121510062301325)) (lf 3416479) (lf 10201333784)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918817895323631640) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 8456732792) (lf 31338833174537) (lf 31338833174537)) (node (lf 53331750412305) (lf 936838889694953508) (lf 53331750412305) (lf 53331750412305)) (lf 3522847)) (node (node (lf 2885787659) (lf 918828887084204072) (lf 2885787659) (lf 2885787659)) (node (lf 133602945179827) (lf 1044957720237375526) (lf 133602945179827) (lf 133602945179827)) (lf 14564270233) (lf 3285391)) (node (node (lf 114909770817677) (lf 819749698503360556) (lf 114909770817677) (lf 114909770817677)) (node (lf 12416622745) (lf 7231889363602151653384) (lf 12416622745) (lf 12416622745)) (lf 7047258149) (lf 13087719478)) (node (node (lf 221203) (lf 6863008549512073887796) (lf 221203) (lf 221203)) (node (lf 15503794375) (lf 792721505279934484) (lf 15503794375) (lf 15503794375)) (lf 68727597867093) (lf 9664462864))) (node (node (node (lf 2483101701) (lf 86869471985694) (lf 2483101701) (lf 2483101701)) (node (lf 102815948431499) (lf 1004392886252634124) (lf 102815948431499) (lf 102815948431499)) (node (lf 1745107) (lf 8560118009296671146032) (lf 1745107) (lf 1745107)) (lf 3162419)) (node (node (lf 42334217707533) (lf 98964502642728) (lf 42334217707533) (lf 42334217707533)) (node (lf 3557072917) (lf 1044957720908464176) (lf 3557072917) (lf 3557072917)) (lf 2056347) (lf 3187075)) (node (node (lf 5704458261) (lf 94566456721452) (lf 5704458261) (lf 5704458261)) (node (lf 483381) (lf 8560226073697495678984) (lf 483381) (lf 483381)) (lf 7449927719) (lf 837768490630152227)) (node (node (lf 10551960982613777367054) (lf 954862085371232308) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128107132035209) (lf 936838893184614436) (lf 128107132035209) (lf 128107132035209)) (lf 16577880247) (lf 6862900447727854010392))) (node (node (node (lf 7231862348606289805445) (lf 10604232734) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926672416805) (lf 1004417075643023374) (lf 59926672416805) (lf 59926672416805)) (lf 729159) (lf 3227973)) (node (node (lf 43431850270727) (lf 109959484866600) (lf 43431850270727) (lf 43431850270727)) (node (lf 1098979476296204436) (lf 122608700719172) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 778319) (lf 918841536031588368)) (node (node (lf 954862087250813060) (lf 12214796342) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12819325087) (lf 87970326347788) (lf 12819325087) (lf 12819325087)) (lf 7449976939) (lf 116556554731587)) (node (node (lf 1351843) (lf 100063611977782) (lf 1351843) (lf 1351843)) (node (lf 59928820162635) (lf 93469226663978) (lf 59928820162635) (lf 59928820162635)) (lf 14020088513050675347548) (lf 7527046284777389129752))) (node (node (node (lf 40133852274697) (lf 837756400565698590) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055115281) (lf 130856850292846) (lf 26941055115281) (lf 26941055115281)) (lf 1826967) (lf 3375457)) (node (node (lf 9346855575561) (lf 8322482216) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651826838) (lf 765699906710355976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1990885) (lf 10603749406)) (node (node (lf 31337759285257) (lf 116561923440716) (lf 31337759285257) (lf 31337759285257)) (node (lf 1663171) (lf 828739304498331660) (lf 1663171) (lf 1663171)) (lf 16040911055) (lf 9664004112)) (node (node (lf 10847144904496058220550) (lf 109959485259848) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 990906280989769868) (lf 6789149506826970382372) (lf 990906280989769868) (lf 990906280989769868)) (lf 3227913) (lf 6715425574329711493144)))) (node (node (node (node (lf 1335429) (lf 83571205996568) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 122606285029384) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750363153) (lf 8560081975002093977638) (lf 53331750363153) (lf 53331750363153)) (lf 3309861)) (node (node (lf 9597722763) (lf 12482723880) (lf 9597722763) (lf 9597722763)) (node (lf 6863008549520194945170) (lf 1004400584847409194) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1007691) (lf 3424627)) (node (node (lf 7674638256168252850316) (lf 7600959372857044434988) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228341803) (lf 9002776794681489833992) (lf 4228341803) (lf 4228341803)) (lf 7852564549) (lf 13423370312)) (node (node (lf 10671579283) (lf 819754096549871668) (lf 10671579283) (lf 10671579283)) (node (lf 1646665) (lf 6567779561946705330196) (lf 1646665) (lf 1646665)) (lf 112434676557187077582389300) (lf 819734303461523472))) (node (node (node (lf 2483200005) (lf 6862963501421172195358) (lf 2483200005) (lf 2483200005)) (node (lf 1053936882281627786) (lf 950363984375562252) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1744981) (lf 936845486764720176) (lf 1744981) (lf 1744981)) (lf 3506487)) (node (node (lf 112711552835723) (lf 100062001020968) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973740181) (lf 1099000916437008432) (lf 101716973740181) (lf 101716973740181)) (lf 6510321741) (lf 3359103)) (node (node (lf 83418980840614172431630340) (lf 112162266251316) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8389042221) (lf 1044909887589253128) (lf 8389042221) (lf 8389042221)) (lf 15638257831) (lf 954870335600754742)) (node (node (lf 8191210140627843104918) (lf 98964368982068) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8560262138234951729288) (lf 765703206855852070) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 13872496543863466164312) (lf 711652312329994264))) (node (node (node (lf 2617368583) (lf 810734800788160542) (lf 2617368583) (lf 2617368583)) (node (lf 3020201997) (lf 1004399483859370004) (lf 3020201997) (lf 3020201997)) (lf 974919) (lf 3293511)) (node (node (lf 87420906365067) (lf 112158508154920) (lf 87420906365067) (lf 87420906365067)) (node (lf 34638441930791) (lf 134155384815724) (lf 34638441930791) (lf 34638441930791)) (lf 1826975) (lf 774702703288090648)) (node (node (lf 3691192343) (lf 112162668904506) (lf 3691192343) (lf 3691192343)) (node (lf 1564857) (lf 6494001588452941152268) (lf 1564857) (lf 1564857)) (lf 16040943787) (lf 13087260796)) (node (node (lf 1351717) (lf 100064014827574) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 1044931881311469616) (lf 44535388872717) (lf 44535388872717)) (lf 3219847) (lf 774702707113295896))) (node (node (node (lf 79791760605864921497911300) (lf 918821193455861790) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 167129056116752) (lf 1004399484933111844) (lf 167129056116752) (lf 167129056116752)) (lf 9076798002143725928598) (lf 3514795)) (node (node (lf 10035389073414974177288) (lf 100067101294636) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 66524279136309) (lf 87970057912328) (lf 66524279136309) (lf 66524279136309)) (lf 1990887) (lf 1597480)) (node (node (lf 10330573028832560988168) (lf 13825409102) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 97926681115943859833552900) (lf 1098955282677858316) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1958065) (lf 927820693310341136)) (node (node (lf 100066766635142) (lf 112158508318796) (lf 100066766635142) (lf 100066766635142)) (node (lf 61028197556239) (lf 765702103854563364) (lf 61028197556239) (lf 61028197556239)) (lf 3227925) (lf 7527091320773662916632)))) (node (node (node (node (lf 1597575) (lf 10603528222) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 1004399483054063624) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448465) (lf 6789194546121779052586) (lf 14027448465) (lf 14027448465)) (lf 3195179)) (node (node (lf 10403045515) (lf 14227767336) (lf 10403045515) (lf 10403045515)) (node (lf 1482805) (lf 1004417077522071594) (lf 1482805) (lf 1482805)) (lf 1827037) (lf 3277173)) (node (node (lf 10403094675) (lf 918828890037256236) (lf 10403094675) (lf 10403094675)) (node (lf 105015911276715) (lf 792708308456046600) (lf 105015911276715) (lf 105015911276715)) (lf 15638241477) (lf 1597536)) (node (node (lf 12550627467) (lf 837768495059386420) (lf 12550627467) (lf 12550627467)) (node (lf 44535120437257) (lf 6789203541226405904404) (lf 44535120437257) (lf 44535120437257)) (lf 134705544077493) (lf 900799098633388048))) (node (node (node (lf 10000343173) (lf 102265185058846) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 1099000914021089292) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762089264516544363790356) (lf 882806689282687032) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3277117)) (node (node (lf 918813498284261508) (lf 927843783054671912) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702322573461) (lf 1044957721445335096) (lf 134702322573461) (lf 134702322573461)) (lf 8389369941) (lf 3539327)) (node (node (lf 99516071190661) (lf 12080578612) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564735) (lf 738678309214519308) (lf 1564735) (lf 1564735)) (lf 15503777959) (lf 918844288233209928)) (node (node (lf 10805829785) (lf 837769594302578742) (lf 10805829785) (lf 10805829785)) (node (lf 5302231115) (lf 1044926383753330726) (lf 5302231115) (lf 5302231115)) (lf 13872496542763149099064) (lf 83569326489624))) (node (node (node (lf 11208351879) (lf 819742000042917918) (lf 11208351879) (lf 11208351879)) (node (lf 97318390292645) (lf 122606553661476) (lf 97318390292645) (lf 97318390292645)) (lf 1827033) (lf 3457359)) (node (node (lf 113810124972175) (lf 113257751363624) (lf 113810124972175) (lf 113810124972175)) (node (lf 93696104703966975552176150) (lf 6493884492663606050824) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1585320401457348688) (lf 878301993096364056)) (node (node (lf 10268893319) (lf 12483231802) (lf 10268893319) (lf 10268893319)) (node (lf 1515697) (lf 6789194529629104635916) (lf 1515697) (lf 1515697)) (lf 13429788191944845590604) (lf 684626316653428752)) (node (node (lf 88255274414891845003001860) (lf 918836586618650682) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100344827885064449117683724) (lf 936849888300892216) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 3285391) (lf 102264782405656))) (node (node (node (lf 110511187435657) (lf 927828393113272350) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686289) (lf 1044957720103157796) (lf 11879686289) (lf 11879686289)) (lf 5973385241) (lf 3342691)) (node (node (lf 88520417992845) (lf 11543511084) (lf 88520417992845) (lf 88520417992845)) (node (lf 31339638497305) (lf 8560027915313891016712) (lf 31339638497305) (lf 31339638497305)) (lf 1925315) (lf 10939760680)) (node (node (lf 101715631349897) (lf 14228095060) (lf 101715631349897) (lf 101715631349897)) (node (lf 125908377247941) (lf 7231889366900686536718) (lf 125908377247941) (lf 125908377247941)) (lf 130857454665904) (lf 79173159026704)) (node (node (lf 1035927981061849222) (lf 112158642765900) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092566125297806) (lf 8560081973902582349860) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3490073) (lf 819738703521300504))))) (node (node (node (node (node (lf 155653) (lf 918817893310365720) (lf 155653) (lf 155653)) (node (lf 31339370061863) (lf 8322482272) (lf 31339370061863) (lf 31339370061863)) (node (lf 53331750412365) (lf 8560118002699601379364) (lf 53331750412365) (lf 53331750412365)) (lf 3408159)) (node (node (lf 900803498022609030) (lf 86869875294238) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 92487031301390908245950482) (lf 1004399485067329574) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 8120901657) (lf 3195245)) (node (node (lf 97316510998665) (lf 810742499248603180) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416639157) (lf 8560036922513145774088) (lf 12416639157) (lf 12416639157)) (lf 7315726437) (lf 13087703092)) (node (node (lf 7969822190145161576584) (lf 1015928) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 5302198343) (lf 738678309751390228) (lf 5302198343) (lf 5302198343)) (lf 2007157) (lf 109960827043856))) (node (node (node (lf 7158066364012550996100) (lf 927828389891735582) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736881380184383522) (lf 1044957718224109576) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 941365585509941392) (lf 1044928579286925354) (lf 941365585509941392) (lf 941365585509941392)) (lf 3211569)) (node (node (lf 42332338626571) (lf 98962489376808) (lf 42332338626571) (lf 42332338626571)) (node (lf 3825639461) (lf 1004403883784994864) (lf 3825639461) (lf 3825639461)) (lf 1826971) (lf 3424633)) (node (node (lf 5704425491) (lf 94566456492076) (lf 5704425491) (lf 5704425491)) (node (lf 1126004372998078618) (lf 7674701293364533772296) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 7449944167) (lf 1597566)) (node (node (lf 10551960965571011592206) (lf 918833288083767348) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 99135754527527676485877768) (lf 801730904363253796) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 8523817079) (lf 711652306692849688))) (node (node (node (lf 13221601413) (lf 10603986974) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964941) (lf 1004399483456716814) (lf 59926403964941) (lf 59926403964941)) (lf 9003002018649834406036) (lf 3326271)) (node (node (lf 17043571204107) (lf 918844280247222312) (lf 17043571204107) (lf 17043571204107)) (node (lf 828761849185206420) (lf 122608298065982) (lf 828761849185206420) (lf 828761849185206420)) (lf 14832804045) (lf 13087408144)) (node (node (lf 954846693886673028) (lf 112162400469046) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1432179320012849182) (lf 855771899526365196) (lf 1432179320012849182) (lf 1432179320012849182)) (lf 13282128667113555558440) (lf 112163273277516)) (node (node (lf 319523) (lf 918834387863830582) (lf 319523) (lf 319523)) (node (lf 15772278987) (lf 882798996190953514) (lf 15772278987) (lf 15772278987)) (lf 16846250171) (lf 6641602569237720039448))) (node (node (node (lf 13745036271623) (lf 837756398552432670) (lf 13745036271623) (lf 13745036271623)) (node (lf 96768634470540) (lf 122608298491966) (lf 96768634470540) (lf 96768634470540)) (lf 1728663) (lf 3359067)) (node (node (lf 927828394321764486) (lf 8053850152) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 9076653869361651925158) (lf 7674485120582419595272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 106994141370981130044981282) (lf 107212585287704)) (node (node (lf 12282224791) (lf 13422788680) (lf 12282224791) (lf 12282224791)) (node (lf 581699) (lf 9002803818478277361676) (lf 581699) (lf 581699)) (lf 1957999) (lf 711647912404434960)) (node (node (lf 1026915284114751620) (lf 102263038083130) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 990906280989769924) (lf 127554087125096) (lf 990906280989769924) (lf 990906280989769924)) (lf 3547567) (lf 10201530392)))) (node (node (node (node (lf 1106053) (lf 954846690329395224) (lf 1106053) (lf 1106053)) (node (lf 57728185999399) (lf 122605076635662) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750395977) (lf 1044925280752042020) (lf 53331750395977) (lf 53331750395977)) (lf 3178789)) (node (node (lf 2885804043) (lf 94566321848360) (lf 2885804043) (lf 2885804043)) (node (lf 102816485367955) (lf 122606687453222) (lf 102816485367955) (lf 102816485367955)) (lf 761931) (lf 3482023)) (node (node (lf 114910844559501) (lf 819749698637578284) (lf 114910844559501) (lf 114910844559501)) (node (lf 101717040857240) (lf 7674611221371986198536) (lf 101717040857240) (lf 101717040857240)) (lf 7852630117) (lf 12482723875)) (node (node (lf 221195) (lf 7527091336166825705524) (lf 221195) (lf 221195)) (node (lf 13490512007) (lf 801728704534691860) (lf 13490512007) (lf 13490512007)) (lf 68727597867061) (lf 9664659472))) (node (node (node (lf 4630585349) (lf 86869740421150) (lf 4630585349) (lf 4630585349)) (node (lf 129205167038635) (lf 1004396184787566604) (lf 129205167038635) (lf 129205167038635)) (node (lf 1728707) (lf 828759095707631664) (lf 1728707) (lf 1728707)) (lf 3227955)) (node (node (lf 5167751181) (lf 918834384642424872) (lf 5167751181) (lf 5167751181)) (node (lf 7852171301) (lf 116010288775216) (lf 7852171301) (lf 7852171301)) (lf 9224371956932425629850) (lf 3219847)) (node (node (lf 46732801155093) (lf 100067638165556) (lf 46732801155093) (lf 46732801155093)) (node (lf 483373) (lf 936823496532164616) (lf 483373) (lf 483373)) (lf 16040927463) (lf 837768491234181172)) (node (node (lf 105014166282383) (lf 98964100350004) (lf 105014166282383) (lf 105014166282383)) (node (lf 8560262142083443769540) (lf 1044925284241702948) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16577781943) (lf 7526983234382605828120))) (node (node (node (lf 1105927) (lf 6715425577628246376478) (lf 1105927) (lf 1105927)) (node (lf 3288702989) (lf 1044957718626762766) (lf 3288702989) (lf 3288702989)) (lf 974937) (lf 3260741)) (node (node (lf 43432789811215) (lf 109959619084328) (lf 43432789811215) (lf 43432789811215)) (node (lf 1499191) (lf 127558314983528) (lf 1499191) (lf 1499191)) (lf 1040479) (lf 107212048400400)) (node (node (lf 1237015) (lf 12214829110) (lf 1237015) (lf 1237015)) (node (lf 12819292319) (lf 6493992581253686394892) (lf 12819292319) (lf 12819292319)) (lf 7315742763) (lf 116561319805012)) (node (node (lf 1368227) (lf 100063880413238) (lf 1368227) (lf 1368227)) (node (lf 59928551710789) (lf 1098971778305130538) (lf 59928551710789) (lf 59928551710789)) (lf 14093884496544902529118) (lf 7822194189957278826520))) (node (node (node (lf 40134926016521) (lf 900806793335734302) (lf 40134926016521) (lf 40134926016521)) (node (lf 1369121227708629008) (lf 1004393987374891044) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 2023623) (lf 3408225)) (node (node (lf 26939175854089) (lf 8456699944) (lf 26939175854089) (lf 26939175854089)) (node (lf 1515577) (lf 792721504474628104) (lf 1515577) (lf 1515577)) (lf 1876163) (lf 13087522846)) (node (node (lf 10330428896601853558792) (lf 13690994764) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1613893) (lf 9002839847275296391180) (lf 1613893) (lf 1613893)) (lf 131407344877774) (lf 819734300642836496)) (node (node (lf 88859811120682653817520134) (lf 109959619477576) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 990904631520952460) (lf 7674593222366639472676) (lf 990904631520952460) (lf 990904631520952460)) (lf 3358987) (lf 810731503863889944)))) (node (node (node (node (lf 1597573) (lf 83571340214296) (lf 1597573) (lf 1597573)) (node (lf 57727649128485) (lf 1004392885984198664) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027448525) (lf 7674674288259443916838) (lf 14027448525) (lf 14027448525)) (lf 3162407)) (node (node (lf 10403029131) (lf 13422362664) (lf 10403029131) (lf 10403029131)) (node (lf 8929061901273753084066) (lf 1004403883382341674) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 614427) (lf 3178869)) (node (node (lf 7674638256168252850312) (lf 900814489917128748) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3959840811) (lf 6789194527430081380360) (lf 3959840811) (lf 3959840811)) (lf 7852564517) (lf 13691805772)) (node (node (lf 10671579275) (lf 819754096684089396) (lf 10671579275) (lf 10671579275)) (node (lf 57729259987013) (lf 6789140490831622602772) (lf 57729259987013) (lf 57729259987013)) (lf 112434676543674628493180980) (lf 819734305072136208))) (node (node (node (lf 4630683653) (lf 774706005379743774) (lf 4630683653) (lf 4630683653)) (node (lf 8633913990596238000266) (lf 1004407179904008204) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327672045589) (lf 1044931877821808688) (lf 64327672045589) (lf 64327672045589)) (lf 3178809)) (node (node (lf 95117487743109) (lf 100063880069160) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702591025331) (lf 1004407182454145074) (lf 134702591025331) (lf 134702591025331)) (lf 8389402717) (lf 3383707)) (node (node (lf 99516071190675) (lf 113261777895476) (lf 99516071190675) (lf 99516071190675)) (node (lf 1024053) (lf 1098953083654602760) (lf 1024053) (lf 1024053)) (lf 16577847527) (lf 107214598307894)) (node (node (lf 8191210140627843104910) (lf 98964503199796) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8560262142083443769480) (lf 792724804620124198) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 13872496543863466164280) (lf 711652312464211992))) (node (node (node (lf 9597689991) (lf 810734802398773278) (lf 9597689991) (lf 9597689991)) (node (lf 7315234853) (lf 1004407180440879124) (lf 7315234853) (lf 7315234853)) (lf 581655) (lf 3424585)) (node (node (lf 113809185431691) (lf 112158642372648) (lf 113809185431691) (lf 113809185431691)) (node (lf 34638441930775) (lf 720652915320127496) (lf 34638441930775) (lf 34638441930775)) (lf 12986944728738600517712) (lf 13087473688)) (node (node (lf 3691241495) (lf 113262180548666) (lf 3691241495) (lf 3691241495)) (node (lf 12819243169) (lf 8560036924712169029644) (lf 12819243169) (lf 12819243169)) (lf 16846250155) (lf 5829855753602429288464)) (node (node (lf 88253503491431971867082756) (lf 100064014860342) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 59929625501773) (lf 96767761547312) (lf 59929625501773) (lf 59929625501773)) (lf 3227907) (lf 774702707247513624))) (node (node (node (lf 84122371432583) (lf 918821193724297246) (lf 84122371432583) (lf 84122371432583)) (node (lf 1369121227708629008) (lf 1004403882979688484) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 1777753) (lf 3539297)) (node (node (lf 10035389090457605750796) (lf 102266124582956) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 31339772715033) (lf 6125057697579801018376) (lf 31339772715033) (lf 31339772715033)) (lf 1892547) (lf 107214597963816)) (node (node (lf 10330573028832560971784) (lf 13825441870) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 117111747322053) (lf 6272559595874242691086) (lf 117111747322053) (lf 117111747322053)) (lf 1908945) (lf 954842291477217296)) (node (node (lf 126456052375714) (lf 112158642536524) (lf 126456052375714) (lf 126456052375714)) (node (lf 100948774286038799349235726) (lf 6789194542823244169252) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3375385) (lf 819738701508034584)))) (node (node (node (node (lf 1204363) (lf 810734797835272222) (lf 1204363) (lf 1204363)) (node (lf 31339370061833) (lf 1004403881100640264) (lf 31339370061833) (lf 31339370061833)) (node (lf 14027432137) (lf 8560081977201117233194) (lf 14027432137) (lf 14027432137)) (lf 3244331)) (node (node (lf 11476787339) (lf 786472) (lf 11476787339) (lf 11476787339)) (node (lf 3825639475) (lf 1044957720505810986) (lf 3825639475) (lf 3825639475)) (lf 1810635) (lf 3309941)) (node (node (lf 12013707411) (lf 927836087681400876) (lf 12013707411) (lf 12013707411)) (node (lf 102816351084699) (lf 7674647250169005228040) (lf 102816351084699) (lf 102816351084699)) (lf 15638241445) (lf 1597560)) (node (node (lf 221205) (lf 837768495193604148) (lf 221205) (lf 221205)) (node (lf 57729259970569) (lf 9002839851673342902292) (lf 57729259970569) (lf 57729259970569)) (lf 134706416615636) (lf 918813497142902800))) (node (node (node (lf 11074084997) (lf 109961766567966) (lf 11074084997) (lf 11074084997)) (node (lf 3288703019) (lf 122606285078542) (lf 3288703019) (lf 3288703019)) (node (lf 102762974726248130400632852) (lf 936849884811231288) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3162431)) (node (node (lf 918828891648401546) (lf 102261024309288) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 101716973625493) (lf 122607895412792) (lf 101716973625493) (lf 101716973625493)) (lf 761941) (lf 878285499884830736)) (node (node (lf 117108257235077) (lf 12080611380) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638576148511) (lf 747685508469276684) (lf 34638576148511) (lf 34638576148511)) (lf 1908841) (lf 927851487487967304)) (node (node (lf 10805829777) (lf 837769594571014198) (lf 10805829777) (lf 10805829777)) (node (lf 5167996939) (lf 91270203408422) (lf 5167996939) (lf 5167996939)) (lf 8523849851) (lf 83570937102360))) (node (node (node (lf 11208417415) (lf 819742001653530654) (lf 11208417415) (lf 11208417415)) (node (lf 97318390292621) (lf 122606687879206) (lf 97318390292621) (lf 97318390292621)) (lf 1777863) (lf 3391829)) (node (node (lf 711647915559436422) (lf 113258019799080) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105015777091763) (lf 6789032397843495747592) (lf 105015777091763) (lf 105015777091763)) (lf 1585320401457315920) (lf 900827138058944536)) (node (node (lf 12282175639) (lf 12483264570) (lf 12282175639) (lf 12282175639)) (node (lf 1515681) (lf 7010555458514021908492) (lf 1515681) (lf 1515681)) (lf 13429788191944845590572) (lf 711647908646338576)) (node (node (lf 99517413499013) (lf 102262635233338) (lf 99517413499013) (lf 99517413499013)) (node (lf 100344827939109294114947084) (lf 1044936279357980728) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 3293443) (lf 109961363914776))) (node (node (node (lf 684626317392527492) (lf 86869472444446) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1450129) (lf 116009483468836) (lf 1450129) (lf 1450129)) (lf 6510288969) (lf 3178857)) (node (node (lf 97316511015053) (lf 11543707692) (lf 97316511015053) (lf 97316511015053)) (node (lf 66524279119913) (lf 738665112927502344) (lf 66524279119913) (lf 66524279119913)) (lf 1925283) (lf 878301994438541356)) (node (node (lf 6789122479188201341064) (lf 14228111444) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 117111747289221) (lf 9002776797980024717326) (lf 117111747289221) (lf 117111747289221)) (lf 7852679219) (lf 79173293244432)) (node (node (lf 26940786663461) (lf 116556286394452) (lf 26940786663461) (lf 26940786663461)) (node (lf 8781650092566125265038) (lf 792723701618835492) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3522841) (lf 7527109335172172431384))))) (node (node (node (node (node (lf 155655) (lf 918817894920978456) (lf 155655) (lf 155655)) (node (lf 26940786663433) (lf 8456700000) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535523155985) (lf 9002839860469435924516) (lf 44535523155985) (lf 44535523155985)) (lf 3473695)) (node (node (lf 900803498022609028) (lf 86869875327006) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 92487031319405306755432466) (lf 1004403883113906214) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 14564368585) (lf 3244397)) (node (node (lf 114908697043081) (lf 6863008545114027376684) (lf 114908697043081) (lf 114908697043081)) (node (lf 101717107974297) (lf 6494019600652427411464) (lf 101717107974297) (lf 101717107974297)) (lf 7852597349) (lf 12214255651)) (node (node (lf 7969822190145161560200) (lf 1032312) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 98531217785703672605851654) (lf 747685509006147604) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 68727597867123) (lf 112159850332176))) (node (node (node (lf 1089541) (lf 954849988058611742) (lf 1089541) (lf 1089541)) (node (lf 10994736873683535806474) (lf 122604674187272) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 696403) (lf 1098971775352274986) (lf 696403) (lf 696403)) (lf 3244337)) (node (node (lf 3020038157) (lf 98964099989544) (lf 3020038157) (lf 3020038157)) (node (lf 3825639445) (lf 1004407182319927344) (lf 3825639445) (lf 3825639445)) (lf 2056395) (lf 3449251)) (node (node (lf 1677893637) (lf 94566322470956) (lf 1677893637) (lf 1677893637)) (node (lf 1126004372998013082) (lf 7674728314962298044424) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 7047274567) (lf 819754091852234787)) (node (node (lf 10551960982613777399830) (lf 918833288486420532) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 114912455598217) (lf 828752502127525924) (lf 114912455598217) (lf 114912455598217)) (lf 8121147447) (lf 86871619387416))) (node (node (node (lf 11074183301) (lf 10604183582) (lf 11074183301) (lf 11074183301)) (node (lf 3288703013) (lf 1004403881503293454) (lf 3288703013) (lf 3288703013)) (lf 9002984002601856041108) (lf 3350935)) (node (node (lf 43431850270731) (lf 109957605818408) (lf 43431850270731) (lf 43431850270731)) (node (lf 1098979476296319140) (lf 1071979319612260414) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1826911) (lf 878301992559493136)) (node (node (lf 954862087250813074) (lf 116560447045686) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1432213954964701238) (lf 936836692819181580) (lf 1432213954964701238) (lf 1432213954964701238)) (lf 128108541542600) (lf 112163273293900)) (node (node (lf 352291) (lf 927841587118587958) (lf 352291) (lf 352291)) (node (lf 13893197963) (lf 936842191719497770) (lf 13893197963) (lf 13893197963)) (lf 8389615733) (lf 6715389545532692463640))) (node (node (node (lf 13745036271621) (lf 837756400163045406) (lf 13745036271621) (lf 13745036271621)) (node (lf 96768634421388) (lf 127558315409512) (lf 96768634421388) (lf 96768634421388)) (lf 1827015) (lf 3391835)) (node (node (lf 927828394254614662) (lf 8322285608) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 9076653869361651925142) (lf 639585921125171208) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1892581) (lf 86864103235614)) (node (node (lf 12282159239) (lf 13422805064) (lf 12282159239) (lf 12282159239)) (node (lf 1614019) (lf 7231952416195958210572) (lf 1614019) (lf 1614019)) (lf 69826438324303) (lf 711647914015047696)) (node (node (lf 1026919682161262724) (lf 102263038115898) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8117504253868195217548) (lf 134151156957292) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3383707) (lf 10201563160)))) (node (node (node (node (lf 1138821) (lf 954846691940007960) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 1004379691844468744) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388905489) (lf 6789194543922755797030) (lf 44535388905489) (lf 44535388905489)) (lf 3195173)) (node (node (lf 5033517067) (lf 12080021544) (lf 5033517067) (lf 5033517067)) (node (lf 102816619585683) (lf 1099000915765919782) (lf 102816619585683) (lf 102816619585683)) (lf 1007709) (lf 3359091)) (node (node (lf 6493974569610265067656) (lf 837764096744439852) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1531963) (lf 8560054936911655288840) (lf 1531963) (lf 1531963)) (lf 7315693637) (lf 12482797626)) (node (node (lf 483355) (lf 819754094670823476) (lf 483355) (lf 483355)) (node (lf 15503843527) (lf 828750302298963988) (lf 15503843527) (lf 15503843527)) (lf 66528305913909) (lf 9664692240))) (node (node (node (lf 2483134469) (lf 86869874638878) (lf 2483134469) (lf 2483134469)) (node (lf 837764100167843978) (lf 1004399483322499084) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1990867) (lf 855780693471903792) (lf 1990867) (lf 1990867)) (lf 3359031)) (node (node (lf 95117487743115) (lf 927841584031383592) (lf 95117487743115) (lf 95117487743115)) (node (lf 7852171285) (lf 122607358541872) (lf 7852171285) (lf 7852171285)) (lf 1810525) (lf 3391869)) (node (node (lf 5704425477) (lf 102266661453876) (lf 5704425477) (lf 5704425477)) (node (lf 1024059) (lf 8781587002582412951560) (lf 1024059) (lf 1024059)) (lf 16577798375) (lf 900827140072210486)) (node (node (lf 87421577519247) (lf 98964368785460) (lf 87421577519247) (lf 87421577519247)) (node (lf 7969930299079227113608) (lf 90170691780644) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 135805928259766) (lf 711652310450946072))) (node (node (node (lf 1006706695) (lf 6862999530218191224862) (lf 1006706695) (lf 1006706695)) (node (lf 7315267629) (lf 122605076840462) (lf 7315267629) (lf 7315267629)) (lf 729111) (lf 3293509)) (node (node (lf 43432789794827) (lf 112156629106728) (lf 43432789794827) (lf 43432789794827)) (node (lf 34638441930803) (lf 1099005867393450088) (lf 34638441930803) (lf 34638441930803)) (lf 778271) (lf 107212584583192)) (node (node (lf 2080579607) (lf 12214845494) (lf 2080579607) (lf 2080579607)) (node (lf 105015911309471) (lf 738667311950757900) (lf 105015911309471) (lf 105015911309471)) (lf 7449960523) (lf 13087244384)) (node (node (lf 1400995) (lf 100064014630966) (lf 1400995) (lf 1400995)) (node (lf 42336231399437) (lf 828759099197292592) (lf 42336231399437) (lf 42336231399437)) (lf 14093884496544902398014) (lf 774702705234247704))) (node (node (node (lf 40134926082057) (lf 900806795214782494) (lf 40134926082057) (lf 40134926082057)) (node (lf 167129056116776) (lf 1004396186398179364) (lf 167129056116776) (lf 167129056116776)) (lf 1630359) (lf 3440993)) (node (node (lf 44533509398543) (lf 8456732712) (lf 44533509398543) (lf 44533509398543)) (node (lf 31339772813353) (lf 828750301493657608) (lf 31339772813353) (lf 31339772813353)) (lf 1876131) (lf 89620801896478)) (node (node (lf 10330573011789929414664) (lf 13691224140) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 97926681079912863791333380) (lf 855760902262603788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1958121) (lf 837748699420753936)) (node (node (lf 10847144912192639614982) (lf 927853681746493516) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 990906280989720716) (lf 8560036937906308562980) (lf 990906280989720716) (lf 990906280989720716)) (lf 3375377) (lf 810731504132325400)))) (node (node (node (node (lf 1138823) (lf 83571206193176) (lf 1138823) (lf 1138823)) (node (lf 31338833158153) (lf 1004393985495842824) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027448521) (lf 8560118003799113007142) (lf 14027448521) (lf 14027448521)) (lf 3227943)) (node (node (lf 11476770955) (lf 13690830888) (lf 11476770955) (lf 11476770955)) (node (lf 8929043885775664726162) (lf 1004407181917274154) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1007643) (lf 3195253)) (node (node (lf 7674638256168252833928) (lf 7600977387255553949740) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959775259) (lf 7674638242969750470664) (lf 3959775259) (lf 3959775259)) (lf 6778560549) (lf 13826023502)) (node (node (lf 12550660251) (lf 837768493180338228) (lf 12550660251) (lf 12550660251)) (node (lf 40136939708425) (lf 9002749779680795328532) (lf 40136939708425) (lf 40136939708425)) (lf 112434676557187076642734132) (lf 819734305474789392))) (node (node (node (lf 4630814725) (lf 98966650126366) (lf 4630814725) (lf 4630814725)) (node (lf 1053944578863022218) (lf 1044957718492545036) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327135043605) (lf 1098975073887158320) (lf 64327135043605) (lf 64327135043605)) (lf 3211577)) (node (node (lf 112711552868493) (lf 100064014286888) (lf 112711552868493) (lf 112711552868493)) (node (lf 99517816152213) (lf 1004407182856798264) (lf 99517816152213) (lf 99517816152213)) (lf 794717) (lf 3441023)) (node (node (lf 117108257235091) (lf 116560312827956) (lf 117108257235091) (lf 117108257235091)) (node (lf 1024045) (lf 6493920523659648335884) (lf 1024045) (lf 1024045)) (lf 16040911015) (lf 107214598537270)) (node (node (lf 8191210140627843072142) (lf 98964503232564) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8560262142083443753096) (lf 828753601639153702) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 13872496543863466033208) (lf 10200875032))) (node (node (node (lf 11208302727) (lf 810734802667208734) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 122605479493652) (lf 59926403915789) (lf 59926403915789)) (lf 974871) (lf 3391821)) (node (node (lf 87420906365063) (lf 954876376337989672) (lf 87420906365063) (lf 87420906365063)) (node (lf 65425170178103) (lf 6124949611188743929864) (lf 65425170178103) (lf 65425170178103)) (lf 12986944728738600517712) (lf 810731499300347928)) (node (node (lf 10268893331) (lf 116560715481146) (lf 10268893331) (lf 10268893331)) (node (lf 1564849) (lf 6494019602851450667020) (lf 1564849) (lf 1564849)) (lf 15772246187) (lf 83572547584016)) (node (node (lf 88255274414894044227608610) (lf 900822186498523194) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 59928551661581) (lf 828760198708920370) (lf 59928551661581) (lf 59928551661581)) (lf 3252619) (lf 98966247473176))) (node (node (node (lf 110511187370119) (lf 918821193858514974) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879686289) (lf 1004407181514620964) (lf 11879686289) (lf 11879686289)) (lf 6510288981) (lf 3162467)) (node (node (lf 10035389090457605734408) (lf 112161729380396) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 66524279136297) (lf 6493992579054663139336) (lf 66524279136297) (lf 66524279136297)) (lf 1892515) (lf 109964249595944)) (node (node (lf 88520954929289) (lf 14227865684) (lf 88520954929289) (lf 88520954929289)) (node (lf 125908377215173) (lf 6493920524759159963662) (lf 125908377215173) (lf 125908377215173)) (lf 1908913) (lf 79171279978512)) (node (node (lf 126455045701766) (lf 112158508515404) (lf 126455045701766) (lf 126455045701766)) (node (lf 8781650092566125297862) (lf 7010555471708161441828) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3408153) (lf 819738703118647320)))) (node (node (node (node (lf 1597579) (lf 819741997224230942) (lf 1597579) (lf 1597579)) (node (lf 57728186064937) (lf 1004407179635572744) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912724066449) (lf 792727000153718826) (lf 114912724066449) (lf 114912724066449)) (lf 3260715)) (node (node (lf 11476885643) (lf 983080) (lf 11476885643) (lf 11476885643)) (node (lf 3557187621) (lf 122606955888682) (lf 3557187621) (lf 3557187621)) (lf 2056413) (lf 3252619)) (node (node (lf 7748434236364146507923) (lf 954857685445673004) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001260109995) (lf 7674674271766769500168) (lf 138001260109995) (lf 138001260109995)) (lf 16443547845) (lf 1335420)) (node (node (lf 172045) (lf 900818889574252596) (lf 172045) (lf 172045)) (node (lf 57729796874249) (lf 747687708834709540) (lf 57729796874249) (lf 57729796874249)) (lf 134706416615604) (lf 79172891050000))) (node (node (node (lf 13221568645) (lf 112160789856286) (lf 13221568645) (lf 13221568645)) (node (lf 3020251173) (lf 1004392886386851854) (lf 3020251173) (lf 3020251173)) (lf 134704470204565) (lf 3211583)) (node (node (lf 918828891447050372) (lf 102262634922024) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025317) (lf 1099000916973879352) (lf 134702591025317) (lf 134702591025317)) (lf 8389369933) (lf 79167521841168)) (node (node (lf 117110136316053) (lf 12080627764) (lf 117110136316053) (lf 117110136316053)) (node (lf 69823216705591) (lf 765699906978791436) (lf 69823216705591) (lf 69823216705591)) (lf 66527500754985) (lf 954873085252239432)) (node (node (lf 10805780625) (lf 837769594705231926) (lf 10805780625) (lf 10805780625)) (node (lf 13893214411) (lf 792727003643379754) (lf 13893214411) (lf 13893214411)) (lf 8389615675) (lf 83571205537816))) (node (node (node (lf 13356032135) (lf 819742001921966110) (lf 13356032135) (lf 13356032135)) (node (lf 95119232770189) (lf 122606956314666) (lf 95119232770189) (lf 95119232770189)) (lf 2023641) (lf 3539285)) (node (node (lf 7600770206283894702214) (lf 113258154016808) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101717107957927) (lf 7674476113383164837896) (lf 101717107957927) (lf 101717107957927)) (lf 942181) (lf 918841536568459288)) (node (node (lf 10671546515) (lf 12483280954) (lf 10671546515) (lf 10671546515)) (node (lf 1450145) (lf 7231916387398939181068) (lf 1450145) (lf 1450145)) (lf 13429720636300764741676) (lf 86871082516496)) (node (node (lf 125906229502117) (lf 102262903668794) (lf 125906229502117) (lf 125906229502117)) (node (lf 100344827939109294114897932) (lf 101165808058424) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 3326211) (lf 112160387203096))) (node (node (node (lf 7379382255801213173892) (lf 86869740879902) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1466419) (lf 122606553235492) (lf 1466419) (lf 1466419)) (lf 8120967257) (lf 3211625)) (node (node (lf 88520417992841) (lf 11543740460) (lf 88520417992841) (lf 88520417992841)) (node (lf 66524279119897) (lf 6494001586253917896712) (lf 66524279119897) (lf 66524279119897)) (lf 1990851) (lf 12080021539)) (node (node (lf 7969714099905612644488) (lf 983136) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8412634141899923931268) (lf 7231916388498450808846) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 111830139851395719213236274) (lf 98965710602256)) (node (node (lf 31338833174565) (lf 116556554829908) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092016033906830) (lf 6789203550022498926628) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3391773) (lf 837753100017549336))))) (node (node (node (node (node (lf 155659) (lf 918817895189413912) (lf 155659) (lf 155659)) (node (lf 57727649128487) (lf 8456732768) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750412361) (lf 855774096402137124) (lf 53331750412361) (lf 53331750412361)) (lf 3490079)) (node (node (lf 1138699) (lf 11543085096) (lf 1138699) (lf 1138699)) (node (lf 102816619602099) (lf 1004407181648838694) (lf 102816619602099) (lf 102816619602099)) (lf 14564368537) (lf 3260781)) (node (node (lf 97317584773261) (lf 819749696624312364) (lf 97317584773261) (lf 97317584773261)) (node (lf 12416639129) (lf 6789167505832317108232) (lf 12416639129) (lf 12416639129)) (lf 7047258181) (lf 12214362166)) (node (node (lf 253979) (lf 1032316) (lf 253979) (lf 253979)) (node (lf 13893181639) (lf 765699907515662356) (lf 13893181639) (lf 13893181639)) (lf 68727597867109) (lf 116557896908816))) (node (node (node (lf 1409359877) (lf 86867861372958) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532266470469812234) (lf 122606285062156) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 942163) (lf 7674674293757002055728) (lf 942163) (lf 942163)) (lf 3309873)) (node (node (lf 5167521805) (lf 98964368425000) (lf 5167521805) (lf 5167521805)) (node (lf 7852204085) (lf 1004417077924724784) (lf 7852204085) (lf 7852204085)) (lf 1663131) (lf 3506553)) (node (node (lf 3556974613) (lf 94566456688684) (lf 3556974613) (lf 3556974613)) (node (lf 1126002723126591642) (lf 882780301003620360) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 7047274535) (lf 819754092724666420)) (node (node (lf 10551960982613777399822) (lf 954862083492184116) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128106595131529) (lf 855774099891798052) (lf 128106595131529) (lf 128106595131529)) (lf 8523800631) (lf 6715326495137909162008))) (node (node (node (lf 13221798021) (lf 10604216350) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 1004407180038225934) (lf 26941055082509) (lf 26941055082509)) (lf 9003002017000365523092) (lf 3547567)) (node (node (lf 17043571204103) (lf 109959216431144) (lf 17043571204103) (lf 17043571204103)) (node (lf 1098979476296319124) (lf 1099000917376532542) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 794719) (lf 900827137522073616)) (node (node (lf 954862087049461892) (lf 12214599734) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819325111) (lf 1044923083876270092) (lf 12819325111) (lf 12819325111)) (lf 1925227) (lf 116556554731555)) (node (node (lf 417827) (lf 927841587252805686) (lf 417827) (lf 417827)) (node (lf 1679437) (lf 1044928582776586282) (lf 1679437) (lf 1679437)) (lf 8389566573) (lf 6862963498122637312024))) (node (node (node (lf 22541666230281) (lf 837756400431480862) (lf 22541666230281) (lf 22541666230281)) (node (lf 1450033) (lf 14966587500) (lf 1450033) (lf 1450033)) (lf 2023647) (lf 3318163)) (node (node (lf 1187857) (lf 8456503336) (lf 1187857) (lf 1187857)) (node (lf 9076626847213796245654) (lf 7674512142180183867400) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1925349) (lf 10603487262)) (node (node (lf 1253401) (lf 113263388508236) (lf 1253401) (lf 1253401)) (node (lf 1630403) (lf 7674674273965792755724) (lf 1630403) (lf 1630403)) (lf 69826438291535) (lf 711647914283483152)) (node (node (lf 8412526040113556504708) (lf 954873078608461896) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 936861435992506508) (lf 6494001601647080685604) (lf 936861435992506508) (lf 936861435992506508)) (lf 3211529) (lf 10201579544)))) (node (node (node (node (lf 1204357) (lf 83570937561112) (lf 1204357) (lf 1204357)) (node (lf 31339370061861) (lf 1004380791356112904) (lf 31339370061861) (lf 31339370061861)) (node (lf 53331750395921) (lf 7674638259462424887334) (lf 53331750395921) (lf 53331750395921)) (lf 3227941)) (node (node (lf 80396297311661228071944203) (lf 12214255656) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 133603213631667) (lf 1004399485335765034) (lf 133603213631667) (lf 133603213631667)) (lf 761883) (lf 3391859)) (node (node (lf 7674638247921714299016) (lf 7527172396562072010796) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4228341811) (lf 765686710691774472) (lf 4228341811) (lf 4228341811)) (lf 7315693605) (lf 13087752250)) (node (node (lf 3959676955) (lf 819754096281436212) (lf 3959676955) (lf 3959676955)) (node (lf 13893165191) (lf 1098966279941685268) (lf 13893165191) (lf 13893165191)) (lf 68727329169461) (lf 9664708624))) (node (node (node (lf 4630618117) (lf 94568603549726) (lf 4630618117) (lf 4630618117)) (node (lf 1053944578930204834) (lf 1004403881369075724) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1728659) (lf 882802291236175920) (lf 1728659) (lf 1728659)) (lf 3424567)) (node (node (lf 112709673787531) (lf 954863182198259752) (lf 112709673787531) (lf 112709673787531)) (node (lf 101716973740197) (lf 1071979318672736304) (lf 101716973740197) (lf 101716973740197)) (lf 6510321749) (lf 3416479)) (node (node (lf 5704687637) (lf 109963242962996) (lf 5704687637) (lf 5704687637)) (node (lf 434221) (lf 9002947931467330224136) (lf 434221) (lf 434221)) (lf 15638257863) (lf 918841538581725238)) (node (node (lf 8191075032088930599054) (lf 98964503003188) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8560226109437932765320) (lf 1098968479770247204) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 66528306077753) (lf 711652312061558808))) (node (node (node (lf 2617319431) (lf 7379508364282998194206) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416781) (lf 1004396185324437524) (lf 59926672416781) (lf 59926672416781)) (lf 679959) (lf 3342661)) (node (node (lf 43432789794823) (lf 112158239719464) (lf 43432789794823) (lf 43432789794823)) (node (lf 31339772796967) (lf 130856849883244) (lf 31339772796967) (lf 31339772796967)) (lf 1827023) (lf 774702701744513048)) (node (node (lf 1677910023) (lf 109963645616186) (lf 1677910023) (lf 1677910023)) (node (lf 105015844192414) (lf 9002749775282748817420) (lf 105015844192414) (lf 105015844192414)) (lf 7449960491) (lf 13087260768)) (node (node (lf 1466531) (lf 100063880609846) (lf 1466531) (lf 1466531)) (node (lf 59928820162629) (lf 855780696961564720) (lf 59928820162629) (lf 59928820162629)) (lf 3187075) (lf 774702706844860440))) (node (node (node (lf 79790579942186610048679940) (lf 900806795349000222) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1369121227708629008) (lf 950356289404665892) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 2023575) (lf 3490145)) (node (node (lf 26939175837705) (lf 98967589650476) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339772813337) (lf 936836692550746120) (lf 31339772813337) (lf 31339772813337)) (lf 1925351) (lf 107212987940894)) (node (node (lf 10330573028832560988180) (lf 116562057658446) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 97926681115941660810297348) (lf 882782500026875916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1958097) (lf 918813493921382416)) (node (node (lf 127005875298439) (lf 112158239883340) (lf 127005875298439) (lf 127005875298439)) (node (lf 61028331806735) (lf 6494019616045590200356) (lf 61028331806735) (lf 61028331806735)) (lf 3522833) (lf 810731504266543128)))) (node (node (node (node (lf 1204359) (lf 83571340443672) (lf 1204359) (lf 1204359)) (node (lf 57728185999397) (lf 1004396184519131144) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912858284177) (lf 1098969576329019430) (lf 114912858284177) (lf 114912858284177)) (lf 3162411)) (node (node (lf 13624254603) (lf 13825065000) (lf 13624254603) (lf 13624254603)) (node (lf 8929061900174174208146) (lf 1004410480452206634) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 104576584825608356753915930) (lf 3228021)) (node (node (lf 3422724115) (lf 918828888426643500) (lf 3422724115) (lf 3422724115)) (node (lf 8254873643) (lf 8560081958509419560968) (lf 8254873643) (lf 8254873643)) (lf 16443580645) (lf 14228676692)) (node (node (lf 12550627475) (lf 837768494790950964) (lf 12550627475) (lf 12550627475)) (node (lf 57729796874309) (lf 792714905525813268) (lf 57729796874309) (lf 57729796874309)) (lf 134706483601589) (lf 837748701971038224))) (node (node (node (lf 9463472261) (lf 100066161770526) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 122604942622732) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400632900) (lf 9002839868166017318962) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3178813)) (node (node (lf 774698310208405636) (lf 918836583665713192) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702322573477) (lf 936849883133509688) (lf 134702322573477) (lf 134702322573477)) (lf 6241820749) (lf 3506559)) (node (node (lf 117110136283283) (lf 12080382004) (lf 117110136283283) (lf 117110136283283)) (node (lf 1423205655862738988) (lf 666609717912698892) (lf 1423205655862738988) (lf 1423205655862738988)) (lf 16577781927) (lf 107214598553654)) (node (node (lf 8191210140077751713934) (lf 837769592691966006) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663051) (lf 855775199403425830) (lf 1663051) (lf 1663051)) (lf 13872496543862660726840) (lf 918817891967893528))) (node (node (node (lf 13355786375) (lf 7822239229252087496734) (lf 13355786375) (lf 13355786375)) (node (lf 7315234829) (lf 1071979316793688084) (lf 7315234829) (lf 7315234829)) (lf 103367511432038938879508502) (lf 3359055)) (node (node (lf 113809185431687) (lf 113256140750888) (lf 113809185431687) (lf 113809185431687)) (node (lf 93696104730989123407855638) (lf 6272523563778688778248) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1585320401457348696) (lf 810731500307120152)) (node (node (lf 10671562903) (lf 12483035194) (lf 10671562903) (lf 10671562903)) (node (lf 1564833) (lf 765688909715030028) (lf 1564833) (lf 1564833)) (lf 68726792233005) (lf 684626314640162832)) (node (node (lf 88255274378863047984037892) (lf 900822188511789114) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344237589254090412032012) (lf 1098976176351641650) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 3260675) (lf 100065759117336))) (node (node (node (lf 84122371432581) (lf 927828392979054622) (lf 84122371432581) (lf 84122371432581)) (node (lf 1450157) (lf 1004417077119418404) (lf 1450157) (lf 1450157)) (lf 8120901717) (lf 3228003)) (node (node (lf 79724190736521) (lf 116559775957036) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524279136281) (lf 7674584199774221926408) (lf 66524279136281) (lf 66524279136281)) (lf 1990891) (lf 116561319460904)) (node (node (lf 88520954912905) (lf 14228062292) (lf 88520954912905) (lf 88520954912905)) (node (lf 117111478853765) (lf 87970460565518) (lf 117111478853765) (lf 117111478853765)) (lf 1712305) (lf 79172890591248)) (node (node (lf 1035927981061849222) (lf 112158642733132) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8191291231262545068174) (lf 7674638258362913259556) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3424537) (lf 819738703387082776)))) (node (node (node (node (lf 1335443) (lf 837756396002148382) (lf 1335443) (lf 1335443)) (node (lf 57727649128457) (lf 936823494854443016) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027432081) (lf 9002803834970951778346) (lf 14027432081) (lf 14027432081)) (lf 3326251)) (node (node (lf 13624500363) (lf 1015848) (lf 13624500363) (lf 13624500363)) (node (lf 3557187605) (lf 1099000916034355242) (lf 3557187605) (lf 3557187605)) (lf 1810587) (lf 3375481)) (node (node (lf 1220629) (lf 94566053838892) (lf 1220629) (lf 1220629)) (node (lf 855786745484361882) (lf 8560117987306438590472) (lf 855786745484361882) (lf 855786745484361882)) (lf 16443547813) (lf 1015875)) (node (node (lf 1279072873453092876) (lf 900818889842688052) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 99135754527527676485877828) (lf 765702107344224292) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1103514964915290292) (lf 79173293703184))) (node (node (node (lf 10000375941) (lf 113260301500446) (lf 10000375941) (lf 10000375941)) (node (lf 3020251149) (lf 1004393985898496014) (lf 3020251149) (lf 3020251149)) (lf 9003002018649834406084) (lf 3244351)) (node (node (lf 918828891648401540) (lf 102262903357480) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702591025301) (lf 1004410481794383934) (lf 134702591025301) (lf 134702591025301)) (lf 761933) (lf 79169333821456)) (node (node (lf 117110136283269) (lf 102266795671606) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823216705567) (lf 792721504743063564) (lf 69823216705567) (lf 69823216705567)) (lf 66527500509225) (lf 927853686511222860)) (node (node (lf 88521290481808) (lf 900819989354315830) (lf 88521290481808) (lf 88521290481808)) (node (lf 15772262603) (lf 801734202898137130) (lf 15772262603) (lf 15772262603)) (lf 8523833403) (lf 83571339755544))) (node (node (node (lf 7305658333200028598407) (lf 819742002056183838) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390243469) (lf 122607358967856) (lf 97318390243469) (lf 97318390243469)) (lf 1777815) (lf 3359063)) (node (node (lf 927820697673220230) (lf 116556554731560) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 105015642841255) (lf 8559919828922833928200) (lf 105015642841255) (lf 105015642841255)) (lf 876647) (lf 954870333587488792)) (node (node (lf 12282159251) (lf 13422559304) (lf 12282159251) (lf 12282159251)) (node (lf 104465954111648) (lf 8560081960708442816524) (lf 104465954111648) (lf 104465954111648)) (lf 110016824868412175078228012) (lf 6715326490739862650896)) (node (node (lf 810742502000967812) (lf 102263037886522) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912724033677) (lf 1098979474886524984) (lf 114912724033677) (lf 114912724033677)) (lf 3350935) (lf 116558433779736))) (node (node (node (lf 900799099506311300) (lf 86869875097630) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 92484965266054652776169490) (lf 1071979317867429924) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 6510288921) (lf 3309929)) (node (node (lf 114908697059465) (lf 11543756844) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524279021593) (lf 6789149491433807593480) (lf 66524279021593) (lf 66524279021593)) (lf 8929278100447367282850) (lf 12080930868)) (node (node (lf 7969822190145161576596) (lf 1015904) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8412670170696942895236) (lf 792711606990929934) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16443662515) (lf 100065222246416)) (node (node (lf 22542605918217) (lf 116556555026516) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 9002812838871671652388) (lf 1712209) (lf 1712209)) (lf 3522845) (lf 837753101628162072))))))
set_option maxRecDepth 524288 in
private def p18417 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1040fb81df165e2cac2e382db0a160974585854b038a02845108a1f000210c421a8433164a0d941c083c7016a157c34085cf0c2e02241128311062a0c5c046808b1646125c5718aef0cc619940d585e50bc217b430180f1034e1d72000c04103ee077c5978b2b0b8e142c12e8b0b0a96071401282930ab61a0434285cf0baa185c2f88697044a1654000800705fe04c2149c1df165e2cac2e3850b0a9600bc58a855b04da0a4c34142db804a00bc58a851b03ba2ca410e88a683ef00bc58a81df165e07240f1851b16522cac10e85c71115077e0ef81f704ba2b7416d8add165600943248b2507ce0f5449842dd80b207d216dc2c118dd0a4e3558622852307c40f9801509de08d20fbc51f039207da0efc51f0392077c0fbc1e103c60b0463541df9616071428f8025005e2c540e48b2b0a96098c0ef80410112079430b861b05820af415b85cf0baa2b9c58e8b1b0c421a04315811704e219f4142826d01ce0b2c16784dd043a2c042ae8b29078e14c405c801503ed077e585851f005e072418982631636010415b81e4804b077c11b8291004a2cba148c29903920a440f2804511e90a460ef82370a0219e40e4851f05ba2cbc5858313054e0a4458d41df853200bc58a81c903be0104595888906e10a4658e830d05320c4459182db05260a442bf811b165e23d61568ae68c271aa43094501838a2c2c14c82dd039208dc28081de85bb00941b882dd165d19e614c802f162a072433c82371206077a444c24f15b919e60128b2f06e20b745858b2b0a16171c62386810b9e185c04446498392011c29081e486e32cac14c81c918ce077c59280410cf22b7216ecb2b053200bc58a81c904ba2b7415382a1055a2c7458d8ae7008a0794274851b0a4230f45948b2507ce0b741ea8649160100965958299005e2c540e4851f03ca003c00980250082011c0228add164a0f9c57383d506e2151c2a48b2d054a0a7c58e8b1b0afe0a5427f82dd0a562c045948649840e22521b8cb2b0a1a0f541b0851f0aba1a142ea864906e210c414f859f163519e61f383d511e918562ea86148c3f22242a5861f0bbf138c2ef867898e3093459549038082092c56e48898a96088a044c2370111186613685418c261aa431041ef89fe008c0f784ff004616ac0b282e88a03010456e802f04962c52083c57f0b390226111854b165500be0178501163a022457382a5020d14463558618844f072414081e309ca139c1134281801600340fa84ef0461041e01782810392041c006801503c613940fa4107811200bc6338b250a822cbc2808b1d0392222402081e30a362ca459585af15ce10d4288803306c2171c2ca86990bb2192c1b88aef078e041c05c4889811231c233ec11704fd14160e485048ab307240f1428185022cbc2a0c51f005e07240f18b2b0082011c56e8b2507ce0f5412b88f48a0b01040f142819602022401781c905022ca428d8c6b03c50a0614085c716550a060178501163a16bc282820b0a4e0a042a0437d86ca011c290837c89c30d94023852106fd0a060178501163a16bc282808915ce19f42e886830d2a16542c88431086a13845928365008e14841c083c70ab22caa121c6a90c2d02265958045005e140458e81c901122b741218299056a0b0458d8b2f0b8e071c2bd850b03c61394273851b165216bc2c886930b9e184c314800516020fb4140830d06262c2c04a823287db0b2c0f94005838e082c16780048487011401781eb8392077a044c08916160114017825718ce090a002c1eb000a0a0a121c0a1005e072459283e707aa078c0178501163a072427284e70a362ca4444820b1602089e0fa8015046102260448243044e01140178501163a07240f3851f12062cba1f3c3ed09360f9a481c5c7054e240a017c1c904be2b7463a802f164a14840f28b2b04be2b7412c8b0b011208dc63782278532152c0e282b505822c6c59783130b8e089c31bc6170b9e18dc19b402f84be2b7412c8b0b01122cac2a581c5046e14341ea802f18ee2c6c18982270c2e173c340855f033a171c57382c1165d31de15a8c6e98cb1a74324402f84be2b740178b2b07aa14341b08259161631d4044854b038a08dc0e481e509d2147c59785c70abe1a0434285cf0baa185c324822706e20c341898435163631945734c75808a31ba280cc6d0a0131ce0228c7195ba31be0ce8ae698db0114635cae7008231a60ce8adc8a03319c59281c903be078c14c82bb055e0af4273850115ce2c6c5978b2b022e10d40e3857b0b8e164c34985cf0c520a141868313045e2c2a633c1c9008e14840f1460f8d3a183a632c11b052d19de2ea867709c5318e2a8823098c3071402881e881c71acc30040e181c20054071459f8afe0adc2cf4af9840e07ec57c4c5f812a096c05b4a31946228cc2384c5d8aa608c262dc5c30b8213fa1dac193004507ae29381ea875f0ed422d83ae98b312240c04c578912060a62ac66b18a71abc32d4c51896a067c26a8c4f8bfa1abc3354c4d87720f5a625c3bd07c5312657e8b1304162c5a2f9c6010d6617ca254c4cd031e16fc0d383218b9a061630386710d6d05ee0c2845f02f50c7e19084a9063d311e2a5855a988b06540d84c4389060bdc2da4c41898e11d425784d6987f054c0d244d38962131c207809788fe134a049c093012e12aa61ec11b0529) (ReplayFast.packedGroup 6 0x13340d244d5898e135221fc485098610fa2cfc5a518850f5626883d487db13441f64293838a0a4a142c1cd05090b760e582dc8b03147c2cf442f839a31720f3c1c903cd07960e481e486ff0d941bf442d885a160208ec42f023907860e481e083f3072c0fc422d839a08b20fac1cb03e907ce0e581f283e3072c0f844478852111a220c42908811116214844487ef133c1fb4235839a08d2117c1cd045d08ce0e682328463073411843f9899e0fe21fac4cf07e90fee26783fa87fb133c1fe400180022bda14bc1cf052d0a560e782948d33073c61e41b589a206d20d7c4d1035d19c62688c44836313440d841b389a206ca1a6c34d15b9089e12c82268c2f05540be41b789a206da1c4c38908e1025e0a8847f098e05c430b8096804b0094339466f8d3216d22fbc1870309157e263855f0cde19b433886a50d4e17dc48b4637898e18da63cc0d101aa008a47ac483098223d248bc48305fe01b429f891689af131c26b4c7785ea16942da4c7589060bfc036853f02e20c542db4a21860a04f45104c73899a05340d2464d83921932623c11f0bf5194e35286528c8f185c0b545ff8c8e17fa48bcc4702e11006200891698e316dc34f86b18d66132c35885cc8c571a743154c6f8b7e132c19e85a70b9931b625a85bf031a0cfc280c501089a112c1904c6b82120f8a634c2f518c716942db4439884a10e2624c127097616342854c4788aa16da61fc1c90589078e16281e3058d176e00486670bb52cbe25a81870c5f13343174b2d839a318a595c14d02dd2ca603c8b258842044a591c06702e12c762668341187d2c6e212811f0875078e02281e28bdf191c2f746578d66195a0b9c037016d05ae0b9844d02d52c562128477025e163425d843a887f10a421f438b88520e2a34bc4790d2d2c2e608822118912c060a882d9041a05c2221c42908852b9e19f832189960c82171c48305c52b8e24184c1084a04a42c4843b111322242da48f5884a04a447a4add89a2058c0ca81b68cf311b423582e488df131c25985bb0cf10b8e0b783150b690b86170846f05c50e8e1d185b086430c840d24a2182b6287e243817e933f127424f83229207109447ac589087515862688560911701e462b488998a61a8238fc07700e6008a316c6b30c591ab635085b48d33175434f465f8d66197c22b4495892a173a345c29d1749196634586588d2f04a40b74185899a0d040c24695861205ea343c47d096a135a33ec4c70b4a16fc19e86798b9a176426b4443827a110a32dc41907f50e8e22883a28c9b146c0f0463989a218e20c2c5bb030a30fa31cc349188918de25a855e8c5f157c0a68673034a182632386088c531a94317461f896a11fc2af816f0c2f19b4300c6a50bed06160c285ce8bc7178c3004607807e050400d80bc8bfb10a426184428bf710a4221443f86e610fa2fcc429087d17d6338866e810b17cc0b740838106002c04245f1850e0c7a2f2c2870645140626585008bc71acc33445e189a20d2c0b181b08a03135c33486b30c021ac4280450b88f2109428545d98cd2175635986b08ba30a1c17245cf8996169c1a085cc8ac30d340b18c448abf11fc26b455b8d5e1ab229cc4bb084a11d421d8c551881142e21d816f0cb61abc2fa4501834a11542e644fb8ce2181a26ec6af0bf910ce33786710d4d0fb60ab8c4487ab064c0d841d7806a075a1c5c4c306e611021c0c5390a6e11c21b8c4fb09de01540fa4317807e02f218ac6a70ce217e20ccc095016d00be0008af7062a2c5412281990c1a1aac311802f163a083c1364199805e2c740008af7062a2c5410782a3033102fe04e84aa817702ec00680be862b0d74577430f8a3a1672149c54f052506660008af7038206640ea42db8d1218e2149c08b04490a1604d823084e3073c159857f052907de333864c83bf0e2c01141ab86c210d41b741998a1e2caa098c199032e008a017c35b15dd0006000802f18e22c52000cc6d000102363548628804b05c42f185fa8003077c5978b2b0b8e142c0468ae700022c7401281c902622ca428d856d03c6079459682af0a922c6c2ad81c70af6045c34085cf0c520a141898293161504c60ef8b2f1656171c5738001163a00bc29d857902620abc58d8117035607240fb855104e20c34117829384ba31a2138c11703be2cbc2bd81c70b8e142c01282850c52173c3498593033a10d456e8b2504ba319a0fbc1df165e15ec0e385c70a162c2c189889f0e3e14f430f41ab83be2cbc2bd81c70b8e142c012802f162a07244748591040e1a4c58085cf0a6a18a41f68282826314ec0128649114e0ebc4cf853f136102360008b1d03be2cbc01282bb1656171c49d400786ca0e02000c1310c92011c1b2802f162a077c5978b2b0b8e001c16d850b00022b74012808d078e0e042188c6f056a2c6c2bd85930d2a174431180a704e10236098864900022b740468c77163502360ef8b2f1656171c01281ab0d0e176404641ab83be2cbc59585c70a161582098c1df165e2cac2e3850b00022b7459283d50262176434385608263000456e8b2b03be2cbc2e3800705b600940ce8ae7039201140f282b51636023631c8337061e2c8c1ab8aee81131a2434c4007800231cc0fb400183be2cbc01281c9008207dc12e8b0b165607142e382db03ca000457382b516360c4c31b80888003)) (q (ReplayFast.packedGroup 6 0x332e1068be6999317e40a3467f88fa135a2a1c4b109a9149604880b8870b025405c436386c614941c2867f0a85331e0228446998b214c2d2884a9987011402384408643054c2d2847d06820c84656ccad09ad2c0632a860116010b8e242843f0716160c08f82e29603120c2cf8b0102dd0b8e2d282e2998306540df4cbf8b3a1474220449f893a127c192440d814e10340784cbd890a0e2a65dc03f0086110263cc15d18f20ed60ae81b5036605841da4cb98122037a65bc47f09ad32d62e383da996312941f14ca3832a06ca639cca315b910ce2cf84330c6d31560a682d28d470e3c06b83f68323169c237415d832205740d8458f8b1e14e2257c4af0d452c56210811493f7054430f488988ee2222247c151091d1a760b0869c92530ccc4bc4927830e31ca492c5a50b46274a491c58b0b12269a490c04503cf147c0f3491f923e20dc19f893e923f0cf41a088388a5f11f42974085829a021463949198d6a31ba405c5d909a914be23b8483101514b6297852d08e12036406847f13f5242632883da920f13441a747958b4616943ca466f868225122e6c5bb0cde1732419c5b50ff310cc26a47d38b4616943fc47d18b4616944e647cf8906195430085b708aa05ba3e6c323085e0c7a3e5c00d0461123e0a6885a8643123c246832085c7054417147c9931e16244c846238a22188a3e2c387082a0eca095c12b11ed1f0e093861e8da30d0459746cf824e32c2358c347050e267a33dc34111e1132e358866888af315458a416b85fe0526033816a828b052400781448877103c053866285a704a430f41a38b1216d2095c35d0f9612ec21282d308ae132c09587cd0fa231042dd86690cd619b419987cf0baa314c2ad86550f86168c35585890b960cb42e485b10876158c3e3819b0a76170c2bc8497037e107c1e587c88257115c09588fd11ea314c3358832825704a4265835d0976109448f8925188216ec334866b0cda038c26e8c530256180421c81a1030e05340df84970346067c0b683cd0182028403089190c9f107c08744578fa6249c4948cb512450b4e3e584bb084a241c36786d10f9a1f443e284c7188219a4335866d0f9e1f4c2ea855b0caa168c35585890b7617342e585b10b6a31dc2e482d3059a148c283854908ae193c27183930cf6150a483c8fb1242241c65a89089243054417b8920996b310462a88f4924304a4285861f124132ce09382fd0c3d240602080b69067310447c412b98a623d4095832d1066240448685c38696170a658c2ef02dd2c8e17f8b22995f02541184cad963a19a2655c41307f12bde2c58af69953147c2cd4ca788663102652c4af09a9328e2f18c408c63155404f82308ba3117c22e83470ba11256318862909f61ad424a4ca18b4616d264fc4330b3d327624983da9937032c0784c998196068a48ec559001607d23e5cc990f9611fc48e4c9988f211d43e6409780ce025a64bc1870349321e64381a2992b13c42ce4c4f989e135a649c6a70bea135a648c091016d0bc617885b4991f0e1c1fa449189220f6a1cfc6550ca60e7a646c3b9092d1a8e351843a991716bc5ee4c898a7e31a2625c41318950e8e035853f074510b6147842c88b7116c2368180990f114c1f94c858a7616c21ebc0a707ad1a5e0a882f70d2d2bde17e85b48c4f105457b412b897204ac2c7843a8bb7176c3134c83802e0502640c5bb0b9d2c6e2c18b1a98ff0bf40b784550b690f5e25f84dd0ca2067c24983d698fb00fc05b4889962a16344444c7b8b520a242164b1d81c6175424ac4951639170e0ca8287069a0c8c18f85c30509318e2dd85a30b9531761c985b0862b1acc18a8af898a306540db4c4789e2166a622c09b16591abe35983150b3d173e1a086af0b9d310e2df8c3d8b461732580c583188d2be617b8c6295ef0e1c1fb43e587820f92359c15105ee05c2333c5a308dd05960b286668d5f1adc27d81a88d5b05340c381a28d5712bc2c48c4118aa10da354c4b509ae061c33480e303451a962ec84d68d47314c33584d68d3b057401146918b461a3e2dd85cc8a1711e42c484b90876142c62984550d590e7e1cf85b08a43011c29081e6873f11441cf468d850e0b82344c33908dd025e17980968d0f160c2e44683807200f4220405780ae11c233ec583023e111233ac0450889199e0af80228ccb0bcc580461f898e187a331c4c718a1196e23e867c89530cfc25444db899e196a0ebc51503ad13362638686852307341484283840a2be2140c1cd0501069e26681a684ff131c26d41c7838e0a0a112c1c704fd07a60e181e883db070c0f641c5838a0892111c1c504450db61b0836c86df0d841b741d5838207521f9c4c907e510ee212843a886f109421b44d9898e13622e6c4cb0b99068e26681a2835313340d445cb8996172a0ecc1c103b1074e0e081d28ba71a742e945e98d3a17a2306c6ab0c19198635586828afb1a942be44578d4a115a32ac6a50d4517ae35785ea8bbb1abc2ee46518d5e1952327c6b30ca1125e3598496811f1acc04746458c8a193a1c2c66707091906344864089c71aa4271463b8d5218ea2bec6910af91946346857c8bd71a3c2be44e38cea138a24bc663092d1776332849688af198422b43858ca20e12047c5eb011d00262ee80088baf175c00445d38ba60022573c5bf031e2b9a56ec153034b) (ReplayFast.packedGroup 6 0x316268889111420cfc40c4031838208dc014c1d703a6075401480310a12144c2878acb144a29545688ac9087a00f2025c0fb01c1009e013804b018905a666b8890818b133c268826104ea03840628a3c81db14a40f440eb89a2247a064c4cf09a220e44a980cb0f01012e013804b1451022e028852703d1012e12d8a71012a08dc26784d10116033453f80c914d614a40758a3d01c20394073804b04dd03ae028826f01da15cc53b40c9819a29fc2678ccb147a030c44b80c90ed1022e0758ccb147a04b412d80c30ed2022c2bc412d899e02c2075c25b046e133c26880eb147a038407c8a5881d729ac53c8a7101861502058c551016103261f780c8819b133c2a8852b0ad5032653b808b82122962013c0271141021e18182e8804f009c12e808714ba1194233846908b2032419f83571461021e013825d14ba224425084a3010e0d5c1914087946e134415b8319050e28e451985c711da20ac1a088b280e3061c25a819e804f009c13b8262804f297425184a104be009c038808b019a021c1938aa1062622ea066c4d1104e133c46b81010eea032c52180910731022e12f8071155a009c52e84cf09a2033404582b7010e2ac408085c710561de406588da8117133c25184a1064e2a84189808b11721db408480b5154e100c45b408794322ab42348459056a0adc1578a5115622a8c0c085c7010d033612f807114ba133c2688a4301f20382043c1690f7901c652e84cf010e033407581c302f201c40c781a90b4612a4096876d021202d407c88b71492100c45c412d8946128409641a9835209ac0e287768353133c46c407182f2070c267815306820c840d4860501c61964334836100e223621b0c32104d702d43bb4071838a1dbc03884b10772135422483f2838b042407c8a490806233a0bcc4cf11ba1dec08480b501f205e446941c3899e1344411875b021202d407c81791041063e267876b115a042405a80f9115605e62018a4881d703340438a5d098a134447388270eea042405a80f9119a29345058a4907920f4c0c388e30b4603ac458834115ba180c2ee85bb11c903ae268882711ce128c25084a9025a22ea066c087004e0324066817901d612a42d188e281d7063c19f81a701c619a426784a90b4603ac46c4179831e133c47388dd081205e433480e30622069a0bcc8e704fe11f447540dd88ea3292066c4cf0946128424c8459019a239c46e88c108120c9c1928287056a0adc19c88b50bf6054c06e88e0819b128c25080cd11760c9c14388b102a6320447240cd894612840668339064a2242066c4cf0946128406684550b4e06a4071866901d622e4456812d850e0c9a075c44b081209fa066c4cf019a22e420488bf096616ec26584d8819b133c25184a1093211641938287056a0adc2fd80cd11b622cc46f840902a6037623a8ca50bc606a2066c5bb08de113423a85cf115d03262688818810f29740438101018b1da4061c4cf09a2206406588968117133c268881f019622e2043c027011608dc267808701ce188c135854709be152c2a78625159e18546308a8b016314d42b54087804e022c11b876901d628942a581c504861884136402794ba28ac0138087142e02c452080eb153a11a422c8309037a06041608a9f0b8e1de2058ca9d099e119c23484d108b203e404880dd00b22a041848a9303020b0415a8a9f15220b9c2e382cf1165021e01381db046e133c268810102f205dc04380b101860e6452040c3899e134406480c30eb603343b840c3899e134406180c5104503265278237099e134424c8459025a01fc02580551502070c3b480ed15320f7c54b844104da0d8401986250192174c09188d4825b293c26784d108b20e2c1d2875b0d7e1dc435e8773019e048c09685db04d50e96076841b1531021e08080b9074e00540438a4100fe0e9454c80ed00e10e962688a4f093211641d283a9152e110454d836100662094064875b0d7a09cc3b980cf0bd1209654984cf08ce11a426888dd11b2208c46b85af06422a7c45683570dcb0adc17240c981960324372882504da17a609185da804f23440138a4e8733014c06e4071899e1dd43b884030edd009e11b84d1037e039c0808109016a03e450b8a991482013401382730c4a17a4038839107320df454b48d1953a133c26882c1037e2a7c08480b50b8e2a6447288db08062342515c259151e097c515425984b209745164cd789a2335a311c62304d52976513825d04be29745338a5f0a9608dc268826d0c42090c1118cd791422064636889a99ab00b40e94ccb899e134404d805901c9326e64d8ab91546084c5394c9b99362aa410b8a709937083c10e8a7897330b1421e82c280bb017402c83f6874b0e941be46238c4607122a0c0510a4e09be137854103d12bf657e8b9905522ff257ec29f053a2e4a292c12705f2187a14ac57f05290e9e01b80f70a490dfe2b4838d07e90de626183bd08260de41f1403d874e146401e837e914b101464d40998232026401144538892114c26a85e303491eee1178235012a0992177c8a505da0bbc3dd48a58fd60bcc4524af395fa084c103821f15e52bf6665821904022bf2665cccb15e9334e006801b0285301e005801702852fd65fa8245049a301a5facbf504a630b2668c5ef0ce5333e0dc81b081eb029c07a4ccd8a3e07823fcc7f90b6d))) (q (q (ReplayFast.packedGroup 6 0x128409640cd8052134406683570732261c4bf884718da256a066c02700a20c0c0b48a61043a086c0664169804e0144181804d006103ee0288267004e09cc181802700a2099c139835b04d5021e2688987108e0d044a5405180a209dc1ad8a5e80a3021c0148027046e0a64233846900a209dc5218273154603ec557818f1552088450c805502d207c20c7c27701f62abc0138273010e290c0288029046e0a6423384690a6207cc0b4c1691456067452882b505ca09dc0e141698526187416d833706220c4c55282df154103ee13b8aa300a2009c29a81f500aa2864110856d1551014613b8aa3004e2a0c1058aa900a215b45574051810e290c54180511546009c1398029046e0a6429480fb052628ac0d48a831546119c23482b515420b9c167894a81f7186c30e861505b607b419b82cb05a20c344838aa4810f009c26784d10182038413a8aa3031e2a0c10481d4809b0d5c52d820314c100c62338469010d00b602c81f0805309dc0168027094612840c78031005228fc10181fb148a28f418182af06a2291c19180ea805300c4013802d04ee063c25184a101f60134014811706060abc1a8812d864603ac09640fb84ee00a40188027005a09dc0c781690ae603ec12c83610b8e081451240fb804e03ec26884cf01c209dc2338469056e0b9c148825d022a0d5c1ef429189a2133c07084a30942098c19380f9120e0d7a12ccabd04062a320b4c027005a09dc0c7803101f60abc18184a309420d441d34031804e00b413b818f150600c450c81ff041229c455182bd1562171c556403184ee00b45218029806205a4014418f899e13440c78a4301c2016416e81f10a620c0c5548aa30442075650c80fd14bd063e0c781d5149614c40f981f506060154522821b141d075610e821f148a283c18180ce831f133c26880e100b20b740f885310606045c07e8a65043a298208bc11707a6288a096ca1d043e2b0208bc21f04362ae207dc0fb03f6081450940fb942a084453540c986ba298a037c5490ab900b613b8319004e128c250846708d204b4192802d154a2a3c07583110606032413982e5056a075452f8a5112aa06f409487d8805b0c6409684a309420c94013846708d201bc075830304e60b9417482b5056e0754016832d019100b61af8291005a15b419d810107a503ae26880eb109203ec4a6406f8632009c0378a87040607ec55a8a75057a063a037c319025a2a54013823700de2b14149861b0c56045c0c7cac70b8e2b0a08bc29904b209cc53a82bf0566084c1088a531566063c08b83130596089212cc46708d20af415b82e5075101be013846708d201bc29a8ac303e6171c56382bd0dc904b612c8303063209641cc802708ce11a413982e505d20ad40ea812d05230a442dd83a506be12cc26784c509a20cb40648953107225540de8187084a31043ec86690252125c1f88a5685230cb44ae4259804e0c641e48273052209641efc4a309420fbc55d85c707be2af21f7c4a30942080c1b083df856e0e9e19183a684b3009c1398259155a171c558819d05822942148c2730946128414881f303e20c8c2988055056e0cec1e98aa3044228621e9c21d043e286a1d4caa5156a080c10d821d07510f2618c8027094612841ad83a706460abc13543a9831e2a1a1d3c3a509a20cb44ae883912b20c8449f43a5865a255a1ccc4a30942179218cc35106320d5c530438b957a171c55d4319804e0c6410e821b04060d5c0668a5a86c32a2c2e38a8c86772b2c2e38acc819b28440668a6486330d540e1427399360cec18c8aa303fa0854139433b993629c45398203043629ac0668a12863307ec1078211150a033450d427399362a0c0668a1884df01540fa426b94be29640fd82130422296c0c7c1f303e214c402a8a22819f01540f840cd80aa030e29881f480df0984066812d009b01340378a6b04262a22037c20703f629e2026ca7115520804541402d825a098a013c027005a01bc0618769031e01341ab80a10ade0442026c027005a01bc0c7823701861da402680a104d6043453488a10672133c26888191136225c66b80cf165e159c44887b514be09bc1a3807303e2296a135c02d01861da419c84d1037a07a640c889b165e1ed20c7c027014200b41ab806f01861da411b84cf09a2297c13986250c2a05a4072802900b204545088a5b0ade013c53441698136098a061c4cf09a2039c06180e1009901be01684cf09a209d41a980e10ed2030c51d404d86ae28ea016c027046e128c25084d102d20c8c143818f04d6179c0f4802d11ce20b459787be805b059c26784d1033a298c52981bd056a05dc0708a75143a291c01680e9009a01ba135c2990c1a335453a819d056a294a0f4c4a1094605a4191828709a220640f4889a8487206444d88a103d3223c190889c83ab126422c82b5056e17ea0e9c47b195907160fa801909fd06a60ce8a5081db16ec280404f809e03b2025c53503e900c626784d103a500a626784d100a60392013c237004e00c414c826d038208dc312860f005100c6232846708d211640d481c50062096c1aa8a3080630a6401381c50062182c12181a9046e133c268835514662a542b88ac50526012c52341d381ee03820e2c1a9154a070e1ab8a5e8353128c2508339018a0c8c143818f89a205e644788190682228207dc33b12b9) (ReplayFast.packedGroup 6 0x3344079417f865a24ea04cc18302fe014c01c80988dcb264c17a88a88d670b041ee45538d66154a221c4870885012624280488cf723e447888fb0cf620ba14ec29d17fe0a8c61b429d85360a7460243c5988a154429a8b2d0ad60f1428446cf890e130c65f85fc871f0fd41fc838f01b51afe596801503e91af65f98c03040e2fa2359c24504a609445b045538aa6093412b8b4a8aa72fec1258b4c845f154c11744b18962103c26c46af899212c4646411982320502355c30711151a0e5cd82ab172519ee19088fe8cb30b2463384448c5f053465946118c220b1a315c26f030518a625a84d6846b0b8427885a904690f4e0cb83d2885b16a421644a988fa12a21c5c4890715027e2aa809e8c4b0bdc58043a389020e8a171c2f705c50e7e240839e8197032c4b8454f8136153a311c57307cd18761ad835d17e5186e50486d1139d185e03382f302e118561ef85788c2332a416143d3851a0f4a232c1cf08c9183e03a8c588a4f106c2bc43bd877a32aa1bcc429099e0ef4209837f06f10dee1bd844086f30de4293460d8772032c643460b8f3610244f6438d871a136a08ec28d0239181625a8c4f00e111c61c6847088af115c62046038a7e0bec2db45eb829a0bf46244093812602f21ecc19d07b117a62fd8447090a0df212ac25517a512362d181c30b6e123464941c38b4631c2099c1330385179e244813b009102160c381270109013e102804e8bcb073c0e6831e8bc7047c30f4115883a04522edc27904c9174e01f81428b9f173c35345d18d6a19542d845cf8bea12e22dcc59718f516ce259862e8b5b09d41af41a388ee068a2bec421075915762408c88851705340a987f68387065c14541118082025412e81c280e701cc21381108aaf0cb43ec454f80b2036a024c3770d0632ec6618048897311f429841c1897207022a5c28d084d045605a81148a830dcc1f145318966135a295c4b308fa20ca187c441061e17ea245c52b124626b21c4c5ab07110f2613c848a870f0e1c20b83c88a570a64491858d13f914a62028c4c8a4f316c25541df86ce077a28ac4e51929144e1548c048a1f13ac27e859c885713cc27e85ad085514261fe856f07ed125617482e10b520a5a245c07916290f7602281e485af12541a082d68123024406d405b83e207cc02d8380846b07d402d82e4813f027c11a43d987b2122c1ee41d982360c8a0e0c477120500d601a851506de07dc30881c10662076227bc45d08be0b9226fc4e709ee1672265c05300f513162d285a3116912f627384f70b35097e28f825f0a0912de2bf8468895311dc24089e68797162c1e544a38806150a06bc0d70225128611483248933147c0f2433f93020cfc4ab449185ee169432a86290b3e0b5c2c1827d058d11662d184588893076c13244378892308a054c55701520f6a1e5c47d09ae19b432a860118fd0bc62d282f08753156c62984bd08ee162421b83cb075111a628f859c87970f2c2e44467829a0cda232c1c9058511660a68ae6889b1234248444b97f608f460e4449984216bc612442b86ce10ac2384427815a02cc01143f3890e04d430b43f18ae630ca145c28b07a50fbe5b1843516690f7e27384ef0a890f4e0aa811c80bf056402f43c987660eb428c80068753109425b85dc874f16cc22585b88717056403a817c838b072c0e24361896a32b219dc1510d9d0cde2418b22864f120c357431589060c5218cc52f10190c4e23a86aa85cf120c57c42df89061aca16dc4270af90b4621385ea859f055c6674291807607aa141c09b0459075e18185d0838307040eb426b82ae09aa139c2c1124109ae0dc863884470b24161857f0b3507fe184835e81931084064408795e6021c1418bed04222c0a0f6c455034907563dd826081d703ac201840b0e7503ae39f84070e7103261b2836700f2031624483ac810f2bcc58b8bf903fe3042026c6370bb231ba018c027009a00c44434051830e03b2018c03100a90136018804d00a20d6c52c81d514bd0136043830300620d6c0264087806209ca02ac055048a021a02ac05514e1021e1298aac80ab093453e40318192088c19c826b006201540f68a6c80ab08f41208a7c8063032425184a104460ce419280c5004e03ac181803108ce11a4172826b05220adc16f855909ca07d400a8055010e0b3c1c5827b016e0b4411082da85bf010401d82cf05a20b6c110823f145d0b6e11f8a0c85a308fc51a42cf942e2a6c1108a9281930d5406442938e3a1c8427f42918a62146c48e408789a2021c423898707320cfc4ad422386ba0d540138a6314ce09ac1118257144e025402081c3838608c2135c02709a220bc47f867b067e0e644794267856a0c8a12cc22d045e00340e1422394ce094c52c41ed847a094c54e41d584222842026c04d14bd070e273855883530254116418f8a3614120b4c54f044504b600a823081f7146c066c03b0ab1013652c81fb0426296c0268a6480a301440668a71042a2862066c21b041e284a028caa314e6084450d404d8a6200a602a81f8804f0334014802700a203ec0b4812d009900a6013802900a203ec066816904ce021c1d44169825a128c25084d10932116415782bd057617ec1a8832301d62a1c5638a53040a081c50e8ac1007a2afc21a884112aa25ec6368974825b07cc0f8853100aa045c15783510946)) (q (ReplayFast.packedGroup 6 0xae415f85ad0f9902a61b284f9003a11142fc849f133e08c415885ac806b1c6c2428349032a11f4268871506ca004c00e81bb0e8a00d41c88cbd088202e4256899f09ae0adc335866d0ca219542cf87350d8a1cbc20480a90df610c613b82648723047c215814b0866187c17f86f2806b1214218839108fa0d94009801d087e11142fc80b9093a12b44cf826709ae0ac4335866d0ca219542cf87350d8a1cbc29480a716d62d3c17f80348ee30d9400980210282143c222473d8e961c6c369873d03761db43a2872c8edb1c6c23e84ae8e7b11f42b084af0e5b10cc39846d98e361b7c23e81bb188219b432a87450db104ae19a812a8db31b6463b86cc895f04a4257467d8b3e19f40b746db8e7a1cb434b86da8d8f0a1c18186108d831b1c36041a7830e069a3b5c00317a51d4610e821715e91d2e371870e8e8b007400c873781be0d32149c4f909fa13cc27582928dc713e427e84f309d60cb414945438e9616243a8452b8ea21cdc3a786e30e8a1d2c2d282f70806162429540dd8a8603743a046c78d8e1b3239fc41f016a0f9a37ac41b0a6d1b1e03480670de90fce20386c6853b0a741f982a705391ce624384408c1b11f43064591890e164234dc4f3003207d211ec23d0e7102ee08480ba8d270ca449d468b8d161ed403488928d17019c03587da8c2f0d2419c861712ba255c4ac82d712b5185e30983390c2e192e19689868c5704f450f46178c2e0cb44c14617896a16fc61e85d90cfd184e196897e8b2b0cb44ac41e3987e078a0e1c53f03850e2e17a838a8b2707f46144591827a1112202c2870d1a0b942d5862a8193101406444a1860612820f3ccc303cd007e2bf801e8af72ee410b8b9c89e313c46138c1303f63002278c4f117ee080c5f544f183fa083c607440195da033c5da439b8d162f5214bc4f10b560a5c1724213982a084c606438f88fe054430b437989860de20fbc1f3005a07c4279800b0769055620a8c8e808f333402381ea8217042c20384008217244c201890e82070e3c0704089890e17e2015c0cb108900161068bb48007090411e8237173e040c1c8839b1786000c5e08683008209345de808903d60aec5c34003847a2e7c081839107362f0c2868593179608dc3418041031e093415385c70ab207ac5e38bbd09ca16bc0448b87056a2efc2bd85910d261a6c309808d03ee00145d8810b06da000c015815515d20b2c014410b87362f0c11b8683049a2ef41e383cf02162f12044c18f178e00cc0444593846e147c2ac80410d050e6e11e8b9f035708dc6334103847a2e7c11b8103178e063c341410382062ba411e8b9f046e319c5e1839b0356011413981eb17960aec5e082210b5e231a0d5c10315d208f45cf823718ce2f0c1cd802b0e7e2e1c341808998ce2f0c286804104be07ac5e58299086a06ac32580890b8e16542c985af0af62f041578bbe8207040c39fc24d1779040e11e8b9f046e00ec34181030e7d1d6e00a80b68e7f01fc05b46838d062cf41208b488e732e7c1208bac847b094c11e8bc88d672f946458be28d07095c11f8bc88ccf08dc05d450b8252142a312c1510c49011e0238cc681530ee405446638032007406f45cd88ee16242d185cc8caf327c33f4647825210e2306c589095d17b613a84c183760d7a1e5c4c1024e0f2a064c0a7019217b44524049827e01222f3c4bb0252067a294c4bf014e14a22bec51f063e0adc08345418a3e1aca0e7c1cf03960b8229bc4c30a81144e0538c9d0cc5136632384d689430a1c1a3868d063e0b14244c22706bd03a6074816c80af056402b446f830a25fa20bc683055a144a1f9c2ab17f90f96150829c8793046c34c8347052d0ece011813109410e1e23f846e8133117404c42d788fa199a03ac15900ea315a0b7c15105ee05ba0efc4030a861abc334419d833a2e941298bdc833b0b5c5c6819d168201040ef42d7808a077e2ac84e717ba090412b8bc1195e2d020e3c1c7171a0a9c5c741c7854a0ab45ef410b821602ea03fc015001a01fa0bec17d17122e0c0fd8b8482fb05f40ce8b3882fb067459f81fb167501ee00a800d00f505562bd81c6828f12240ef802300ea0eb208ac303050e1a34172853705b9032632b80e3030e1832057c0790912130c1b98cbd083a179c1d6813503be02bc1f2405f8b4e0b5a00fc2b90d3100461e183fc800f06f400380c9002205640aa8427079100460de807904ea12240be8011016601141324011837a222c184807904ea0454244817d00be051c00d8017070e2ca41a8815d01c9001e02f81bd00f209d408a848909da004400f800707e60c241d9814702f90ece03c848907650fce03c848918ae0ece236857c80bf09d402f83a7839a0724130405f8192017a1c5c47d0ff1017e02f84d900f206f41f98739084e0e2c09e811f0142035c23e860481af1c744bf405f89b201e40de827507e61ce421380d709120e2c09e80b3015a077c0ac888b060e10a408a805f074e210c41f840310790e9e03c815911160bac2448421076614ec421884708fa12cc26a866d0caa16dc1d3858b1989035e20b80d68e772144199887c89b301e40de83f30e721cec2134071896a01c426e866b09b11cee0de838b027a035649c83331305017e26880d500b6017a39cc1bd07911c7619989368d2b11f43544183837a01e434a40f38962) (q (ReplayFast.packedGroup 6 0x2eca231c7df08c625ea230c46308c2215a231c6d1108111863378b2e88bb06a42a9403d8ac200f21c6c5690719112e23f84d884ab0da412a444786ce0da41fa8012880b1014223823b049a2fc2223cbfb04822fba202c24504a6112a1fbc3f716b209345b443f784ae092c6154233812a08ca1eec7cb0ab1042e085891b122a102c488425586ce0954009433f867e210a1e4c3c9040e081456f43c995aa087c5a9439b95b22d441068b5e87070e0c11d824d04962d5a12ac41907ed06c60d88095035d091e0018bdc8363000c11c81b117a508e60018bc8836308e45d641af835e06c45d68247169106be5d08255167d02761168283013a06ba19ec15b0302117417241e783ce17e2167c92d067a24aa154c6370cfe1ffa153c52d0a890a860a68524852f118c23082e48403139462341e583ca15ec5da41e583ca2f6c0fe8baa83cb08041058ba4838f075c0c9c15b0809038609e817a80a7014c07080df03260b3c03d401f853e007c14b81c7001e0a5200fc29f0792007c27483dd03c90a7e14f829b05520a8c1538ba30a822f5a14fcbd507360a7c1508b8d0a822f7a154cbd5054a2e2a14bc1c709320a5c5d282a917190a5e15182a5170507960f282ab054e2e920f2cbdf05462eba0aec4e903c900f60ae8163036a00f414b82dc8867223c448833d114101de0de807702f505660ac860e8423084410a821b17f108466148211180510b6196889088470cb445d4391868e085e18381bd005d027e39f80b5083e085c13184e1013e0e4220bc33312b5099e3008267023e05ba08dc14502360b1220ac09b01bd047609881650239104e2cc85fa861f11cc1878319863214bc23a8479101d1036648800b19710fce0058c8287df02d41f442f188fa162c2e782f087cb146428b85f8879f11f423a89fe877306f40ad86aa876b02542a943b1896a133426b847b13d107b60f6868e860b0c140c0408b840e022a1d6c5350d7d03f607e84ca8723130c1f443838706095c1208b5487072d8411f8c1c86f719543008916869f2d9c5b483cf16c90a761f2829c81b7105c15282a3054e2e5203fc07f0c620fe40aa805301360a0c041826b01b501fe6228b2d0c62189c03f411b8236050a00ec3ef16b900661b3801306d21c6438d8721069e0ffc391837b0ac60ff4060847d0966135433985ef08321b0c20a871108261c4c00c832d081a1c3c034826b0da50066009834f08320da41b3801d0032036c284437b896611f44058c62857f11f415f434f8e46004c1b3836907ea158c38c871b08fa1c8415fc5310573176463142b188fe0534354429388fa1232142c475095d05be241816e84ff11e4323427185ba13bc142426782a212420f7c1cf03dd093e24086028493120c57b405f82a6017a10bc0b50bb5084e23f8b2a81e7103c079420382521fba0fdc5c1085906ce30b834e836309241278b3881ff130c1bd40f781ee03fc585821d04362c0a07fc0f715fe303410f8c1481ef03dc07f8205040e2c7a07fc0f71626083461440f78406082c1048b1681d703dc07586bd0406082c5fc40f781ee084c1078217182103de5f48be7043a2fb2075c1fb0402164a06ec4d10956118c0d84097839a003400e809b076901f614181b3032608b201ec163092900d605a841f0e7e15e401e810e805f09ec1af4021861213e427e84f309d60d1c0e2868c80271c6c009874b030e00bc010874d0e6606143a7402f805e0a4c1998702805f0d1c2798019050e0c0c0fa82e080431c24190872280271c6437586e3002609ac38740138dc61c3c01a871b08fa1c5400e80190692025c0dd8013005e09fc334866d0c02037c1a68c5100421b6c0a5807d0a861c6a03ec38308fa13242d1865f084a1c5a017c40907e5008600980970e361b643b6872c8027025c0dd801d00321cdc04b835d012e06ec1a48195006a134438d8365003a006406f8c5108be1dc406e80130bf211042c183910da5004e009801900fa0d9401084c3133e03ac211802f01ee09c4158844481ef006427981f909e21b0206ec0b9093a267c13382b7088902e62fc82c1088102a615a82b7088d025e1a4801d0032328c06f80350032004c1a4808109d613cc2a280970ac207e431c814b06ca09ec1af82eb01521cfc2ac80870dee0b4c36640a98e3611f438a80eb0a5603742d1866d0caa16dc378853f0e21025e0ca863908be15841a4836509f2008400e80b90ee100d638d87150e960d2401a8583012e06ec31c845f01ee02a415c40f7869206ec651863908be03fc29d847d06ca0d9c210827b075a0d7c07b82eb0c46150c2d185b70d4e17d425187410b121d0a07fc36506ce0eac07f83b0857312143b84097857200d42c1874b0e3611f438a83650e8a025c242843f088a17e408f84ad057e1354335866d0ca2195430084330cfa1cd439783b9014e32d2219c47d02de1b1215fc40908061b2204bc0350e361c5404b84090f0e162436540978e961d1415c80350e3618dc3368601012e1e1c34b86c4812f18dc3368601096a1d1438d82bf0e62025c37b42bf8b121a5c39a42b9806a1c6c23e87150d760ae436f85890dc10ae62048583087e1b8436e84b30772128c053866b0b8e242201ac74b0e7a12143b886d3090a0d240ca836509f2008400e80350ac2328c33180b9815202e4220849f133e08c413885ac8173) (ReplayFast.packedGroup 6 0x14ec21f87dd066a1f040cd82b301820d6c65142b3814e103c23e806500e203c20cdc3490bca06541af80f701d601ec0ed80fd81fa150a019c4b90cda1954335855b08fa12d426383130b1218342d885c90066066c0b1850307521a14632836d0a7e1ed207fc7e302c212043e986d3097219b432a8349037611e407f82eb0346002207fc63908be0d241af8ca3090200b42f2819518f2034407f813f0f6a0df415e82b302fa02cc3e6437d86ee11141be804302f9058e19a84b90cda1954335855b08fa12d426385890c1a17242d8819b075201ba0b0c1630606155c1968161070f09dc1c4416192ba0bac23f89590a16002431b866d0c02195425a82d70b4610cc2db837b0a7610a423f84d1127e0e1c4a782df092a058424280610376016c106449580e20b7a1c4c33511e50e1e4ac8891092a24fa0b1c1630aae18dc3368601070e0cb41c48433071e24fa1c3c32d070d0e261c489bd04ce278a1c4c2d712b10e1e30b84790f01058e2ab834b08f21704196816281eb103c07a41638c6e19b430086550cd6314c1a581cf02c60b2c23f84d1034212d400c870d0e162564448895d0abe23d42d182ff02d60e1c4a780090b6a16dc08f8343090a10a42c185870b0a14f431f8389058e0dd433b82890a8e13fa2e0c32d0f0111e60dd802e833b0d740ce43c9866a23ea13cc3350f81081619a8886809f0814027408b840e022a00fc299003d027e13c809e87370f241cd41f1962611e45ac41618f0216b43bf402d805a07c40b08c508b7b0cac4ad45b980062f821cac425025209fc32f839502d916b63528c6e880f04a43d8438b8bee26da06fc88310de217c20385a50a7e0e2a02cc2d71089004e00980df00b20262203c86f080e21e204ec237013902660e7809905d1027604e80028b5726e42fb88648b532e5c61784351869167e2108ab68b2704fc1bbc48506ed163e27b85f886eb12141ba457b95d62f4410c8ba0800b2bb40028bda8ad3000c578406b80d6232a096c4e509ce04b40fa456780161d6a2b2c237046114d604a825d1201022e30c808a83c307840f584e70f950d4e1a9823c80d31dbc46180690f6d102634585350ea902064b38785081225aa00ac015001a02022a1c69d036d013e30c804e8a6f154412dc25b195d14d63c1806d0ed1076605280ab0f3504660a0811903b114be14881eb008a05ea248cccd092207aa260c34b098112c60dd8560828f12c40a3446f830e11bc4a3452b860e06f413a8525868e0d7a28cc6170bd914361a485ec8a0316ec2de89e289fb0bec44444f98b1620d20bfc17f125913ce29f89d481b3004c06c825489e30bc44ad44eb81820192270c5fd06f9136617887a680e701cc089406b80d201ac3df406f8a0601ba0c4c309031112de15b84b684ff12ec13f44b1890e12c2241c4830cf9067611b819c822b0d1c08a44cf8b8216e2238c54501d50f961468140860b056c18243d3866624aa07fc13f01fd04d609a83d2854f0f9415341478836051c29b43c1899e16ac2384147878232f41b9841b026a051a1b4c815165e22021b3ca05139221ec2fb8a0283270d9c1b481928993004c20c844687df107c1f744bf935e0ccc50344a586661292258c13b01fd12964c685f7135d124e199883486ef0ddc22244918a4219d21bac3750889017e13e805e891b04242bc42ad855a0b120e2c2870be20b8427b829704560e040e241398272076c16144618bee251a1edc32d10c50f5e2fb87d6879f15942b385de870b32b449f42d382960b4a156cb1b058508365d98bd1041a2baa095c42d11c900d6097858e801300d40048491099101c610f8c68806b1324004803512d225d4246830702b60e443c380a7081e12c4038866d023e19541c2812b06660ab41528a01079e32844ff412b825626a21c2c347050e1b1c1b7c5a905c90be61058b3a83ef0e141304189827201da0a4c1b906960c1c01740f385f20522032c0a701e5018e0df835e80131f7c4ba800908c213240fb894480131f7c01a84c908c212044b4856103761e1c053834d018212fc252840f096211fc33586730ca217bc078806500d2018c09587470e9226a4093843b07ae124c0c4818b07b60024286864506dd12962648461090227f419989a68903058c1a68349022911863ef848112ea11844bd4481890221042648347050e0c0c4ba814d12ee226411a82ff0bc61b1a191c4a5094e0c8a264c4c912f113560dd8275095d13261968954838f0c241a381c6895f0d2c181835e895b185c1af4035878e00d44ba44a385fe328224ac151066d00d601a832d12f100d601a8954891b25144bb832112f510c615282ad1941064e1fe8012806b00d41358841091a0c1c1a381cf02b6120414381d70d1a0a5c18f82e503260e641c085a9037a1b1c010811f0f0e25dc23e86050142029447b822b09fe0774218448d92f609ac2468840892309ac420448d896a061c33785010b7625e201ac03512a9118e3358628806b118c1a3803502c60d3408a848082570ccc49a403588c61f7c4b4848112f621041a383030c6e19a407186ad029a17544bb897918c6158c4bc80c1030e038c1de896f19321e1c13d802f006a04aa240c9291269118e4aa8463128911e603d817288c71f7c23181f78692179431b866d0c0219544bb82e705be22641c7821f041a1e1c0dd827b03ee))))) (q (q (q (ReplayFast.packedGroup 6 0x11d421284b5098e16243068c63062616ec2d881230a46141c24b81630a9a1a0404684e3044a0b42017c95b04f6310433686550cd21754071818708ea055c18481bd005e0ce463981a503da26f422a89e3077216244eb85b10a7e23020abcc410cd6314c0ab85bb0a0223d44004157988219ac6298669030e11d421284b5098e125c0c58313075223d419a836b0ff61cfc0ab418b8cda18043358c5309ba19a407181870ffe04a40a686ad0bce09fc0b680c101420f34030864f13b105fe19c8b2f0fb105c6009876110d2004c433827b08ea0ccc42688650b12168c14287a9061206f4344835e824b0494636864a82d308040fa4161866624b201ec03d1331055e48688f50f8d053e00988348293004c423412580260486196884681ff101c3d8885d11020bdc4fd40f3829a0e52068c0130eb902760098844813310c421d403383ee0992009c0f3013a004c019826b01fe0344009803304d6026207fc03304d62564079c013013a12d419683291362264432d89b4813b00cc079826b12ba00cc13580130372055c184862b001203cc25a8959013a256c2d18c410cd2175416b85bb18c61c2c38680d8813b3104335855b13760b5c2dd85890b920ce404e835f04ee2412079c03303720c24196832b11fa09dc25640d1933626f417889e4813302642788999059e0b5a04cc9bb06662622035c93d130e0bc44a6406593c20ccc4cb404d8a8219240228cc8807b04bc19485390b1a2782009c033029206e41a58307007a06e42f084a702ae0d2c1ea81b5060e12bc2b88577088e004c04c837f05b900ce026806501a218dc33686010066049c079889e806700cc49d404d80ca01343c6406586660194019893c80cb0ccc07f812101a218dc33686010cd6314c019893911ea002409286370cd2175463182d70b461bfc37e80190e0216ec0ca830d0cda1954335855b08fe068425a82cb069a0d0c060863d0c8618ec3308621066a0194498837900d624ca032c6370ce617bc053840f00ca03c4033826c824b24ac1c7888c82430ccc02680330ef903fe07f832912b60ccc07fc033127600cc196892c81b3133433686550cd6156c23e84b5062616240d185b10b92058c16685230a0e152434282db0ced013601981bb01a2013406c83490c72052c3e182eb005d036631b866d0c0211fc19d832901b224fa026c03301a203640dd804d06920c2c017404d809a24f206cc4b101b20ca420b40d9896205fa068c0d100661f52026c92b009a24b2068c3330fc902a6222836b07b1027e39f8373013d0296144836e806700cc052408f89ce07740ea4033811e09dc01984b501520d24240802d0fca11fc4c1867f0cda1954300889f0146252a054c0a9011e00cc3f282771306256c2d186370cda180432a86690baa11fc25a84c7031a16fc2e5878d113e158c19b82ff0abe113c2db8963092e14ec29383b712da05540ef89728153023c13b8279011e135401980d91305023e04780a58066261a047c03311fa029418182eb006612d405487e5130619fc336860101a21e34047838f113d023e25a88b30abe09a4033816b137e023c08f8129138632f400440d1896a19fc33686010caa11fc0dd827b01a218e4169800881531f9423f80a901b3252c25a865b12b502a625a89e10b5a273a052c03311fa03642e18033014a02a43f2819d05fe0bdc45940a581b20d24019835f0376260c3f2878d014a227c17f826900ce07c206cc03311fa00cc2de40a98066260a047c4d319a203d2035c06b0b9201bc2d8406b8b0e16141e7404f98ce02a2019c033009e09dc31b866b18a601ac47a80090cda180413d8161090212d4047865705be05bc2c18409023e0ddc1ba855906b20b22047c27701b101ae019804f04ee01ac10286370cda180413d80fe80d70acc0b0404f82c20d24240802d006611fc25a819b097219ac336865118a6195430088f50012013c0478279129a0b9c16f80a30a7601843bd806b05c6121446984830f8a103c053836b189a2372047c66d0c0219541a48481005a023c45080a385be0184173853b092a03dc1ad820c811f0cd4485404f833600cc25c866b18a623d4004866d0c02195433485d50c5a0584240847f069217940ca84b50b46318c0b8823704f2023c0a8865705ee0b9c16f816f0b06102408f801905c60ddc2428625133e127c13e82290cca0b642a18769112a013c275408f897219a42ea8c6305ae19ac62988f5001219b41a4847f0c02195418681a10efe0d0c44787050e0e05ac31e864105fe0dec19b81250242144465089410296053c0b48583087e31442eb89430182062c1dd80a3011d05c60cd8033097219ac62988f5001219b430086550ca205841a48481005a11fc25a80d101b2195c17382df02de160c29d80610812047c171837706ea12142ac84830f8a2bcc1b588970ed214a444a40d9866a23c2068c5a30692120401685e5032a06ec06c84790c72328c63c82eb08be052c068813f0b6e32840b887cd0a76160c03082af010e111444380430aa5066e0b0803308fe14c43368601079209e40cd82b38902252213cc3490bca06ec06c8c79016611220cdc89d01ff0e3c3c54033806609dc13c40338fce1f8c23e816109021b4c3e98349005a16ec25c86690cda19cc2ea86550bde172c07f803300121f5c3da875518ee157463485830fb6) (ReplayFast.packedGroup 6 0xfe423683c3018d039e073817f12a603a4334833512b20c0c00988f304ee0d7c0df8187080625742dd86af112212d42af82ff0b3e253a079c56318c62572074c4b50551039e03789508153194408f80a8818f029427f409f802620f2037c09f12b60ccc04f806f1259027e037832d0d2501be037895b013e01bc0ab409f80de0234063813d0986121c220836b197a110c2c18013013e220443684cd082219b41cf853f105501be063809f096a039c196859501d2027c063808d0b2a133433686530caa19ac2ad86690baa039c0c3833508fa121c26184430b0604f4196844106d6059c14c83c7096a0b2c182806101e610441d183a1073e114422985b5060218cc31a863b0cc20d142dd8c6300de1722079c0c7011a04f465e832d129d039e046813d0986121c220836b197a110c2c18013065a219443084cd082219b41cf853f103d031e06380e702ae256a073c149018f027c063832d01ce256423e84b501e5039e00980e7037e0c0c0bf838706bd031e009808d065a1ea443280c710c232f421f82c1066a20c413b86f5077e0752063c013096a031a077c12f01d311f407940d98666213a04fc12512b604943c0808d013e0e22063c55f103d00f625a8512806b002401a803c811b00240a1803d805e24ec0048475018e00bc01e830d011a043c0b1806a811b0b2c49e818708ea12d426b866d0caa19ac33487010dfa023449c40c7829e00be0048475018e00bc00984b5108e032e4a58cad130d00be06380e9061200f4143834702b60294308811f068e17c401780e700260a1c19186b1001211d425a84d70a7219ac2c18c53058a10e429a836b07d6211c0c3843b12d9031e06c8187005e002423a8425096a131c26b86690cda038c32a80cb195a054c3548c99130a031c2c483130b4a31dc2d8865f0a0e0e4c1b140cb801203640c380cb007a0c3423a84b509ae19b432a866b0cd2253438289490e0e0232065c00908ea12d401784d70cd6314c0748309007a0a1c1a381d70732056c33c82e1052e0c7c1918235055a04541c086c7044e09bc08f85390c0a070428485c701962b940778b7e81b303a401e8009002612d406c847509ae19ac6298309050e0d1c11a86c7023e0704422412992820e8c44740d9802620dc42486e70dd20364422403d8252256c094803d02af31b44c3412f8b56278a094c009007a0cb423a84b501e6002401e832d059625740c38475096a135c33686550cd619a44ac870d0e16023207fc1ed12b903ce1c2895c81d3002423a802f01e6310407480ff0faa12d40048475005e004c07381bf188203a43358c5302e21f8c0c687e6824309dc1af40ff801211d401780f3188203a43f2800908ea00bc620855701d319b4300866b09ba19a407181870252053435680e90bcd03ce01e801301fe20d2032c88102d61ec201ec013024220e2017c009005e00f422b878a807b00bc01e877c805f055c13d800900ca310433686550cd200f4017830d08ea1094263812f01e606f449c81631326054c2d286a90cbe03045948475136a26842c48c5d0625058e620866d0caa19ac334818708ea0d843928727011a2642079cc410cda180407981630d2e1f520b1c7e90f920a12079c27b131e1fac09480f2825f0024032803d005e0c341658347025e085c0b182030c1a26d20b1cc410cda19543358c530cd2061c0b18c5511ea0bfc45341638dae1fb436a808c82af00240a1c03508ae260a087c9b306c2263a079c47502a61aa4060818718e6181405084b5188219ac62984390a7219b43008669084a131c4d887eb0b8a31540b685dd05aa01841e680f3021e268c20e899c825f00f449c411d816602b408e842681a3205c1b087f6813b24f41b0892a80cb00f40a78009025e004c29c858d108900f6004802f00ca0274068814302ae1e3c23a803c82af0c241a3815b014a1b1c08f860d0f19050e032878a81a30194068409d8316058c23a809d0efe3104336860108ea12d465686970eb102763d083610f2501960178009013a310433686550cd2038c0c3827b08ea055c0a18309037a01941af833915ba325c0a58455111605bc45a89d31382162429f85b082df038c56e85d503da252a0a1c157013a0024620866d0c0219ac62984b5028606343f3812911ea05bc4e9418d988219ac629847506c2252c47a87d682af002404e8c410cd21754071818704f6063418481bd00ca0d7c19c815703da2b744e7418d813a002423a84b5028626140afc3611291050e1a3814281b30b5c2dd85a308ea12d426b80d90571027613d80090026027407f8309037a01941af833902be2214009885f0b1211d44168ca718ed057e00982d7108d03fe04e80090026057c19c834701fe162414282d70f65057e04e8009002612d40a180ff0b120a143d24143801211d414381d706061a341cc829709ae19ac62982ad046a1b1c603804503ea050c0af838082c7004c0b187648317004c0df8475096a05c4629846282e30a1c1a383030d1a17c424482ac82c7004c0df875302520a1431b85830cda1284300816f0ebd048e009812282af0ce463989d082470cd433d4039807600e416440ff802603fa032c1bd038d00f61b0877e805f0494004802f02e2310433686550cd619a40c38475007a019419987290e56266c1b0808c805f04940048171005e1e02046c5a30baa)) (q (ReplayFast.packedGroup 6 0x35c1818118804b01ac08e808d00d601941ac835b06a20bac012804b004e0c0c0608845011a11f426685a30cda195430085b70a7e11f421487a5106e028e051883a818310a425a88830f66217c23e84cd0abe19b443786550c02028a025c35106b60d64032806b004a12d417584930f62215444086370abe049c336886d08961f3c21080610a76087c1d786490af5009625a808d05d603b418180a7016a0a2c23e8925099a1a54068866d0182009430f865500c2047c2da85b7021a160c29d821f009615ea076c2eb01e212d407683330faa0ac4012855f01820184592892e80d70c1c18480f3060e0c24035808b8926211a035c08b00d6252c190898281170ccc03585f7125501ae035898480cb019411b808b023b0474181817903d1047644f810f86662232032c23701160194181810f0233210c08ac46f1301043e11b808b00ca0c0c074830308fa1334336860101121e943ae838f106d022625a802301950196032808905d612d407687af0eca214c0938067089503b649c82a10fc5019606b84cd0cda180407684930ece1ec442a812700c903b607680f18fca0a8449d40ed899a19b430083330faa119c3be408b86b20d6c1a882eb06120c1c0768429090e003c0788179179e298c5d3805b176e03fc045889c81ff239c41388b10bee2392045c4c508fa1334334866d01c619542db85b501160aac0d3881a81e303c4074c84501d2260a078c0f101e71cec252897e81e311f4266866d0caa027442384f9194231dc42f409d899a19b432a84b508fa032c04e85a300d5027623e85b50b1611f404e40ed81da002423b808d09161f442da88890d3e26bc4288b1d131903be15d82bd055e267c2fd40ed811a0222061c08d11c5022650183331355003e243800f011102d630d88148163004c058847f002612d426b866d0caa02c409387c313f61154247824910b902c63d884d90f5d003e3248541093211040078295133d02262438649011211144cf813b02ba1a6201ec77d007a24c2025c0b504ba127c2f44017802203fc0538017030e0ccc07640178026004413b835f037e029c00b83f30162150402540b187e6004c13b835f037e0234058804b8186012c246826480970fcc025826505c202cc1f240c38bca15cc2b680c3088e09942a582e081631924022814102320a3424e858e802f004c008827706be06fc2f280a7011a02c400b850f0a2a137c056859d04ca147428b8109020204742bc83af01e615aa056c28f0469005e00981bf01b61f5415880c104aa12d465b866d0c0219540fd80db0bca099413080b3015a0474115801703de0dd407740b1814e02c423484b7046902c6324808d088a11cc24280f080bb15bc058805d009503fe19c8347019103ce351849b061e03c6298866d0caa180419987d501df24e44468917125d03b604e847f0fd206143f740c7866624f2053c011011a01b4011812300af0c2409e8487050e1ac418282c308260332011c08d002201b418480ed030e008c19c80a680470234008806d027a0c240768429090e09dc063835f01ce160c2cb859901d211f425c866d0caa008c2fb8c771141008e013805b01d212e433686550cd2038c23e858301de05d42158023111e253407585a31909008e25c866d0ca619542c1802708ca04cc0ed857d045208ac01184ff02b2015c29685330af20ffc094877e81df11f40c3801308b606040a58695192e03040bc80f70a7615cc2b685b107f6168c3ca8c99138d03a64a485f71309039e099813d090e110c2c882c9058e12741b281db01ce056407440ed868e0292063c309011a04f40c384b5037a060c31581ff02960ce40768c9701c619a425c853108f627aa053c4b501da261425c866901c62b744a6406d80da029c063406d814e048c07880a705d6061c00984b50b66009403680ef02f101b613b84b505d6009403082b10182061c2d9801302f201b41ad8113084225942fb894081e3029c09180a70026061c25a85b301e2018407940f1830e16cc13b802701fe03c425a8cb70cda180432a81870b6611fc046801302f201b4214810f0bee26144b280a38146121402d410f885225244a689410b4612142db805b0a7603da078c01301e103fe00984b501e70094078c17908fe0bfc179815f13a103be033878f0bee1dfa074c5e50765009623f814d004a32da073c2b509c21112064c1870b66031e1eb87e6814f004405384b90cda195423e808d06060d1c14382e10be202a409681e30b060cd444388ff09461f02054c34706060292053c08d068e0c0c1e480a5850e0b8434d85f1045608a414384cf011e0b0c162813f026e16640f7408f8be208a41cc85e503b607740b281c480df0c0c1a3828706461ac420f83ef07c6319c5cc401180220524037801102ad01be4ad8011865a004201ec0a7081e194425a806f007900460098839065a05841968011002612d4077406f8ab61944226868701510046196808d018e28840de8309030e01bc4a88959097219a407185d5066a23cc00c8277011e03fc19c815b014a12e433985ef0cd2175409e8487060a018423284290f02257420780a70192318c07889530ac603041e084ff002211ac1b882e8818f0cb400984b501de03a419a86690baa038c009830302fe073c4ac80f30fb21ab407388f3018209dc0c9835f011e06fc20c84db071a) (q (ReplayFast.packedGroup 6 0x49c1094035801e0094008801f0a5600d200fc013003e00e402589491412220417780648097004c0508099127500e600f8025006b005c01a401f801e009400981bd009a00e400f8949110223a402f89b0803f004c23e801f10aa26441b089b4803f009400f4039801e00940de804d067212d40098039003e214c02889b28073003c01281bd009a0ce40038013003e0354372804b0072206a06ac47d002624f402585bb01b2070c40d40d1836617b2067c00f004a1432064c7ad0fe617dc40940c782f204aa060c6b709f6249c42140b5865a03ca058c32d13bd0296348832d0d6e218c27d8926814320443fb881706421ec204ec0d10c5e20aa04cc2fd0c5e02c2047cafd05460a9414d8b90811702343ce408981ee030a033c02509ae0134336833904cd01360128120807b02d4440403980720bec176885a8073212c17a8852806b004c249403388c221ea007c00f113e003c060800f0066226c0128347011a02940874033801e227c007803302ce00d40df8013113500ce00780350072003c0198818807306e400987b88067003c44d888f113a008c178888c805b023c6038169058900861a08986801f003c010801312f90086007801312fe003c009802100660e92010c00f00260e9413b83a7002600d40dc80250692330401687e100421e240338019128e0c54193853b0b0603dc01c807b01f900ce00984810e390086009871c801f00d41ae800f007a03b2007c03d12fa003c01e8347004a008405280d6804300940078347006a06fc01e80ad02b6002425d8477009a009c143868d0be200843638071038a04e41728323011e047c32e8c530b42017401982c504ca17fc35085830a2e02842d88527033e14fc0c3886a809b12fc2d184fd0e3a26b201ec277001e00d40df803d00220d1c012808d014a035201ec011068e009404680a501161334336865508fa00441a38025011a02940c3803d130e168c49d82fb049e32842c1878d12c610fc04c896c807b00d4266866d0caa19ac23e8011068e009404680a5015a073c09a848702b602242d18333013a031c10d821d041e16c42e384cd0cd611f4243803d0d9e130c0bb804d15f5031e2d1847d194216dc2c1853f125e10fc2e3803c813b0afc2b183330efa168c266866d0caa19ac23e809d018e16bc2e38019090e10a401e83f1028e130c2bc8aad054d031e26686730bde19b432a847d0b6214ec29f82210af224bc07a841b1261027623e8ca10b8e30aa044c011068e009404680a5018d003e00780110231003e01a835d023200d40df800f01d1016e42283410229003e1ab808d004a133423e866d0caa0274007894d106e252c044804a801f121c2148c69001e14ec067811700b502761ab809d05ea0bec23e8837011224aa04ec4cd0cda195423e808d090e10a40128aa300b6003c41b847d01120272007cc6918ee14ec2c1800f01d501c60128347015a0294143808f055a002201ac02500e2032413b8525006a0d7c19c834b0f6a04a449386090d7210b447688e9188622fa064c0710192158400980ec819301c401a802504ee1494008835f067203fc4c080c913ba204408e887c819303241ed8187024625f207fc7970f3e1d5c3b184590f3901c603881370182009413b835f069203fa09bc071006a004c0bc80d108fe2cbc416882b0257064440e40d1802600943d180170f79032e40880c9865a1ff2059c9810682210a038c0710166004406840b3806a01c400880b301de280a059c02512ae09dc1af83390166032419682671232281a064c32d102101c6012807106920482038c025006a09dc1af833900e2032409b87f4819303244e6885908c2272a064c4b508fa0324065885c81930324095407180e20d9c1b480c9108901c62d282f502322f3423e84cd0cda19542db8071040e100209bc9c9165e216a02fc2ed053e017c4c34129903e0cb44154035806a039e00880ec806b0094094826b004a09dc1af833901ce00d4416882910560b5c413403584d609dc0738845004a09ac13b80e706be0ce401a885d10b204ae16b885e806b00941358035090e09dc21480e706be0ce417a884914c22f3402d8bb5040e0a4c42140e7804a0d7c073801f022a04ac4e789c90046263a095c5f7130504565028a09004626ca073c339004a007c073812b022a0b5c2304115939604544c8412b939a264c08ac47d0111039e0c38add01c619a42668114801f039c0074035804a00d4094c2770a4900d6135812b108a09dc095800904d600941af8339006a04a409785cd05ea023442c412f811a03fa095c08d022904a6046887c824b168c2c485d10d2100d6442803510fd048e0a683370be6069208ec459140503ce431838b13bd03be19689da818300440954025804a0304076c61312ad03464db832d139503060128010816702cc4ee8329135902ce199832d1329021e25a844a810b00240468827114617ac3dc406b8c16103c2058798804b01ac012897f06061c72012c06b12fe09dc035894700d6226c012808500d6169c0608349005a09ac18585e505d600644be8ae30012021c0dd8c7903b602cc09f817c810f00640a885e5032a1e2463a806712be0c5419384850a76160c07780870b2601ec2658542818309ac3f04085930201ae009802480cb1f9423f894b0682021449d404b830e06141e94025804a) (ReplayFast.packedGroup 6 0x3860708c3081c7038c126825315e9038e58c824515f503861298bf681bf026c05e80ae81bb03042554075842201d410c8bf280eb087c1084057846e01d2023c237008d007e11b801e802f08dc00b4025846e0092027c237009d001e003805681b308dc0b940d7846e078206ac2370259034e11b856681a308dc28240cf846e31f2066c23707b901f611b807c819708dc0d440c9846e103203fc23700fd02ee11b80ba818f08dc06640c3846e08ba060c2370c6102f611b87cc817308dc07d40b7846e063a05ac23704b102c611b8c90815f08dc14140ad846e09ca054c23703c5029611b8606814708dc18b40a1846e0a0204fc237085d027611b8558813308dc1164093846e02f203ac567016e01d404a832481171ee445882f711c5021e59f824d16910216045808d0eea0bd43c84029800e015c11982470472000c2dc8be30d660c444ed88bd0442082c2b48bbb007200a2041c085010630ca042c23b049a308a00ec01d049609345b78b71086a2cda00ec5a904ae007202dc05b0482307c60c85af1835020e1208c1a80f30d1c18185f109121a3203bc007005a015a00cc0190d3901d600c813080cf00ac033880913e627e41e58013134a029c43a406780ea01dc4f8801300cd01de4b580750056001c02b8331013e01b601c86d100da262a03ac02b1006201c01c80130fe217dc3d5406793e221cc01c86d1138500ae03780670056239437c88ed011a12d400980af105600e446481d31165019e03380070056015c046833511c9019e033827b00ea121c0de80070a5e062409e86590b32156203ac1bd000e015c0d881af00ea0c5c03b4067890e001c184849104f6015c2028553012a02f418b8043088a137c0334075800e015c0d880bd035d01ce11d843680b730cc02d8c2a80d701ac1228253186501ae605824d17f1019e0038cae805f30cc12b8b5e805706f413d802b03fe0c2403380070312156428f8c670b220a640038057005e0cd44bf402b84f606f40038057005601ac003803300ad01be003833500ad008e003802300ad01ae13d81bd000e14bc1af8067800e01c403383470352017a033c07100ce01e403784ed09ea072c238406780e2001c0358095046213bc039857300cd01ce00382310aaa15440de81130af20a0c1ef826b02aa01d40724071800e154c02b406f80f2001c082806f003601ac11885510c2901be00c871f012a017a035c05f000e0d4c02b406783e603aa032cca301ba06b4338400f82f2003c44d4063800e06a202fc261080a015a02ec49d1961016e2d78c3480b30e0c131805780ae19ec01c88f880af004c47c405180a2094c1288b4880a32ce412b8bac809b1dac11d82388097082459d4039801e0042015c29103d61934020802a806b0214061403386b20d6c016c02d048a094c5e9402d974209345d6400f807209ec007402b87060434138820d04960e6a007c00f00560c0c019402b868e001c01a86b1005600b4046402b868e0a1c14b86b1073217c4003800f11fa00e416182c5023e160c29c800900de04fc0154033800e00ca01cc347006a0c0c14386790be2001c34683c50b86153c19183fd0d62075c00788fd007206fc250835f0b06089c161811f0a7200245cc813f18be15d42bb83e9075607640358b448073001c01a8057011900d6003800f006724ec19788fc801f023419a800f00660c0c13d84c1000e029c417403380260cd40078007006600440eb86b1003e001c4438303068e075c02b868d0be20a1c35881bf075a0a0462f863104e22e6433c83fd0aea15dc1f583ab0106042c5d48bd9042a2bba019c00f00220c0c003834700ae018a016c01f009e13da015c02b076a10ba015c0930aa5009e015878a804b154c0cc840480471174202401f98ce02e200bc52103cd003e19a8007066623ba003c01712fe003c00f80170046009426a833f000e032c05880a501dd001e011800f003e135400b8025067e06f40038a21001202c421180ef09520cb42798124804b008c00f8347050e0c8c0078025015217c43468391015a017436384c90059008e011800f004a1462011c023002e02d2011c017019e008c4c08033004e02cc2308858804f16ec0608c3c8047033c00b8981019216ec00781bd000e013419c894712fa30f435a8655113615744af4017803e003c13a8025002e06ec25780cf01a1005e008801f001e005c01181bd011a12d4054803d130e11f44a58cad108d008e00f8025001e09d400b8525004600f425a847d0142019c4a54023801e007c0268339004a005c003808d007218aa00bc0110966007c0078025002e0e441a3828701521a342f8832300120c64620866b18a601742648070802f008c01a8027004a005c00f82990f5e216c23f805b0321009e0128017011a11f43d280c7106e12e433686010caa12cc2af847d0852007c013800f04ea028a01ac025002e2122011c01f001e09d40de813303fe0ce401a802300b100d6007801f037a001c2598275004a023401180e1105a1bbc376871f006a037a01cc14b108e061c0d280e30cd20ec200fc01f12fe007c38e4035803610640698072803f003c13a80250022007c2958525006a24ec4c184cd0cda180432a847d001e004c04e82fb0072168c12785b70a7603c43d8886d024e108404380610432087c1d786490c3900e60098817110a)))) (q (q (ReplayFast.packedGroup 5 0x10d45ba400596f22dec21a8b7280070004038800100ee0004003835b0066199c05d805f020200ec04a80e30126010c001806b0af20ebc1ce80110ac6231446588c7057e2322001c00100060d5c01980070cce03e40dd8bf50176145c2b681070532001400380010076017c01180c1050e0fe40258403066a21dc01089c4809702cc19a89ca8067000c2bf8001000e017c02a80e5012a012c18e831b0aca0efc019404b8002018c02f403389ce12ac261859a8007001c019800100be012c18d831d00e2025400380e500aa000c01f80cf014600ac08d84c301b9012e00080228023004403a403b81c209341228c08806f023c161801e806b334c308402991c620a405388e8803304f439c401184421d42002c02b00ce27d44f789f710e201b4402400385920062000c27b0052000c1aa835d000e199c06980010a6e001404883bc800b032c0088ca307c20012000c35d000e000411e4029800600041aa835d06b2001c2ba8577019208f4003866701820254065825b18be033c65184e7008600dc05083e303ca130c11180348033036c00f4011818201f404b809f00c9001606081cd015e026c08180190ce2002c23683f50829000e000835d00a2001a000c35506ba0d6413d85750aee0004001800703560234068804104be017427284e70051000e00381ab00c20ebc13d8227022202d406b83e700f2000c0278005011601a4055801302f22d0a002c007016a035c03c83ed0485000e03080028003001c0008227002200ec002800704ae044411382f9013100ee00380d7016a01e408881c90096095c569803b0032090a025caf1000e02d40e480c700fe00ec28f80530032012a008c1ab022202040d5825700222b6c28f80c681030f9c5908c3b18722da403f83d1010100461f38257069e2dac2e3896c8003001c0008247000e031c272826f0a3e02fc120801117c501760e4800700ae01743334011800e0904008820b0d662272008c0070482305c2d7801112f900060d581d1075e02e400080e901862c3c5848257072e2b5c12f8b110b5e171c4f440c38356090411f8b2715c20e5c12f89610b5e2cca05fc239000d02e659882411619023634180068023001c0468011093e011c18f40198ce2025c00c404b8d66009c5bb400597ba2eec025800503fa02e45d6409984ae2d1a027c04f17b9012e0258bdc809f095c5a0400597ba2eec1048af080070014001804b9776082c5f140038006095c29a804b15a500e606080c3017e026201bc037007e05ea00fc937029e24e449e8321007224aa00bc01f002d011e027804681d32c841208b0681cb0394537824d14f5039612282531555) (ReplayFast.packedGroup 4 0x3dc2a285730189001602d804b0076039c0e480070082001424e899f00ae004a002c05b0096039c00880070356001402385910bf20c7c66081bf08be037c0db40058012012c01d80010022001c0d58041013a146c01c81b9005e007429a80b10cce00840028c4b004d00be00881b90a36039c00382b502ee0c7c29a802f01aa1a32017c00707ee02140978269006600ba01cc0070082027427484e701ce00440df84810072004c02c80350ac900e628d84e5000e14d40698039004207e404440418082011400982c6807b0004003805300a1004e037801280670884019401380aa016c15b8007002606ac2c840138002016c15780e7000e0fdc143804f002600f44a5847d00260bdc3d88361102d0156003805b00020ad40d5805480b7001c197801e80ab001c00485810039008e02a802316310156120824d160900ce0198b18809b0134120823b1855014e12b824b185901465ad824d16d9013e4e5881105ee280a026cc19049a3082025c3570021010e0dd801080770d6c008403980f6036200dc01b018200e404f8197095500ce126825715b100b602f805901a202dc28f8020804708ec587402180b6093403940118002001c016802102220042010c001009a001a008c001000e00445e9824b1691004612b8086800b001411d8b8116fa)) (q (ReplayFast.packedGroup 3 0xac00384e709d2146c06a856501ee00d400a8485002d000600181110002000c0028007001a016c05b803b002200b408080090051000e000804b002200140388109000e039402f800b012a039c01880050056001c01d8003133e0c8c16180a307c62e6400d85d2801b010c002400b8096039c00f8011000a00ac003803b0006267c191829d011e01c40a2843d18d60292002c0050006001c01d8001006e01c401f80248013013404182210045001607380070096001428f84b7013a003400481950179002600380050a3e027400580e7009612dc4cf80c7015a000402d803b002206ac0df8019067a116c100812f03f2) (q (ReplayFast.packedGroup 1 0x34001805b00260c7c4cf8007001e002404e80c70152033405084bd01ee01241ef4009800a09ec073800d000200f4007803b0006016c009831f133e) (ReplayFast.packedGroup 0 0x25800504f6000401e803b01ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18417 : (runProg 6 (evenMask 217) (s18417,get4 s18417 0) p18417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 54] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h64 h78 h84 h87 h96 h118 h120 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have good : Claims4 f s18417 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5011 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z993,(R (R Z5862 u126 126) u127 127),Z993,Z993⟩,⟨Z2050,Z7447,Z2050,Z2050⟩,Z3460⟩,⟨⟨(R Z191 u84 84),(R (R Z5310 u124 124) u126 126),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1276,Z6352,Z1276,Z1276⟩,(R u43 Z2250 43),Z3810⟩,⟨⟨Z390,(R Z5440 u124 124),Z390,Z390⟩,⟨(R Z1434 u32 32),Z6800,(R Z1434 u32 32),(R Z1434 u32 32)⟩,Z2522,(R (R Z4371 u23 23) u87 87)⟩,⟨⟨Z615,(R (R (R (R Z5580 u23 23) u87 87) u112 112) u127 127),Z615,Z615⟩,⟨Z1782,Z7116,Z1782,Z1782⟩,Z2942,(R (R Z4815 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5200 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1009,Z6007,Z1009,Z1009⟩,⟨(R u120 Z2094 120),(R Z7593 u118 118),(R u120 Z2094 120),(R u120 Z2094 120)⟩,Z3545⟩,⟨⟨Z247,(R (R (R (R Z5339 u23 23) u84 84) u87 87) u127 127),Z247,Z247⟩,⟨(R u30 Z1314 30),Z6452,(R u30 Z1314 30),(R u30 Z1314 30)⟩,(R u109 Z2320 109),Z3859⟩,⟨⟨(R u14 Z460 14),(R (R Z5501 u112 112) u126 126),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R Z1514 u94 94),(R Z6844 u118 118),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u113 Z2558 113),(R (R (R Z4416 u23 23) u87 87) u126 126)⟩,⟨⟨Z724,(R Z5624 u127 127),Z724,Z724⟩,⟨Z1859,(R Z7295 u16 16),Z1859,Z1859⟩,Z2999,(R (R Z4902 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5229 u23 23) u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u30 Z1104 30),Z6120,(R u30 Z1104 30),(R u30 Z1104 30)⟩,Z2203,Z3610⟩,⟨⟨Z300,(R (R Z5372 u84 84) u127 127),Z300,Z300⟩,⟨Z1353,Z6612,Z1353,Z1353⟩,(R u45 (R u14 Z2339 14) 45),(R Z3988 u84 84)⟩,⟨⟨(R Z506 u78 78),(R (R Z5523 u23 23) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1591,(R Z6922 u16 16),Z1591,Z1591⟩,(R Z2650 u56 56),Z4628⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5679 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1925 109),(R Z7322 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u109 Z3150 109),(R (R Z4952 u23 23) u87 87)⟩⟩,⟨⟨⟨Z141,Z5259,Z141,Z141⟩,⟨(R (R Z1143 u94 94) u118 118),(R Z6256 u16 16),(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,(R u107 Z2233 107),Z3719⟩,⟨⟨(R Z350 u87 87),(R (R Z5407 u84 84) u127 127),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1407,(R Z6727 u118 118),Z1407,Z1407⟩,(R u49 Z2499 49),(R Z4116 u126 126)⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5556 u23 23) u87 87) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6978 u118 118),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R Z2760 u56 56),Z4773⟩,⟨⟨(R Z931 u84 84),(R (R Z5750 u124 124) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1984,(R (R Z7373 u16 16) u118 118),Z1984,Z1984⟩,Z3331,(R (R (R Z4974 u23 23) u87 87) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5035 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z997,(R (R (R Z5872 u124 124) u126 126) u127 127),Z997,Z997⟩,⟨Z2058,(R Z7475 u118 118),Z2058,Z2058⟩,Z3467⟩,⟨⟨(R u1 Z200 1),(R Z5319 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1284,Z6384,Z1284,Z1284⟩,(R u107 Z2277 107),Z3823⟩,⟨⟨Z394,(R Z5452 u126 126),Z394,Z394⟩,⟨(R u96 Z1451 96),Z6811,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u49 Z2526 49),(R (R Z4376 u23 23) u87 87)⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z5587,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R u107 Z1818 107),(R Z7176 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2958,(R (R (R Z4821 u23 23) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5205 u84 84) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,Z6044,Z1076,Z1076⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7647,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3553⟩,⟨⟨Z263,(R (R Z5351 u84 84) u127 127),Z263,Z263⟩,⟨(R u30 Z1324 30),Z6476,(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R u109 Z2327 109),Z3866⟩,⟨⟨(R u14 Z472 14),(R (R Z5508 u126 126) u127 127),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u30 (R u14 Z1525 14) 30),Z6869,(R u30 (R u14 Z1525 14) 30),(R u30 (R u14 Z1525 14) 30)⟩,(R u49 Z2588 49),Z4425⟩,⟨⟨(R Z749 u16 16),(R Z5641 u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1882,(R Z7301 u16 16),Z1882,Z1882⟩,(R u107 Z3041 107),Z4926⟩⟩,⟨⟨⟨Z87,(R (R (R Z5234 u23 23) u87 87) u127 127),Z87,Z87⟩,⟨Z1108,Z6148,Z1108,Z1108⟩,(R u43 Z2212 43),Z3635⟩,⟨⟨Z307,(R (R Z5388 u84 84) u126 126),Z307,Z307⟩,⟨(R Z1359 u94 94),(R Z6640 u118 118),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u45 (R u43 Z2393 43) 45),Z4020⟩,⟨⟨(R Z511 u78 78),(R (R (R Z5529 u23 23) u87 87) u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u96 Z1601 96),(R (R Z6928 u16 16) u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u49 Z2682 49),(R Z4687 u126 126)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5699 u112 112) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1946,(R (R Z7328 u16 16) u118 118),Z1946,Z1946⟩,(R Z3179 u64 64),Z4958⟩⟩,⟨⟨⟨Z159,(R Z5267 u127 127),Z159,Z159⟩,⟨Z1213,(R Z6284 u16 16),Z1213,Z1213⟩,(R u107 Z2237 107),Z3758⟩,⟨⟨Z354,(R (R (R Z5415 u84 84) u124 124) u126 126),Z354,Z354⟩,⟨Z1411,(R Z6766 u16 16),Z1411,Z1411⟩,(R u113 Z2508 113),(R (R Z4199 u23 23) u87 87)⟩,⟨⟨Z579,(R (R Z5560 u23 23) u87 87),Z579,Z579⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6997 u118 118),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u120 Z2819 120),(R (R (R Z4785 u23 23) u84 84) u87 87)⟩,⟨⟨(R Z959 u23 23),(R (R Z5814 u124 124) u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1993 u118 118),Z7401,(R Z1993 u118 118),(R Z1993 u118 118)⟩,Z3353,Z4979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5049 u112 112) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1001,(R Z5968 u16 16),Z1001,Z1001⟩,⟨Z2067,Z7507,Z2067,Z2067⟩,Z3495⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5329 u23 23) u84 84) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1301,Z6408,Z1301,Z1301⟩,(R u45 Z2309 45),Z3837⟩,⟨⟨Z403,Z5474,Z403,Z403⟩,⟨(R u30 Z1468 30),Z6816,(R u30 Z1468 30),(R u30 Z1468 30)⟩,(R u49 Z2530 49),(R (R Z4388 u23 23) u87 87)⟩,⟨⟨(R u109 Z657 109),(R Z5596 u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1837,Z7191,Z1837,Z1837⟩,Z2968,(R Z4844 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5211,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1091 u87 87),Z6070,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2155,(R Z7674 u118 118),Z2155,Z2155⟩,Z3578⟩,⟨⟨Z283,(R (R Z5358 u84 84) u112 112),Z283,Z283⟩,⟨Z1336,Z6488,Z1336,Z1336⟩,(R u45 Z2331 45),Z3880⟩,⟨⟨Z483,(R (R Z5513 u23 23) u87 87),Z483,Z483⟩,⟨(R u30 Z1537 30),(R Z6874 u118 118),(R u30 Z1537 30),(R u30 Z1537 30)⟩,(R u113 Z2605 113),Z4492⟩,⟨⟨Z773,(R (R Z5650 u124 124) u126 126),Z773,Z773⟩,⟨Z1887,(R Z7307 u16 16),Z1887,Z1887⟩,(R Z3073 u64 64),(R Z4935 u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5242 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u30 Z1112 30),Z6188,(R u30 Z1112 30),(R u30 Z1112 30)⟩,(R u43 Z2222 43),Z3649⟩,⟨⟨Z328,(R (R Z5395 u84 84) u126 126),Z328,Z328⟩,⟨Z1365,(R Z6696 u118 118),Z1365,Z1365⟩,(R u109 (R u107 Z2421 107) 109),Z4063⟩,⟨⟨(R u43 Z522 43),(R (R Z5534 u23 23) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u128 (R u96 Z1658 96) 128),Z6947,(R u128 (R u96 Z1658 96) 128),(R u128 (R u96 Z1658 96) 128)⟩,(R u113 Z2720 113),(R (R Z4732 u126 126) u127 127)⟩,⟨⟨Z883,(R (R Z5706 u124 124) u127 127),Z883,Z883⟩,⟨Z1956,(R Z7338 u16 16),Z1956,Z1956⟩,Z3320,(R Z4964 u126 126)⟩⟩,⟨⟨⟨Z164,(R Z5289 u124 124),Z164,Z164⟩,⟨(R (R (R Z1225 u23 23) u32 32) u56 56),Z6304,(R (R (R Z1225 u23 23) u32 32) u56 56),(R (R (R Z1225 u23 23) u32 32) u56 56)⟩,(R u107 Z2241 107),Z3763⟩,⟨⟨(R Z375 u16 16),(R (R Z5419 u23 23) u87 87),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1417,(R (R Z6775 u16 16) u118 118),Z1417,Z1417⟩,(R u113 Z2512 113),(R (R (R Z4260 u23 23) u84 84) u87 87)⟩,⟨⟨(R Z590 u16 16),(R (R (R Z5569 u23 23) u87 87) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1756,(R Z7032 u118 118),Z1756,Z1756⟩,(R u128 (R u120 Z2875 120) 128),(R Z4792 u84 84)⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R Z5830 u112 112) u126 126),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z2012,(R Z7419 u118 118),Z2012,Z2012⟩,Z3415,Z4994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5194 u23 23) u84 84) u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1005,Z5984,Z1005,Z1005⟩,⟨(R u120 Z2085 120),Z7568,(R u120 Z2085 120),(R u120 Z2085 120)⟩,Z3519⟩,⟨⟨(R u65 Z231 65),(R (R (R Z5334 u23 23) u84 84) u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1307,Z6428,Z1307,Z1307⟩,(R u109 Z2313 109),Z3847⟩,⟨⟨(R u65 Z437 65),(R Z5485 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1503,(R Z6825 u118 118),Z1503,Z1503⟩,(R u113 Z2551 113),(R (R (R Z4404 u23 23) u87 87) u112 112)⟩,⟨⟨(R u109 Z664 109),(R Z5606 u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1850,Z7238,Z1850,Z1850⟩,Z2992,(R Z4874 u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5224 u23 23) u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1096,Z6096,Z1096,Z1096⟩,⟨Z2177,(R Z7750 u118 118),Z2177,Z2177⟩,Z3602⟩,⟨⟨(R Z295 u78 78),(R Z5366 u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1343,Z6552,Z1343,Z1343⟩,(R u45 Z2335 45),Z3886⟩,⟨⟨Z499,(R (R (R Z5518 u23 23) u87 87) u124 124),Z499,Z499⟩,⟨Z1572,(R Z6917 u16 16),Z1572,Z1572⟩,(R u113 Z2617 113),Z4592⟩,⟨⟨(R u96 Z809 96),(R Z5660 u124 124),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨(R u45 Z1892 45),(R Z7315 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z3078 u64 64),(R (R Z4947 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5253 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1122,(R Z6236 u16 16),Z1122,Z1122⟩,(R u107 Z2227 107),Z3684⟩,⟨⟨Z335,(R (R Z5400 u84 84) u124 124),Z335,Z335⟩,⟨Z1384,Z6719,Z1384,Z1384⟩,(R (R Z2459 u16 16) u64 64),Z4076⟩,⟨⟨(R u107 Z547 107),(R (R (R Z5539 u23 23) u87 87) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u128 (R u96 Z1669 96) 128),Z6972,(R u128 (R u96 Z1669 96) 128),(R u128 (R u96 Z1669 96) 128)⟩,(R Z2755 u56 56),(R Z4750 u127 127)⟩,⟨⟨Z907,(R Z5729 u124 124),Z907,Z907⟩,⟨Z1966,(R Z7356 u16 16),Z1966,Z1966⟩,Z3324,(R (R Z4968 u23 23) u87 87)⟩⟩,⟨⟨⟨Z185,(R Z5297 u127 127),Z185,Z185⟩,⟨(R u120 Z1243 120),Z6332,(R u120 Z1243 120),(R u120 Z1243 120)⟩,(R u43 Z2246 43),Z3774⟩,⟨⟨Z381,(R (R (R Z5426 u23 23) u87 87) u112 112),Z381,Z381⟩,⟨Z1427,Z6788,Z1427,Z1427⟩,(R u113 Z2516 113),(R (R Z4306 u84 84) u126 126)⟩,⟨⟨Z608,(R (R (R Z5575 u23 23) u87 87) u126 126),Z608,Z608⟩,⟨Z1774,Z7100,Z1774,Z1774⟩,(R u120 (R Z2889 u118 118) 120),(R (R Z4797 u84 84) u126 126)⟩,⟨⟨(R Z988 u87 87),(R (R Z5837 u126 126) u127 127),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2046,Z7429,Z2046,Z2046⟩,Z3437,(R Z5001 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5031 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z994,(R (R (R Z5866 u112 112) u124 124) u126 126),Z994,Z994⟩,⟨Z2051,Z7448,Z2051,Z2051⟩,Z3462⟩,⟨⟨(R Z192 u84 84),(R (R Z5311 u124 124) u127 127),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1278,Z6356,Z1278,Z1278⟩,(R u43 Z2252 43),Z3811⟩,⟨⟨Z391,(R Z5441 u126 126),Z391,Z391⟩,⟨(R u96 Z1440 96),Z6801,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u49 Z2523 49),(R (R Z4372 u23 23) u87 87)⟩,⟨⟨Z616,(R (R (R (R Z5584 u23 23) u87 87) u124 124) u126 126),Z616,Z616⟩,⟨(R u43 Z1789 43),(R Z7173 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2946,(R (R Z4817 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5201 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1064 u23 23),Z6012,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R Z2097 u112 112),(R Z7623 u118 118),(R Z2097 u112 112),(R Z2097 u112 112)⟩,Z3546⟩,⟨⟨Z251,(R (R Z5347 u84 84) u112 112),Z251,Z251⟩,⟨(R u30 Z1318 30),Z6456,(R u30 Z1318 30),(R u30 Z1318 30)⟩,(R u109 Z2321 109),Z3860⟩,⟨⟨(R u14 Z466 14),(R (R Z5502 u112 112) u127 127),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1515 u94 94),Z6857,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u49 Z2576 49),(R (R (R Z4420 u23 23) u87 87) u127 127)⟩,⟨⟨(R Z746 u16 16),(R Z5629 u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1862,(R Z7296 u16 16),Z1862,Z1862⟩,(R u43 Z3005 43),(R Z4921 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5230 u23 23) u87 87) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,Z6124,Z1105,Z1105⟩,Z2204,Z3612⟩,⟨⟨Z302,(R Z5382 u84 84),Z302,Z302⟩,⟨(R Z1354 u94 94),(R Z6616 u118 118),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u109 Z2360 109),(R (R Z3996 u23 23) u87 87)⟩,⟨⟨(R Z507 u78 78),(R (R Z5524 u23 23) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1593 u23 23) u32 32),(R Z6924 u16 16),(R (R Z1593 u23 23) u32 32),(R (R Z1593 u23 23) u32 32)⟩,(R Z2651 u56 56),(R Z4644 u126 126)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5685 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1930 109),(R Z7325 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u109 Z3151 109),Z4953⟩⟩,⟨⟨⟨Z146,(R Z5263 u112 112),Z146,Z146⟩,⟨(R (R Z1145 u94 94) u118 118),(R Z6264 u16 16),(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,(R u107 Z2234 107),Z3733⟩,⟨⟨(R Z351 u87 87),(R (R (R Z5409 u84 84) u112 112) u124 124),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1408,Z6742,Z1408,Z1408⟩,(R u49 Z2505 49),(R Z4120 u127 127)⟩,⟨⟨(R u107 Z557 107),(R (R (R Z5557 u23 23) u87 87) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6980,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,Z2787,(R Z4779 u112 112)⟩,⟨⟨(R Z932 u84 84),(R (R Z5751 u124 124) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1990 u118 118),(R (R Z7388 u16 16) u118 118),(R Z1990 u118 118),(R Z1990 u118 118)⟩,Z3339,(R (R (R Z4976 u23 23) u87 87) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5042 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z998,Z5882,Z998,Z998⟩,⟨Z2060,(R Z7479 u118 118),Z2060,Z2060⟩,Z3488⟩,⟨⟨(R u1 Z206 1),(R (R Z5325 u84 84) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1286,(R Z6388 u118 118),Z1286,Z1286⟩,(R u45 Z2299 45),Z3830⟩,⟨⟨Z395,(R Z5453 u127 127),Z395,Z395⟩,⟨(R (R Z1463 u84 84) u124 124),Z6812,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u49 Z2527 49),(R (R Z4377 u23 23) u87 87)⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z5590,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u107 Z1819 107),(R Z7177 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2959,(R (R (R Z4823 u23 23) u87 87) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5206 u84 84) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,Z6052,Z1077,Z1077⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7648 u118 118),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3557⟩,⟨⟨(R u14 Z267 14),(R Z5355 u84 84),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u30 Z1325 30),(R Z6478 u118 118),(R u30 Z1325 30),(R u30 Z1325 30)⟩,(R u109 Z2328 109),Z3868⟩,⟨⟨Z475,(R (R Z5509 u23 23) u87 87),Z475,Z475⟩,⟨(R u30 (R u14 Z1527 14) 30),(R Z6870 u118 118),(R u30 (R u14 Z1527 14) 30),(R u30 (R u14 Z1527 14) 30)⟩,(R u113 Z2602 113),Z4427⟩,⟨⟨Z758,(R (R Z5644 u112 112) u124 124),Z758,Z758⟩,⟨Z1884,(R Z7302 u16 16),Z1884,Z1884⟩,(R u107 Z3045 107),Z4929⟩⟩,⟨⟨⟨Z88,Z5235,Z88,Z88⟩,⟨(R u30 Z1109 30),Z6152,(R u30 Z1109 30),(R u30 Z1109 30)⟩,(R u43 Z2213 43),Z3637⟩,⟨⟨Z309,(R (R Z5389 u84 84) u127 127),Z309,Z309⟩,⟨Z1360,(R Z6676 u118 118),Z1360,Z1360⟩,(R u45 (R u43 Z2394 43) 45),(R Z4044 u126 126)⟩,⟨⟨Z512,(R (R (R Z5530 u23 23) u87 87) u126 126),Z512,Z512⟩,⟨(R u96 Z1604 96),Z6934,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u49 Z2688 49),(R Z4692 u127 127)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5700 u112 112) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1949,(R Z7330 u16 16),Z1949,Z1949⟩,(R Z3232 u64 64),Z4960⟩⟩,⟨⟨⟨Z160,(R Z5280 u112 112),Z160,Z160⟩,⟨(R (R Z1222 u23 23) u32 32),Z6296,(R (R Z1222 u23 23) u32 32),(R (R Z1222 u23 23) u32 32)⟩,(R u107 Z2238 107),Z3759⟩,⟨⟨Z359,(R (R (R Z5416 u84 84) u124 124) u127 127),Z359,Z359⟩,⟨Z1413,(R Z6767 u16 16),Z1413,Z1413⟩,(R u113 Z2509 113),(R (R Z4200 u23 23) u87 87)⟩,⟨⟨(R Z586 u16 16),(R (R (R Z5561 u23 23) u87 87) u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1731,Z6999,Z1731,Z1731⟩,(R (R Z2839 u87 87) u127 127),(R Z4787 u84 84)⟩,⟨⟨Z960,(R (R Z5815 u124 124) u127 127),Z960,Z960⟩,⟨(R Z1994 u118 118),Z7405,(R Z1994 u118 118),(R Z1994 u118 118)⟩,Z3361,(R Z4988 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5050 u112 112) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1002,Z5972,Z1002,Z1002⟩,⟨(R u120 Z2078 120),Z7525,(R u120 Z2078 120),(R u120 Z2078 120)⟩,Z3498⟩,⟨⟨(R u65 Z225 65),(R (R (R Z5331 u23 23) u84 84) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1302,Z6412,Z1302,Z1302⟩,(R u45 Z2310 45),Z3842⟩,⟨⟨Z404,(R Z5476 u112 112),Z404,Z404⟩,⟨(R u30 Z1471 30),Z6819,(R u30 Z1471 30),(R u30 Z1471 30)⟩,(R u49 Z2531 49),(R (R Z4392 u23 23) u87 87)⟩,⟨⟨(R u109 Z659 109),(R Z5597 u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1840,Z7192,Z1840,Z1840⟩,Z2971,(R Z4846 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5219 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1093,Z6072,Z1093,Z1093⟩,⟨Z2174,(R Z7678 u118 118),Z2174,Z2174⟩,Z3581⟩,⟨⟨Z285,(R (R Z5361 u84 84) u126 126),Z285,Z285⟩,⟨Z1337,Z6504,Z1337,Z1337⟩,(R u45 Z2332 45),Z3881⟩,⟨⟨Z488,(R (R Z5514 u23 23) u87 87),Z488,Z488⟩,⟨(R u30 (R u14 Z1538 14) 30),(R Z6879 u118 118),(R u30 (R u14 Z1538 14) 30),(R u30 (R u14 Z1538 14) 30)⟩,(R u113 Z2612 113),(R Z4496 u112 112)⟩,⟨⟨Z774,(R (R Z5651 u124 124) u127 127),Z774,Z774⟩,⟨Z1888,(R Z7308 u16 16),Z1888,Z1888⟩,(R Z3074 u64 64),(R Z4936 u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5244 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u30 Z1113 30),Z6204,(R u30 Z1113 30),(R u30 Z1113 30)⟩,(R u43 Z2223 43),Z3654⟩,⟨⟨Z330,(R (R Z5396 u84 84) u127 127),Z330,Z330⟩,⟨Z1366,(R Z6715 u16 16),Z1366,Z1366⟩,(R Z2456 u64 64),(R (R Z4068 u23 23) u87 87)⟩,⟨⟨(R u43 Z531 43),(R (R Z5535 u23 23) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u96 Z1659 96),Z6954,(R u96 Z1659 96),(R u96 Z1659 96)⟩,(R u113 Z2725 113),Z4734⟩,⟨⟨Z904,(R (R Z5707 u126 126) u127 127),Z904,Z904⟩,⟨Z1957,(R (R Z7339 u16 16) u118 118),Z1957,Z1957⟩,Z3321,(R Z4965 u127 127)⟩⟩,⟨⟨⟨Z172,(R Z5290 u126 126),Z172,Z172⟩,⟨(R (R Z1227 u32 32) u56 56),Z6312,(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,Z2242,Z3764⟩,⟨⟨(R Z377 u16 16),(R (R Z5420 u23 23) u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1421,Z6779,Z1421,Z1421⟩,(R u113 Z2513 113),(R Z4268 u84 84)⟩,⟨⟨(R Z591 u16 16),(R (R (R Z5570 u23 23) u87 87) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1768,Z7040,Z1768,Z1768⟩,(R u128 (R u120 Z2883 120) 128),(R Z4793 u84 84)⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R Z5831 u112 112) u127 127),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z2018,Z7424,Z2018,Z2018⟩,Z3432,(R Z4997 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5195 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1006,Z5992,Z1006,Z1006⟩,⟨(R u120 Z2087 120),Z7573,(R u120 Z2087 120),(R u120 Z2087 120)⟩,Z3521⟩,⟨⟨(R u65 Z232 65),(R (R (R (R Z5335 u23 23) u84 84) u87 87) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1308 30),Z6432,(R u30 Z1308 30),(R u30 Z1308 30)⟩,(R u109 Z2315 109),Z3848⟩,⟨⟨(R u65 Z440 65),(R Z5489 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1509,Z6833,Z1509,Z1509⟩,(R u113 Z2552 113),(R (R (R Z4412 u23 23) u87 87) u124 124)⟩,⟨⟨(R u30 (R u14 Z677 14) 30),(R Z5607 u127 127),(R u30 (R u14 Z677 14) 30),(R u30 (R u14 Z677 14) 30)⟩,⟨Z1853,Z7255,Z1853,Z1853⟩,(R (R Z2993 u124 124) u126 126),(R Z4881 u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5226 u23 23) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u30 Z1097 30),(R Z6108 u16 16),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z2178,(R Z7755 u118 118),Z2178,Z2178⟩,Z3606⟩,⟨⟨(R Z297 u78 78),(R (R Z5368 u84 84) u112 112),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1347,(R Z6556 u118 118),Z1347,Z1347⟩,(R u45 (R u14 Z2336 14) 45),Z3976⟩,⟨⟨Z500,(R (R (R Z5519 u23 23) u87 87) u126 126),Z500,Z500⟩,⟨Z1584,(R Z6918 u16 16),Z1584,Z1584⟩,Z2628,Z4596⟩,⟨⟨(R u96 Z811 96),(R Z5661 u126 126),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨(R u45 Z1899 45),(R (R Z7316 u16 16) u118 118),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u45 Z3108 45),(R (R Z4949 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5255 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1124,(R Z6240 u16 16),Z1124,Z1124⟩,(R u107 Z2228 107),Z3708⟩,⟨⟨(R Z347 u87 87),(R (R Z5401 u84 84) u126 126),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1387,Z6721,Z1387,Z1387⟩,(R (R Z2460 u16 16) u64 64),Z4088⟩,⟨⟨(R u107 Z548 107),(R (R (R Z5540 u23 23) u87 87) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u128 (R u96 Z1670 96) 128),Z6974,(R u128 (R u96 Z1670 96) 128),(R u128 (R u96 Z1670 96) 128)⟩,(R Z2756 u56 56),(R Z4768 u84 84)⟩,⟨⟨Z926,(R (R Z5744 u112 112) u124 124),Z926,Z926⟩,⟨Z1967,(R Z7357 u16 16),Z1967,Z1967⟩,Z3325,(R (R Z4970 u23 23) u87 87)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5304 u112 112) u124 124),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u120 (R u96 Z1247 96) 120),(R Z6334 u118 118),(R u120 (R u96 Z1247 96) 120),(R u120 (R u96 Z1247 96) 120)⟩,(R u43 Z2247 43),Z3793⟩,⟨⟨Z382,(R (R (R Z5428 u23 23) u87 87) u124 124),Z382,Z382⟩,⟨Z1428,(R Z6789 u118 118),Z1428,Z1428⟩,(R u113 Z2517 113),Z4324⟩,⟨⟨Z612,(R (R (R Z5576 u23 23) u87 87) u127 127),Z612,Z612⟩,⟨Z1775,Z7105,Z1775,Z1775⟩,(R u49 Z2902 49),(R (R Z4798 u84 84) u127 127)⟩,⟨⟨Z990,(R (R Z5854 u112 112) u124 124),Z990,Z990⟩,⟨Z2047,(R Z7430 u118 118),Z2047,Z2047⟩,Z3439,Z5004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5033 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z995,(R (R (R Z5867 u112 112) u124 124) u127 127),Z995,Z995⟩,⟨Z2053,Z7451,Z2053,Z2053⟩,Z3464⟩,⟨⟨(R Z193 u84 84),(R (R Z5312 u126 126) u127 127),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1279,Z6364,Z1279,Z1279⟩,(R u107 Z2270 107),Z3813⟩,⟨⟨Z392,Z5443,Z392,Z392⟩,⟨Z1442,Z6806,Z1442,Z1442⟩,(R u49 Z2524 49),(R (R Z4373 u23 23) u87 87)⟩,⟨⟨Z617,(R (R (R (R Z5585 u23 23) u87 87) u124 124) u127 127),Z617,Z617⟩,⟨Z1807,(R Z7174 u16 16),Z1807,Z1807⟩,Z2947,(R (R Z4818 u23 23) u87 87)⟩⟩,⟨⟨⟨Z35,(R Z5202 u84 84),Z35,Z35⟩,⟨(R Z1065 u23 23),(R Z6016 u118 118),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7628 u118 118),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3547⟩,⟨⟨(R u14 Z261 14),(R (R Z5349 u84 84) u124 124),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u30 Z1319 30),Z6464,(R u30 Z1319 30),(R u30 Z1319 30)⟩,(R u109 Z2325 109),Z3861⟩,⟨⟨(R u14 Z470 14),(R (R Z5506 u124 124) u126 126),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R Z1516 u94 94),Z6863,(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u49 Z2578 49),Z4421⟩,⟨⟨(R Z747 u16 16),(R Z5631 u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1876,(R Z7297 u16 16),Z1876,Z1876⟩,(R u43 Z3009 43),(R (R Z4923 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5232 u23 23) u87 87) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 Z1106 30),Z6132,(R u30 Z1106 30),(R u30 Z1106 30)⟩,Z2205,Z3613⟩,⟨⟨Z304,(R (R Z5385 u84 84) u112 112),Z304,Z304⟩,⟨(R Z1355 u94 94),Z6620,(R Z1355 u94 94),(R Z1355 u94 94)⟩,Z2382,Z4004⟩,⟨⟨(R Z508 u78 78),(R (R Z5526 u23 23) u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1594 u23 23) u32 32),(R Z6926 u16 16),(R (R Z1594 u23 23) u32 32),(R (R Z1594 u23 23) u32 32)⟩,(R (R Z2678 u84 84) u124 124),(R Z4648 u127 127)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5691 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1931 109),(R Z7326 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u30 Z3165 30),Z4954⟩⟩,⟨⟨⟨Z152,(R Z5265 u124 124),Z152,Z152⟩,⟨(R (R Z1147 u94 94) u118 118),(R Z6276 u16 16),(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,(R u107 Z2235 107),Z3735⟩,⟨⟨(R Z352 u87 87),(R (R (R Z5410 u84 84) u112 112) u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1409,(R Z6744 u118 118),Z1409,Z1409⟩,(R u113 Z2506 113),(R Z4189 u84 84)⟩,⟨⟨(R u107 Z558 107),(R (R (R Z5558 u23 23) u87 87) u127 127),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6994,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2801,(R Z4781 u124 124)⟩,⟨⟨(R Z933 u84 84),(R (R Z5752 u126 126) u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1991,(R (R Z7393 u16 16) u118 118),Z1991,Z1991⟩,Z3341,(R (R (R Z4977 u23 23) u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5044 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z999,Z5956,Z999,Z999⟩,⟨Z2062,Z7502,Z2062,Z2062⟩,Z3489⟩,⟨⟨(R u1 Z213 1),(R (R (R Z5327 u23 23) u84 84) u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1292,Z6396,Z1292,Z1292⟩,(R u45 Z2300 45),Z3833⟩,⟨⟨Z400,(R Z5461 u124 124),Z400,Z400⟩,⟨Z1466,Z6813,Z1466,Z1466⟩,(R u49 Z2528 49),(R (R Z4379 u23 23) u87 87)⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R Z5593 u112 112),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u107 Z1827 107),(R Z7178 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2962,(R (R (R Z4824 u23 23) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5207 u84 84) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1089 u87 87),Z6056,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7663 u118 118),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3572⟩,⟨⟨Z276,(R Z5356 u84 84),Z276,Z276⟩,⟨(R u30 Z1326 30),(R Z6480 u118 118),(R u30 Z1326 30),(R u30 Z1326 30)⟩,Z2329,Z3874⟩,⟨⟨(R u14 Z477 14),(R (R Z5510 u23 23) u87 87),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u30 (R u14 Z1529 14) 30),Z6871,(R u30 (R u14 Z1529 14) 30),(R u30 (R u14 Z1529 14) 30)⟩,(R u113 Z2603 113),Z4480⟩,⟨⟨Z761,(R (R Z5645 u112 112) u126 126),Z761,Z761⟩,⟨Z1885,(R (R Z7303 u16 16) u118 118),Z1885,Z1885⟩,(R (R Z3047 u124 124) u127 127),(R Z4932 u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5236,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u30 Z1110 30),(R Z6156 u118 118),(R u30 Z1110 30),(R u30 Z1110 30)⟩,(R u43 Z2214 43),Z3639⟩,⟨⟨Z315,(R (R Z5392 u84 84) u112 112),Z315,Z315⟩,⟨Z1361,Z6684,Z1361,Z1361⟩,(R u45 (R u43 Z2395 43) 45),(R Z4060 u84 84)⟩,⟨⟨(R u43 Z519 43),(R (R (R Z5531 u23 23) u87 87) u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1610,(R Z6942 u118 118),Z1610,Z1610⟩,(R u49 Z2693 49),(R (R Z4704 u112 112) u126 126)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5701 u112 112) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1950,(R Z7333 u16 16),Z1950,Z1950⟩,(R Z3234 u64 64),(R Z4961 u112 112)⟩⟩,⟨⟨⟨Z161,(R Z5283 u126 126),Z161,Z161⟩,⟨(R (R (R Z1223 u23 23) u32 32) u56 56),Z6300,(R (R (R Z1223 u23 23) u32 32) u56 56),(R (R (R Z1223 u23 23) u32 32) u56 56)⟩,(R u107 Z2239 107),Z3760⟩,⟨⟨Z363,(R (R (R Z5417 u84 84) u126 126) u127 127),Z363,Z363⟩,⟨Z1415,(R Z6769 u16 16),Z1415,Z1415⟩,(R u113 Z2510 113),(R Z4250 u127 127)⟩,⟨⟨(R Z587 u16 16),(R (R (R Z5564 u23 23) u87 87) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1754,(R Z7012 u118 118),Z1754,Z1754⟩,(R u128 (R u120 Z2871 120) 128),(R Z4788 u84 84)⟩,⟨⟨(R Z962 u23 23),(R Z5821 u126 126),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R Z1995 u118 118),Z7406,(R Z1995 u118 118),(R Z1995 u118 118)⟩,Z3392,(R Z4989 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5054 u124 124) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1003,Z5976,Z1003,Z1003⟩,⟨(R u120 Z2081 120),Z7526,(R u120 Z2081 120),(R u120 Z2081 120)⟩,Z3501⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5332 u23 23) u84 84) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1304,Z6420,Z1304,Z1304⟩,(R u45 Z2311 45),Z3843⟩,⟨⟨Z405,Z5481,Z405,Z405⟩,⟨(R u30 Z1474 30),Z6823,(R u30 Z1474 30),(R u30 Z1474 30)⟩,(R u49 Z2532 49),(R (R Z4396 u23 23) u87 87)⟩,⟨⟨(R u109 Z660 109),(R Z5603 u112 112),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1841,Z7200,Z1841,Z1841⟩,Z2972,(R Z4848 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5222 u23 23) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1094 u87 87),Z6084,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2175,(R Z7683 u118 118),Z2175,Z2175⟩,Z3582⟩,⟨⟨Z289,(R (R Z5362 u84 84) u127 127),Z289,Z289⟩,⟨Z1341,Z6540,Z1341,Z1341⟩,(R u45 (R u14 Z2333 14) 45),Z3883⟩,⟨⟨Z489,(R (R Z5515 u23 23) u87 87),Z489,Z489⟩,⟨(R u30 (R u14 Z1539 14) 30),Z6905,(R u30 (R u14 Z1539 14) 30),(R u30 (R u14 Z1539 14) 30)⟩,(R u113 Z2614 113),(R Z4508 u126 126)⟩,⟨⟨Z775,(R (R Z5652 u126 126) u127 127),Z775,Z775⟩,⟨Z1889,(R Z7310 u16 16),Z1889,Z1889⟩,(R Z3075 u64 64),(R (R (R Z4938 u23 23) u84 84) u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5245 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1114,(R Z6220 u118 118),Z1114,Z1114⟩,(R u43 Z2224 43),Z3672⟩,⟨⟨Z331,(R Z5397 u84 84),Z331,Z331⟩,⟨Z1367,Z6717,Z1367,Z1367⟩,(R Z2457 u16 16),Z4069⟩,⟨⟨(R u107 Z542 107),(R (R Z5536 u23 23) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u128 (R u96 Z1660 96) 128),Z6959,(R u128 (R u96 Z1660 96) 128),(R u128 (R u96 Z1660 96) 128)⟩,(R u113 Z2726 113),(R (R Z4737 u23 23) u87 87)⟩,⟨⟨Z905,(R Z5720 u112 112),Z905,Z905⟩,⟨Z1962,(R Z7343 u16 16),Z1962,Z1962⟩,Z3322,(R (R Z4966 u23 23) u87 87)⟩⟩,⟨⟨⟨Z176,(R Z5291 u127 127),Z176,Z176⟩,⟨(R u96 Z1241 96),Z6320,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u43 Z2243 43),Z3765⟩,⟨⟨(R Z379 u16 16),(R (R Z5423 u23 23) u87 87),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1422,Z6781,Z1422,Z1422⟩,(R u113 Z2514 113),(R Z4280 u84 84)⟩,⟨⟨Z596,(R (R (R Z5572 u23 23) u87 87) u112 112),Z596,Z596⟩,⟨Z1771,Z7041,Z1771,Z1771⟩,(R u128 (R u120 Z2884 120) 128),(R (R Z4794 u84 84) u112 112)⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z5835 u124 124) u126 126),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2043,Z7426,Z2043,Z2043⟩,Z3433,(R Z4999 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5196 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1007,Z6000,Z1007,Z1007⟩,⟨Z2088,(R Z7574 u118 118),Z2088,Z2088⟩,Z3522⟩,⟨⟨(R u65 Z237 65),(R (R (R (R Z5337 u23 23) u84 84) u87 87) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1312 30),(R Z6436 u118 118),(R u30 Z1312 30),(R u30 Z1312 30)⟩,(R u109 Z2316 109),Z3854⟩,⟨⟨Z455,(R Z5494 u112 112),Z455,Z455⟩,⟨Z1510,Z6842,Z1510,Z1510⟩,(R u113 Z2556 113),(R (R (R Z4414 u23 23) u87 87) u126 126)⟩,⟨⟨(R u30 (R u14 Z688 14) 30),(R Z5622 u124 124),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨Z1856,(R Z7293 u16 16),Z1856,Z1856⟩,(R (R Z2994 u124 124) u126 126),(R (R Z4895 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5227 u23 23) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u30 Z1100 30),Z6112,(R u30 Z1100 30),(R u30 Z1100 30)⟩,Z2201,Z3608⟩,⟨⟨(R Z298 u78 78),(R (R Z5370 u84 84) u124 124),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1348,Z6564,Z1348,Z1348⟩,(R u45 Z2337 45),(R Z3985 u84 84)⟩,⟨⟨Z501,(R (R (R Z5520 u23 23) u87 87) u127 127),Z501,Z501⟩,⟨Z1585,(R Z6919 u16 16),Z1585,Z1585⟩,Z2637,Z4600⟩,⟨⟨(R u96 Z820 96),(R Z5662 u127 127),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R u109 Z1918 109),(R Z7320 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u45 Z3115 45),(R (R Z4950 u84 84) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5256 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1127,(R Z6244 u16 16),Z1127,Z1127⟩,(R u107 Z2229 107),Z3715⟩,⟨⟨Z348,(R (R Z5402 u84 84) u127 127),Z348,Z348⟩,⟨Z1388,Z6725,Z1388,Z1388⟩,(R u49 Z2492 49),Z4092⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5541 u23 23) u87 87) u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u128 (R u96 Z1671 96) 128),Z6975,(R u128 (R u96 Z1671 96) 128),(R u128 (R u96 Z1671 96) 128)⟩,(R Z2757 u56 56),(R (R Z4770 u23 23) u87 87)⟩,⟨⟨Z927,(R (R Z5745 u112 112) u126 126),Z927,Z927⟩,⟨Z1969,(R (R Z7358 u16 16) u118 118),Z1969,Z1969⟩,Z3327,(R (R Z4971 u23 23) u87 87)⟩⟩,⟨⟨⟨Z189,(R (R Z5305 u112 112) u126 126),Z189,Z189⟩,⟨Z1254,(R Z6336 u118 118),Z1254,Z1254⟩,(R u43 Z2248 43),Z3794⟩,⟨⟨Z384,(R (R (R Z5429 u23 23) u87 87) u126 126),Z384,Z384⟩,⟨Z1429,Z6794,Z1429,Z1429⟩,(R u113 Z2518 113),(R (R Z4369 u23 23) u87 87)⟩,⟨⟨Z613,(R (R (R (R Z5578 u23 23) u87 87) u112 112) u124 124),Z613,Z613⟩,⟨Z1780,Z7111,Z1780,Z1780⟩,Z2916,(R (R Z4813 u23 23) u87 87)⟩,⟨⟨Z991,(R (R Z5855 u112 112) u126 126),Z991,Z991⟩,⟨Z2048,Z7434,Z2048,Z2048⟩,Z3452,(R Z5007 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5034 u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z996,(R (R (R Z5868 u112 112) u126 126) u127 127),Z996,Z996⟩,⟨Z2054,(R Z7464 u118 118),Z2054,Z2054⟩,Z3465⟩,⟨⟨Z194,(R (R (R Z5313 u23 23) u84 84) u87 87),Z194,Z194⟩,⟨Z1281,Z6372,Z1281,Z1281⟩,(R u107 Z2272 107),Z3814⟩,⟨⟨Z393,(R Z5449 u112 112),Z393,Z393⟩,⟨(R u96 Z1445 96),Z6808,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u49 Z2525 49),(R (R Z4375 u23 23) u87 87)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R (R (R Z5586 u23 23) u87 87) u126 126) u127 127),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u107 Z1815 107),(R Z7175 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2957,(R (R Z4820 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5203 u84 84) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1067,(R Z6040 u16 16),Z1067,Z1067⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7646,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3550⟩,⟨⟨(R u14 Z262 14),(R (R Z5350 u84 84) u126 126),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u30 Z1320 30),Z6472,(R u30 Z1320 30),(R u30 Z1320 30)⟩,(R u109 Z2326 109),Z3863⟩,⟨⟨(R u14 Z471 14),(R (R Z5507 u124 124) u127 127),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R Z1517 u94 94),(R Z6865 u118 118),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u49 Z2579 49),Z4423⟩,⟨⟨(R Z748 u16 16),(R Z5638 u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1879,(R Z7299 u16 16),Z1879,Z1879⟩,(R u43 Z3018 43),Z4925⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5233 u23 23) u87 87) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1107,Z6140,Z1107,Z1107⟩,Z2206,Z3620⟩,⟨⟨Z305,(R (R Z5387 u84 84) u124 124),Z305,Z305⟩,⟨(R Z1356 u94 94),Z6624,(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u45 (R u43 Z2383 43) 45),Z4016⟩,⟨⟨(R Z510 u78 78),(R (R (R Z5527 u23 23) u87 87) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u96 Z1599 96),(R Z6927 u16 16),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2681,(R Z4685 u126 126)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5692 u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1943,(R Z7327 u16 16),Z1943,Z1943⟩,(R u30 Z3176 30),Z4955⟩⟩,⟨⟨⟨Z158,(R Z5266 u126 126),Z158,Z158⟩,⟨Z1201,(R (R Z6280 u16 16) u118 118),Z1201,Z1201⟩,(R u107 Z2236 107),Z3756⟩,⟨⟨Z353,(R (R (R Z5411 u84 84) u112 112) u127 127),Z353,Z353⟩,⟨Z1410,Z6758,Z1410,Z1410⟩,(R u113 Z2507 113),(R (R Z4197 u23 23) u87 87)⟩,⟨⟨Z565,(R (R Z5559 u23 23) u87 87),Z565,Z565⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6995,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2804,(R Z4782 u126 126)⟩,⟨⟨Z934,(R Z5802 u112 112),Z934,Z934⟩,⟨(R Z1992 u118 118),Z7399,(R Z1992 u118 118),(R Z1992 u118 118)⟩,Z3352,(R (R (R Z4978 u23 23) u87 87) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5048 u112 112) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1000,Z5960,Z1000,Z1000⟩,⟨Z2064,Z7506,Z2064,Z2064⟩,Z3491⟩,⟨⟨Z218,(R (R (R Z5328 u23 23) u84 84) u87 87),Z218,Z218⟩,⟨Z1293,Z6404,Z1293,Z1293⟩,(R u45 Z2301 45),Z3835⟩,⟨⟨Z402,Z5473,Z402,Z402⟩,⟨(R u30 Z1467 30),(R Z6814 u118 118),(R u30 Z1467 30),(R u30 Z1467 30)⟩,(R u49 Z2529 49),(R (R Z4380 u23 23) u87 87)⟩,⟨⟨(R u45 Z634 45),(R Z5595 u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u107 Z1828 107),(R Z7186 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2965,(R (R (R Z4825 u23 23) u87 87) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5208 u23 23) u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1090 u87 87),Z6064,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7669 u118 118),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3575⟩,⟨⟨Z277,(R Z5357 u84 84),Z277,Z277⟩,⟨Z1335,Z6484,Z1335,Z1335⟩,(R u45 Z2330 45),Z3875⟩,⟨⟨(R u14 Z478 14),(R (R Z5512 u23 23) u87 87),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u30 (R u14 Z1536 14) 30),Z6872,(R u30 (R u14 Z1536 14) 30),(R u30 (R u14 Z1536 14) 30)⟩,(R u113 Z2604 113),Z4484⟩,⟨⟨Z772,(R (R Z5646 u112 112) u127 127),Z772,Z772⟩,⟨Z1886,(R Z7305 u16 16),Z1886,Z1886⟩,Z3067,(R Z4934 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5238,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1111,Z6184,Z1111,Z1111⟩,(R u43 Z2218 43),Z3641⟩,⟨⟨Z318,(R (R Z5394 u84 84) u124 124),Z318,Z318⟩,⟨Z1362,(R Z6692 u118 118),Z1362,Z1362⟩,(R u109 (R u107 Z2419 107) 109),Z4061⟩,⟨⟨(R u43 Z521 43),(R (R Z5533 u23 23) u87 87),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1624 u87 87) u127 127),Z6944,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,(R u49 Z2694 49),(R (R Z4708 u112 112) u127 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5705 u124 124) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1955,(R Z7335 u16 16),Z1955,Z1955⟩,Z3318,(R Z4963 u124 124)⟩⟩,⟨⟨⟨Z162,(R Z5284 u127 127),Z162,Z162⟩,⟨(R (R Z1224 u23 23) u56 56),Z6302,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,(R u107 Z2240 107),Z3762⟩,⟨⟨Z365,(R (R Z5418 u23 23) u87 87),Z365,Z365⟩,⟨Z1416,(R Z6773 u16 16),Z1416,Z1416⟩,(R u113 Z2511 113),(R Z4252 u127 127)⟩,⟨⟨(R Z588 u16 16),(R (R Z5566 u23 23) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1755,(R Z7018 u118 118),Z1755,Z1755⟩,(R u128 (R u120 Z2874 120) 128),(R Z4791 u84 84)⟩,⟨⟨Z982,(R (R Z5829 u112 112) u124 124),Z982,Z982⟩,⟨Z2006,Z7411,Z2006,Z2006⟩,Z3399,(R Z4990 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5056 u126 126) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1004,Z5980,Z1004,Z1004⟩,⟨Z2082,(R Z7562 u118 118),Z2082,Z2082⟩,Z3517⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5333 u23 23) u84 84) u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1305,Z6424,Z1305,Z1305⟩,(R u45 Z2312 45),Z3845⟩,⟨⟨(R u1 Z414 1),(R Z5483 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1475 30),Z6824,(R u30 Z1475 30),(R u30 Z1475 30)⟩,(R u113 Z2550 113),(R (R Z4400 u23 23) u87 87)⟩,⟨⟨(R u109 Z663 109),(R Z5605 u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1849,(R Z7234 u118 118),Z1849,Z1849⟩,Z2982,(R Z4854 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5223 u23 23) u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,(R Z6088 u118 118),Z1095,Z1095⟩,⟨Z2176,Z7695,Z2176,Z2176⟩,Z3598⟩,⟨⟨(R Z294 u78 78),(R Z5365 u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1342,Z6545,Z1342,Z1342⟩,(R u45 Z2334 45),Z3885⟩,⟨⟨Z495,(R (R (R Z5516 u23 23) u87 87) u112 112),Z495,Z495⟩,⟨(R (R u30 Z1541 30) u32 32),(R Z6913 u118 118),(R (R u30 Z1541 30) u32 32),(R (R u30 Z1541 30) u32 32)⟩,(R u113 Z2616 113),(R Z4512 u127 127)⟩,⟨⟨Z776,(R Z5658 u112 112),Z776,Z776⟩,⟨Z1890,(R Z7312 u16 16),Z1890,Z1890⟩,(R Z3077 u64 64),(R Z4944 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5252,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u30 Z1115 30),Z6224,(R u30 Z1115 30),(R u30 Z1115 30)⟩,(R u43 Z2225 43),Z3680⟩,⟨⟨Z333,(R (R Z5398 u84 84) u112 112),Z333,Z333⟩,⟨Z1383,Z6718,Z1383,Z1383⟩,(R (R Z2458 u16 16) u64 64),Z4071⟩,⟨⟨(R u107 Z545 107),(R (R (R Z5537 u23 23) u87 87) u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u128 (R u96 Z1661 96) 128),(R Z6967 u118 118),(R u128 (R u96 Z1661 96) 128),(R u128 (R u96 Z1661 96) 128)⟩,Z2754,(R Z4746 u112 112)⟩,⟨⟨Z906,(R Z5724 u127 127),Z906,Z906⟩,⟨Z1965,(R Z7351 u16 16),Z1965,Z1965⟩,Z3323,(R (R Z4967 u23 23) u87 87)⟩⟩,⟨⟨⟨Z178,(R Z5296 u126 126),Z178,Z178⟩,⟨(R u120 (R u96 Z1242 96) 120),Z6328,(R u120 (R u96 Z1242 96) 120),(R u120 (R u96 Z1242 96) 120)⟩,(R u43 Z2245 43),Z3769⟩,⟨⟨Z380,(R (R Z5425 u23 23) u87 87),Z380,Z380⟩,⟨Z1423,Z6787,Z1423,Z1423⟩,(R u113 Z2515 113),(R Z4292 u84 84)⟩,⟨⟨Z602,(R (R (R Z5574 u23 23) u87 87) u124 124),Z602,Z602⟩,⟨Z1772,(R (R Z7064 u16 16) u118 118),Z1772,Z1772⟩,(R u128 (R u120 Z2886 120) 128),(R (R Z4796 u84 84) u124 124)⟩,⟨⟨(R Z986 u84 84),(R (R Z5836 u124 124) u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2044,Z7428,Z2044,Z2044⟩,Z3434,(R Z5000 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5197 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1008,Z6005,Z1008,Z1008⟩,⟨(R u120 Z2091 120),Z7576,(R u120 Z2091 120),(R u120 Z2091 120)⟩,Z3525⟩,⟨⟨(R u65 Z239 65),(R (R (R (R Z5338 u23 23) u84 84) u87 87) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1313 30),Z6444,(R u30 Z1313 30),(R u30 Z1313 30)⟩,(R u109 Z2317 109),Z3858⟩,⟨⟨Z459,(R (R Z5500 u112 112) u124 124),Z459,Z459⟩,⟨(R Z1513 u94 94),Z6843,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u113 Z2557 113),(R (R (R Z4415 u23 23) u87 87) u126 126)⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R Z5623 u126 126),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1858,(R Z7294 u16 16),Z1858,Z1858⟩,(R Z2996 u124 124),(R (R Z4897 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5228 u23 23) u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u30 Z1103 30),Z6116,(R u30 Z1103 30),(R u30 Z1103 30)⟩,Z2202,Z3609⟩,⟨⟨(R Z299 u78 78),(R (R Z5371 u84 84) u126 126),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1349,Z6604,Z1349,Z1349⟩,(R u45 (R u14 Z2338 14) 45),(R Z3987 u84 84)⟩,⟨⟨Z505,(R (R Z5521 u23 23) u87 87),Z505,Z505⟩,⟨Z1588,(R Z6920 u16 16),Z1588,Z1588⟩,Z2648,Z4624⟩,⟨⟨(R (R Z825 u78 78) u112 112),(R Z5678 u126 126),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨(R u109 Z1924 109),(R Z7321 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u45 Z3121 45),(R (R Z4951 u84 84) u127 127)⟩⟩,⟨⟨⟨Z139,(R Z5257 u127 127),Z139,Z139⟩,⟨Z1133,(R Z6248 u16 16),Z1133,Z1133⟩,(R u107 Z2230 107),Z3716⟩,⟨⟨(R Z349 u87 87),(R (R Z5406 u84 84) u126 126),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1397,Z6726,Z1397,Z1397⟩,(R u49 Z2495 49),Z4100⟩,⟨⟨(R u107 Z554 107),(R (R (R Z5554 u23 23) u87 87) u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u96 (R Z1672 u94 94) 96),Z6977,(R u96 (R Z1672 u94 94) 96),(R u96 (R Z1672 u94 94) 96)⟩,Z2759,Z4772⟩,⟨⟨(R Z930 u84 84),(R (R Z5746 u112 112) u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1982,(R Z7360 u16 16),Z1982,Z1982⟩,Z3328,(R (R Z4973 u23 23) u87 87)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5306 u112 112) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1275,Z6340,Z1275,Z1275⟩,(R u43 Z2249 43),Z3799⟩,⟨⟨Z386,(R (R (R Z5430 u23 23) u87 87) u127 127),Z386,Z386⟩,⟨Z1433,Z6796,Z1433,Z1433⟩,(R u113 Z2521 113),(R (R Z4370 u23 23) u87 87)⟩,⟨⟨Z614,(R (R (R (R Z5579 u23 23) u87 87) u112 112) u126 126),Z614,Z614⟩,⟨Z1781,(R Z7114 u118 118),Z1781,Z1781⟩,(R u113 Z2928 113),(R (R Z4814 u23 23) u87 87)⟩,⟨⟨Z992,(R (R Z5860 u124 124) u126 126),Z992,Z992⟩,⟨Z2049,Z7442,Z2049,Z2049⟩,Z3458,(R Z5009 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18417 ok18417)
