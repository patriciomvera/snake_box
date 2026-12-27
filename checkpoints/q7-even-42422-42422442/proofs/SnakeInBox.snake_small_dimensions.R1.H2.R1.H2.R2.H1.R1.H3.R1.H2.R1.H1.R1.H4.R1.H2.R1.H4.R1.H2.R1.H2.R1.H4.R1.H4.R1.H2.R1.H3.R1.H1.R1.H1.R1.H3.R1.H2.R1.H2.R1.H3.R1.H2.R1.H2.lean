import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s20185 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 7379472335485979164702) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450033) (lf 15570108499) (lf 1450033) (lf 1450033)) (node (lf 794719) (lf 1044949475376562256) (lf 794719) (lf 794719)) (lf 3440993)) (node (node (lf 95117487743115) (lf 123151745204264) (lf 95117487743115) (lf 95117487743115)) (node (lf 1663171) (lf 8781713105571002810380) (lf 1663171) (lf 1663171)) (lf 15638249672) (lf 10939187240)) (node (node (lf 1302679) (lf 139646432886836) (lf 1302679) (lf 1302679)) (node (lf 131405666967695) (lf 1062946279820984368) (lf 131405666967695) (lf 131405666967695)) (lf 138554908639444) (lf 1008885487810871312)) (node (node (lf 126455045701766) (lf 954875279242330188) (lf 126455045701766) (lf 126455045701766)) (node (lf 103367511432038938879508502) (lf 7010564480006927826982) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3457297) (lf 138546786926620))) (node (node (node (lf 2483101701) (lf 918821190502891550) (lf 2483101701) (lf 2483101701)) (node (lf 16241811618) (lf 6494001586253917896712) (lf 16241811618) (lf 16241811618)) (node (lf 1013431976714698912) (lf 134154378182736) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3219847)) (node (node (lf 5301854223) (lf 116556286296104) (lf 5301854223) (lf 5301854223)) (node (lf 13490512007) (lf 765699907515662356) (lf 13490512007) (lf 13490512007)) (lf 139104127639725) (lf 1144021519279570988)) (node (node (lf 221203) (lf 1144027563506122804) (lf 221203) (lf 221203)) (node (lf 5436465169) (lf 13959954512) (lf 5436465169) (lf 5436465169)) (lf 1024123) (lf 1143993478645350416)) (node (node (lf 128654404575394) (lf 1144027563506466894) (lf 128654404575394) (lf 128654404575394)) (node (lf 6510288969) (lf 7010564482205951082538) (lf 6510288969) (lf 6510288969)) (lf 3326245) (lf 123151745187868))) (node (node (node (lf 1006706695) (lf 927828392710619166) (lf 1006706695) (lf 1006706695)) (node (lf 1414197357364789274) (lf 792721504743063564) (lf 1414197357364789274) (lf 1414197357364789274)) (lf 8929278100447367282850) (lf 89619861766160)) (node (node (lf 26939175837705) (lf 918828887084285996) (lf 26939175837705) (lf 26939175837705)) (node (lf 8560262142083443769540) (lf 12617678868) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 139654017663206) (lf 13087211574)) (node (node (lf 8191075032088930599054) (lf 1008918473160097846) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 114912724066449) (lf 8707628904894762926116) (lf 114912724066449) (lf 114912724066449)) (lf 139105067180221) (lf 900799098364952592)) (node (node (lf 97318390292645) (lf 122606285062156) (lf 97318390292645) (lf 97318390292645)) (node (lf 1007643) (lf 846774598292095024) (lf 1007643) (lf 1007643)) (lf 3547567) (lf 927853678659469340))) (node (node (node (lf 13490069641) (lf 1008900880973791272) (lf 13490069641) (lf 13490069641)) (node (lf 17114325151) (lf 93467883945996) (lf 17114325151) (lf 17114325151)) (lf 16577798375) (lf 116561319460892)) (node (node (lf 10403094675) (lf 9298086849239174463532) (lf 10403094675) (lf 10403094675)) (node (lf 100344237589254090412032012) (lf 1071947981517602854) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16846332147) (lf 1135023667417153620)) (node (node (lf 417827) (lf 139646433427510) (lf 417827) (lf 417827)) (node (lf 102762974726248130400632852) (lf 8707718976887310499876) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140204578889919) (lf 86865042718748)) (node (node (lf 8707709976289488437388) (lf 1004396186532397094) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510321741) (lf 9003056039848619868208) (lf 6510321741) (lf 6510321741)) (lf 3375445) (lf 138546787581980)))) (node (node (node (node (lf 1335429) (lf 774706005379743774) (lf 1335429) (lf 1335429)) (node (lf 401449) (lf 16376291444) (lf 401449) (lf 401449)) (node (lf 1843423) (lf 15570796648) (lf 1843423) (lf 1843423)) (lf 3539297)) (node (node (lf 112711552868493) (lf 918844280247222312) (lf 112711552868493) (lf 112711552868493)) (node (lf 117111747322053) (lf 747685508603494414) (lf 117111747322053) (lf 117111747322053)) (lf 15906726091) (lf 113262784528424)) (node (node (lf 1237141) (lf 109959216431156) (lf 1237141) (lf 1237141)) (node (lf 8781650092566125265038) (lf 103366039699506) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8523800631) (lf 711647908646338576)) (node (node (lf 22542605918217) (lf 9298167931624653324364) (lf 22542605918217) (lf 22542605918217)) (node (lf 1777815) (lf 12617826342) (lf 1777815) (lf 1777815)) (lf 3375389) (lf 900814488306286620))) (node (node (node (lf 4630814725) (lf 86869472100382) (lf 4630814725) (lf 4630814725)) (node (lf 64324987412501) (lf 91268592222216) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990885) (lf 134156391448686) (lf 1990885) (lf 1990885)) (lf 3441021)) (node (node (lf 113809185431687) (lf 1135030259721961512) (lf 113809185431687) (lf 113809185431687)) (node (lf 44535120437257) (lf 10738630676) (lf 44535120437257) (lf 44535120437257)) (lf 1135037413930598604) (lf 113262784528436)) (node (node (lf 1279038238836817932) (lf 1144030862041055284) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 53331750395921) (lf 15973220462) (lf 53331750395921) (lf 53331750395921)) (lf 16980599019) (lf 79168461504528)) (node (node (lf 1417261) (lf 1135023662652391508) (lf 1417261) (lf 1417261)) (node (lf 14564368585) (lf 1062952877561839658) (lf 14564368585) (lf 14564368585)) (lf 3522869) (lf 109955995058204))) (node (node (node (lf 11208351879) (lf 9298113863140357341214) (lf 11208351879) (lf 11208351879)) (node (lf 16912982188) (lf 6272631652368769122316) (lf 16912982188) (lf 16912982188)) (lf 15906709733) (lf 1135014318145765392)) (node (node (lf 10035389090457605734408) (lf 1135001672419295276) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8560262142083443769480) (lf 792723705108496420) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7449976937) (lf 1135017070347386952)) (node (node (lf 8191210140077751713934) (lf 954876376337989686) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1008921229322190992) (lf 7010555471708161441828) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1139548161054703836) (lf 9298086833846011674640)) (node (node (lf 95119232770189) (lf 116009483894820) (lf 95119232770189) (lf 95119232770189)) (node (lf 1810635) (lf 1044938479454978096) (lf 1810635) (lf 1810635)) (lf 3408201) (lf 1135019264605519900))) (node (node (node (lf 11476770955) (lf 3624304680) (lf 11476770955) (lf 11476770955)) (node (lf 12819341473) (lf 8781442889593360089100) (lf 12819341473) (lf 12819341473)) (lf 16040911015) (lf 139651063988252)) (node (node (lf 1220629) (lf 1008900882584829996) (lf 1220629) (lf 1220629)) (node (lf 130305886871693) (lf 103365502828586) (lf 130305886871693) (lf 130305886871693)) (lf 9224480056519836713138) (lf 1144037461594194016)) (node (node (lf 1466531) (lf 7822347338732888768584) (lf 1466531) (lf 1466531)) (node (lf 9003002018649834406036) (lf 127554355527716) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1148555359906676926) (lf 1008893184392282140)) (node (node (lf 4228259879) (lf 122608164405296) (lf 4228259879) (lf 4228259879)) (node (lf 8389369941) (lf 129754184122416) (lf 8389369941) (lf 8389369941)) (lf 3490133) (lf 86864908582942)))) (node (node (node (node (lf 1597575) (lf 918821190502875166) (lf 1597575) (lf 1597575)) (node (lf 3288670225) (lf 855771899257929736) (lf 3288670225) (lf 3288670225)) (node (lf 1843297) (lf 16376103028) (lf 1843297) (lf 1843297)) (lf 3482023)) (node (node (lf 918828891447050372) (lf 954875276826345512) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 117111747289221) (lf 6493992582353198022670) (lf 117111747289221) (lf 117111747289221)) (lf 15772246187) (lf 138549404860456)) (node (node (lf 1220745) (lf 1008918473160097844) (lf 1220745) (lf 1220745)) (node (lf 53331750412365) (lf 127555966599272) (lf 53331750412365) (lf 53331750412365)) (lf 13872496543863466164312) (lf 9297870661063897497616)) (node (node (lf 57727112241161) (lf 9372081008709192351820) (lf 57727112241161) (lf 57727112241161)) (node (lf 2023623) (lf 6567833617236861780010) (lf 2023623) (lf 2023623)) (lf 3490077) (lf 1008900880973791260))) (node (node (node (lf 13221568645) (lf 7822320294045380313118) (lf 13221568645) (lf 13221568645)) (node (lf 34638307680295) (lf 12617580552) (lf 34638307680295) (lf 34638307680295)) (lf 1990887) (lf 3359103)) (node (node (lf 711647915559436422) (lf 900814488306352172) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 99135754527527676485877768) (lf 90169885884436) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 9298226494919463764140) (lf 10939727924)) (node (node (lf 10478164980977407000588) (lf 138546787582004) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 6510223377) (lf 7674593222366639472676) (lf 6510223377) (lf 6510223377)) (lf 2072701) (lf 1008885487811067920)) (node (node (lf 24741897609229) (lf 1144037459111116896) (lf 24741897609229) (lf 24741897609229)) (node (lf 1777865) (lf 8781505956480817807402) (lf 1777865) (lf 1777865)) (lf 3506487) (lf 123151745204252))) (node (node (node (lf 1122313) (lf 9371954882630858309662) (lf 1122313) (lf 1122313)) (node (lf 8523341879) (lf 90169349013516) (lf 8523341879) (lf 8523341879)) (lf 16443613413) (lf 13086556188)) (node (node (lf 114908697043081) (lf 7822320301741961707564) (lf 114908697043081) (lf 114908697043081)) (node (lf 13758980235) (lf 936838893184614436) (lf 13758980235) (lf 13758980235)) (lf 7315726385) (lf 112163273244748)) (node (node (lf 10805829777) (lf 1008922871206674486) (lf 10805829777) (lf 10805829777)) (node (lf 1745107) (lf 96768029491236) (lf 1745107) (lf 1745107)) (lf 9335178535360133824700) (lf 9371900831738748370960)) (node (node (lf 130304812884133) (lf 1310803) (lf 130304812884133) (lf 130304812884133)) (node (lf 2056403) (lf 12617908272) (lf 2056403) (lf 2056403)) (lf 3391821) (lf 1135020364117164060))) (node (node (node (lf 11476885643) (lf 116553870114856) (lf 11476885643) (lf 11476885643)) (node (lf 1548465) (lf 1044938477039058956) (lf 1548465) (lf 1548465)) (lf 1908841) (lf 1008913529518686238)) (node (node (lf 10182981059645083369476) (lf 1144008871808794668) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8707854109071898132676) (lf 1062942981286101034) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 66528305913909) (lf 139651063988344)) (node (node (lf 94569074278532) (lf 9298113886230101524552) (lf 94569074278532) (lf 94569074278532)) (node (lf 729159) (lf 846770199574429734) (lf 729159) (lf 729159)) (lf 3318163) (lf 3489988636)) (node (node (lf 4228210727) (lf 14966718512) (lf 4228210727) (lf 4228210727)) (node (lf 8389369885) (lf 1071960077353467954) (lf 8389369885) (lf 8389369885)) (lf 3473751) (lf 927828389891735582)))) (node (node (node (node (lf 1335443) (lf 86869472083998) (lf 1335443) (lf 1335443)) (node (lf 3691421747) (lf 6125057697579801018376) (lf 3691421747) (lf 3691421747)) (node (lf 1585320401457348688) (lf 130854635290686) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408249)) (node (node (lf 1140973575) (lf 1008919572671741992) (lf 1140973575) (lf 1140973575)) (node (lf 1630279) (lf 846774596010393614) (lf 1630279) (lf 1630279)) (lf 8389500973) (lf 918841537910636588)) (node (node (lf 1269787) (lf 954876376337989684) (lf 1269787) (lf 1269787)) (node (lf 5436465225) (lf 936853186835775550) (lf 5436465225) (lf 5436465225)) (lf 1693419988264484952) (lf 79168461406224)) (node (node (lf 57727649128457) (lf 9371900865823608832078) (lf 57727649128457) (lf 57727649128457)) (node (lf 1777753) (lf 8707655929791062081578) (lf 1777753) (lf 1777753)) (lf 3440927) (lf 3624304668))) (node (node (node (lf 11074183301) (lf 8265060166213724373022) (lf 11074183301) (lf 11074183301)) (node (lf 11437512784544503480342) (lf 6493920523659648335884) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1925315) (lf 3473791)) (node (node (lf 927828394254614662) (lf 94566053478444) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 128106595131529) (lf 8707655917696434176020) (lf 128106595131529) (lf 128106595131529)) (lf 1040495) (lf 112163272884278)) (node (node (lf 10551960982613777399830) (lf 1008916274136809526) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 123709085573321) (lf 6494019616045590200356) (lf 123709085573321) (lf 123709085573321)) (lf 1711436586065690716) (lf 900799095143579664)) (node (node (lf 59926672416805) (lf 1004393985495842824) (lf 59926672416805) (lf 59926672416805)) (node (lf 680011) (lf 8781695107665167712298) (lf 680011) (lf 680011)) (lf 3440955) (lf 918844280247222300))) (node (node (node (lf 9731907719) (lf 94561624227880) (lf 9731907719) (lf 9731907719)) (node (lf 4228309023) (lf 846770197829599244) (lf 4228309023) (lf 4228309023)) (lf 16443547813) (lf 13086670876)) (node (node (lf 7674638256168252850312) (lf 7600977387255553949740) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 59928820162629) (lf 11007164452) (lf 59928820162629) (lf 59928820162629)) (lf 1657385143260282928) (lf 113262784872526)) (node (node (lf 15100813457) (lf 123153356161078) (lf 15100813457) (lf 15100813457)) (node (lf 1744981) (lf 1044938478649671716) (lf 1744981) (lf 1744981)) (lf 14093884496544902398014) (lf 9372080975723843518480)) (node (node (lf 8707709976289488486564) (lf 122608164306980) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 2056347) (lf 104465416306736) (lf 2056347) (lf 2056347)) (lf 3408207) (lf 1144030862041055260))) (node (node (node (lf 24740957921293) (lf 139646432870440) (lf 24740957921293) (lf 24740957921293)) (node (lf 104466222547104) (lf 8560145011103226118156) (lf 104466222547104) (lf 104466222547104)) (lf 66527500509225) (lf 1135014319085289502)) (node (node (lf 1237015) (lf 116553870131252) (lf 1237015) (lf 1237015)) (node (lf 100949364644900102929465414) (lf 103365905481776) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1135041812513980628) (lf 774698303697944592)) (node (node (lf 1026915284114751620) (lf 1135017065582624840) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 679959) (lf 8707655927592038826022) (lf 679959) (lf 679959)) (lf 3326217) (lf 113254932480028)) (node (node (lf 7449403407) (lf 1071979319612260414) (lf 7449403407) (lf 7449403407)) (node (lf 14832804045) (lf 129754318340146) (lf 14832804045) (lf 14832804045)) (lf 3490139) (lf 1134993975837786142))))) (node (node (node (node (node (lf 1106053) (lf 7527046288075924013086) (lf 1106053) (lf 1106053)) (node (lf 3288703017) (lf 15838576723) (lf 3288703017) (lf 3288703017)) (node (lf 778319) (lf 13960183888) (lf 778319) (lf 778319)) (lf 3473761)) (node (node (lf 112709673787531) (lf 8053506088) (lf 112709673787531) (lf 112709673787531)) (node (lf 1613893) (lf 9003074034455920082956) (lf 1613893) (lf 1613893)) (lf 15638233288) (lf 13086670888)) (node (node (lf 1237127) (lf 918844280247222324) (lf 1237127) (lf 1237127)) (node (lf 8781650092566125297862) (lf 1071953479075741744) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2023543) (lf 79172890492944)) (node (node (lf 126455045701766) (lf 9298113888429124780108) (lf 126455045701766) (lf 126455045701766)) (node (lf 1777875) (lf 8560090982201348735014) (lf 1777875) (lf 1777875)) (lf 3522833) (lf 139646432772124))) (node (node (node (lf 4630585349) (lf 927828389891850270) (lf 4630585349) (lf 4630585349)) (node (lf 133052920774802) (lf 7674593206973476683784) (lf 133052920774802) (lf 133052920774802)) (node (lf 1013431976446263456) (lf 129757942218856) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3375485)) (node (node (lf 87420906365067) (lf 1135023662652096552) (lf 87420906365067) (lf 87420906365067)) (node (lf 13893165191) (lf 792721505279934484) (lf 13893165191) (lf 13893165191)) (lf 139104127590605) (lf 10939187252)) (node (node (lf 10671579283) (lf 1008922871206674484) (lf 10671579283) (lf 10671579283)) (node (lf 53331750395977) (lf 1099005863165591656) (lf 53331750395977) (lf 53331750395977)) (lf 1040507) (lf 7379472327789397770256)) (node (node (lf 1053936882281627786) (lf 1008922872817385556) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8120967257) (lf 8707664936990316838954) (lf 8120967257) (lf 8120967257)) (lf 3522861) (lf 8053489692))) (node (node (node (lf 2617319431) (lf 9298086841542593069086) (lf 2617319431) (lf 2617319431)) (node (lf 1414197357364723738) (lf 1062937482385784844) (lf 1414197357364723738) (lf 1414197357364723738)) (lf 7315693637) (lf 89619861782544)) (node (node (lf 44533509398537) (lf 954857684640120876) (lf 44533509398537) (lf 44533509398537)) (node (lf 7969930299079227113608) (lf 104463537258516) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 131407344877774) (lf 138551552344118)) (node (node (lf 8191210140627843104918) (lf 112158239719478) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 123709085556881) (lf 93469494558756) (lf 123709085556881) (lf 123709085556881)) (lf 139104664527069) (lf 9298059812248247402512)) (node (node (lf 103915728511147) (lf 1004396184921784334) (lf 103915728511147) (lf 103915728511147)) (node (lf 104576584825608356753915930) (lf 7010564485504485965872) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3293509) (lf 954875276826345500))) (node (node (node (lf 900799099506311300) (lf 94566053412904) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 17047216286) (lf 846773496364531724) (lf 17047216286) (lf 17047216286)) (lf 15638257863) (lf 123158389325852)) (node (node (lf 12013707411) (lf 8265096202707324796972) (lf 12013707411) (lf 12013707411)) (node (lf 100344827885064449117683724) (lf 11141382182) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16443662515) (lf 123158389522528)) (node (node (lf 1351843) (lf 1144052852273938486) (lf 1351843) (lf 1351843)) (node (lf 134704470204565) (lf 8781505953182282924068) (lf 134704470204565) (lf 134704470204565)) (lf 140204578824383) (lf 900806791724777500)) (node (node (lf 3288686631) (lf 1004399485067329574) (lf 3288686631) (lf 3288686631)) (node (lf 8389402717) (lf 127555160834096) (lf 8389402717) (lf 8389402717)) (lf 3391829) (lf 139646433427484)))) (node (node (node (node (lf 1597573) (lf 9371720695450234617886) (lf 1597573) (lf 1597573)) (node (lf 401425) (lf 738678308946083848) (lf 401425) (lf 401425)) (node (lf 1827023) (lf 1099008064067895404) (lf 1827023) (lf 1827023)) (lf 3375473)) (node (node (lf 774698310208405636) (lf 954873077803057192) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 125908377215173) (lf 792721504877281294) (lf 125908377215173) (lf 125908377215173)) (lf 15906726059) (lf 123156241842216)) (node (node (lf 1237129) (lf 1135017065582231604) (lf 1237129) (lf 1237129)) (node (lf 8781650092016033906830) (lf 1098976176351641650) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 17114783987) (lf 711647909451644944)) (node (node (lf 57727112241189) (lf 9371954907919625748556) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728711) (lf 8781505954281794551846) (lf 1728711) (lf 1728711)) (lf 3391773) (lf 918828887084204060))) (node (node (node (lf 9463472261) (lf 1134993975837900830) (lf 9463472261) (lf 9463472261)) (node (lf 64324987297813) (lf 8560081958509419560968) (lf 64324987297813) (lf 64324987297813)) (lf 1876163) (lf 3473789)) (node (node (lf 113810124972175) (lf 1144037459110920232) (lf 113810124972175) (lf 113810124972175)) (node (lf 57729259970569) (lf 6272631656766815633428) (lf 57729259970569) (lf 57729259970569)) (lf 1135037413930598572) (lf 116561319460916)) (node (node (lf 10478164980977407000588) (lf 123153356161076) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5436448785) (lf 16375873652) (lf 5436448785) (lf 5436448785)) (lf 17114816755) (lf 918813493921480720)) (node (node (lf 26941055131685) (lf 1144030862041350228) (lf 26941055131685) (lf 26941055131685)) (node (lf 1777877) (lf 1071960076816597034) (lf 1777877) (lf 1777877)) (lf 3359031) (lf 112155286749212))) (node (node (node (lf 11208417415) (lf 9371900839435329765406) (lf 11208417415) (lf 11208417415)) (node (lf 1564735) (lf 6493992581253686394892) (lf 1564735) (lf 1564735)) (lf 16443580645) (lf 1144003925214478352)) (node (node (lf 79724190736521) (lf 1144008871808253996) (lf 79724190736521) (lf 79724190736521)) (node (lf 8560262142083443753096) (lf 801730904363253796) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7449976881) (lf 1144024269602144328)) (node (node (lf 10805829777) (lf 1008919572671742006) (lf 10805829777) (lf 10805829777)) (node (lf 1008921229322158224) (lf 8560081973902582349860) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1139548161054703804) (lf 8265096187314162008080)) (node (node (lf 130304812884139) (lf 122606553661476) (lf 130304812884139) (lf 130304812884139)) (node (lf 2056413) (lf 1062952877964492848) (lf 2056413) (lf 2056413)) (lf 3424585) (lf 1144026463994478620))) (node (node (node (lf 13624254603) (lf 109955995041832) (lf 13624254603) (lf 13624254603)) (node (lf 1564849) (lf 9002803818478277361676) (lf 1564849) (lf 1564849)) (lf 16577781927) (lf 86864908541982)) (node (node (lf 46731190509587) (lf 9298167914032467279916) (lf 46731190509587) (lf 46731190509587)) (node (lf 130306155323533) (lf 855777398426681386) (lf 130306155323533) (lf 130306155323533)) (lf 2007157) (lf 1144037463741677664)) (node (node (lf 29140078370853) (lf 927851482454802504) (lf 29140078370853) (lf 29140078370853)) (node (lf 9002984002601856041108) (lf 129753378816036) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1148553160883421374) (lf 86869471903772)) (node (node (lf 3288653839) (lf 1044957720908464176) (lf 3288653839) (lf 3288653839)) (node (lf 6241820701) (lf 134152230699056) (lf 6241820701) (lf 6241820701)) (lf 3539285) (lf 86865042800670)))) (node (node (node (node (lf 1204363) (lf 927828389891833886) (lf 1204363) (lf 1204363)) (node (lf 11879686289) (lf 936836692550746120) (lf 11879686289) (lf 11879686289)) (node (lf 12986944728738600517712) (lf 114361960628286) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506545)) (node (node (lf 918828891648401540) (lf 1008918473160097832) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7822338331541218279556) (lf 846770197963816974) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9224444023324234301610) (lf 94568939159596)) (node (node (lf 1777813) (lf 112158239719476) (lf 1777813) (lf 1777813)) (node (lf 5436465229) (lf 129754989854828) (lf 5436465229) (lf 5436465229)) (lf 1693419988264583272) (lf 9371657637358869921808)) (node (node (lf 26940786647049) (lf 8265096221399022469198) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630359) (lf 846773498377797674) (lf 1630359) (lf 1630359)) (lf 3522845) (lf 94566053412892))) (node (node (node (lf 10000375941) (lf 900806794946347038) (lf 10000375941) (lf 10000375941)) (node (lf 11437260579116744491030) (lf 104462731952136) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1892547) (lf 3383707)) (node (node (lf 927820697673220230) (lf 918828887084269612) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 114912455614661) (lf 6494019607249497178132) (lf 114912455614661) (lf 114912455614661)) (lf 1135037413527748780) (lf 13087211572)) (node (node (lf 1279072873654419468) (lf 139646433427508) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 114912858317001) (lf 8560036937906308562980) (lf 114912858317001) (lf 114912858317001)) (lf 14020088513050675347548) (lf 79172890689552)) (node (node (lf 59926403964965) (lf 9372081019704308629600) (lf 59926403964965) (lf 59926403964965)) (node (lf 761931) (lf 104465013653546) (lf 761931) (lf 761931)) (lf 3522871) (lf 8053506076))) (node (node (node (lf 40134926016521) (lf 1134993975838441502) (lf 40134926016521) (lf 40134926016521)) (node (lf 516127) (lf 6494001588452941152268) (lf 516127) (lf 516127)) (lf 15906676933) (lf 10939170844)) (node (node (lf 114910844559501) (lf 900814491527741484) (lf 114910844559501) (lf 114910844559501)) (node (lf 13893197963) (lf 1044925284241702948) (lf 13893197963) (lf 13893197963)) (lf 7315529777) (lf 1135019269370642508)) (node (node (lf 123705863954577) (lf 116556286296118) (lf 123705863954577) (lf 123705863954577)) (node (lf 1728707) (lf 846774597486788644) (lf 1728707) (lf 1728707)) (lf 1139544861982818492) (lf 9371954874934276915216)) (node (node (lf 130303739076749) (lf 1826976) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728667) (lf 8560145030894435418160) (lf 1728667) (lf 1728667)) (lf 3457357) (lf 1008922871206674460))) (node (node (node (lf 13624500363) (lf 123151745187880) (lf 13624500363) (lf 13624500363)) (node (lf 1548449) (lf 1062952875548573708) (lf 1548449) (lf 1548449)) (lf 8121032777) (lf 89620801847326)) (node (node (lf 14295408787) (lf 109955995058228) (lf 14295408787) (lf 14295408787)) (node (lf 8117504253868195217548) (lf 1098971778305130538) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68727329169461) (lf 1144052856904466556)) (node (node (lf 125355869642914) (lf 9371900862525073948744) (lf 125355869642914) (lf 125355869642914)) (node (lf 974937) (lf 846773498109362214) (lf 974937) (lf 974937)) (lf 3514795) (lf 3624206364)) (node (node (lf 2886000655) (lf 116011094655026) (lf 2886000655) (lf 2886000655)) (node (lf 15101305045) (lf 1098981675117740082) (lf 15101305045) (lf 15101305045)) (lf 3490135) (lf 954849988058611742)))) (node (node (node (node (lf 1597587) (lf 1134993975837884446) (lf 1597587) (lf 1597587)) (node (lf 3691405331) (lf 6493992579054663139336) (lf 3691405331) (lf 3691405331)) (node (lf 1585320401457315920) (lf 8707800059272789360708) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424633)) (node (node (lf 2080514063) (lf 113257751363624) (lf 2080514063) (lf 2080514063)) (node (lf 5302198343) (lf 12617629710) (lf 5302198343) (lf 5302198343)) (lf 7315497005) (lf 954870334929666092)) (node (node (lf 2080612379) (lf 1008919572671742004) (lf 2080612379) (lf 2080612379)) (node (lf 44535523123217) (lf 1071961175657136190) (lf 44535523123217) (lf 44535523123217)) (lf 1693419988130267224) (lf 1008885487810969616)) (node (node (lf 1400875) (lf 9298167932724164952142) (lf 1400875) (lf 1400875)) (node (lf 6510288981) (lf 9002803834970951778346) (lf 6510288981) (lf 6510288981)) (lf 3473695) (lf 109955995041820))) (node (node (node (lf 13221666949) (lf 918821193455861790) (lf 13221666949) (lf 13221666949)) (node (lf 4228276267) (lf 8707529812508821061644) (lf 4228276267) (lf 4228276267)) (lf 1925283) (lf 3506559)) (node (node (lf 1187857) (lf 1135001672419278892) (lf 1187857) (lf 1187857)) (node (lf 128107668971721) (lf 96766955749396) (lf 128107668971721) (lf 128107668971721)) (lf 909391) (lf 113262784528438)) (node (node (lf 10551960982613777399822) (lf 109959216431158) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 114912858284177) (lf 6567806592340562624548) (lf 114912858284177) (lf 114912858284177)) (lf 14020088513050675347548) (lf 954842291477331984)) (node (node (lf 59926672416781) (lf 1004399483054063624) (lf 59926672416781) (lf 59926672416781)) (node (lf 1007699) (lf 9003074050948594499626) (lf 1007699) (lf 1007699)) (lf 3506491) (lf 109959216431132))) (node (node (node (lf 13490004103) (lf 900814488306286632) (lf 13490004103) (lf 13490004103)) (node (lf 8523341879) (lf 7231889365801174908940) (lf 8523341879) (lf 8523341879)) (lf 15369543845) (lf 112163272884252)) (node (node (lf 7674638256168252833928) (lf 7822338316140471222316) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 59928820162573) (lf 765703206855852070) (lf 59928820162573) (lf 59928820162573)) (lf 1657385142991847472) (lf 1135020368882270286)) (node (node (lf 1843361) (lf 1135030259721961526) (lf 1843361) (lf 1843361)) (node (lf 64327135043605) (lf 1062952877159186468) (lf 64327135043605) (lf 64327135043605)) (lf 14093884496544365527102) (lf 86864103194652)) (node (node (lf 8707655931444491223180) (lf 1044957720103157796) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9224371956932425629850) (lf 8707746005082144538672) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3440975) (lf 123153356161052))) (node (node (node (lf 42333143965709) (lf 112155286749224) (lf 42333143965709) (lf 42333143965709)) (node (lf 565315) (lf 104463000387596) (lf 565315) (lf 565315)) (lf 128108541542600) (lf 1144021518340046878)) (node (node (lf 3691175955) (lf 123151745204276) (lf 3691175955) (lf 3691175955)) (node (lf 100948774286038799349235726) (lf 855780696961564720) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 138554908754148) (lf 79168327090192)) (node (node (lf 3691323431) (lf 7822347340931912024140) (lf 3691323431) (lf 3691323431)) (node (lf 974919) (lf 9002803832771928522790) (lf 974919) (lf 974919)) (lf 3375377) (lf 116553870016540)) (node (node (lf 11142328850567661961254) (lf 14161526846) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 16980353237) (lf 130853829984306) (lf 16980353237) (lf 16980353237)) (lf 3318163) (lf 1144001175226744862))))) (node (node (node (node (node (lf 1138821) (lf 7822194193255813709854) (lf 1138821) (lf 1138821)) (node (lf 401453) (lf 15839518828) (lf 401453) (lf 401453)) (node (lf 1040479) (lf 1062977068025610344) (lf 1040479) (lf 1040479)) (lf 3490145)) (node (node (lf 95117487743109) (lf 138546787041320) (lf 95117487743109) (lf 95117487743109)) (node (lf 46734412161093) (lf 129751768203276) (lf 46734412161093) (lf 46734412161093)) (lf 16040960235) (lf 112161125400616)) (node (node (lf 10671546515) (lf 954873077803057204) (lf 10671546515) (lf 10671546515)) (node (lf 8191291231262545068174) (lf 1098975076840013872) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8523817079) (lf 1134986279256293392)) (node (node (lf 126455045701766) (lf 9371900864724097204300) (lf 126455045701766) (lf 126455045701766)) (node (lf 1777863) (lf 9002812839971183280166) (lf 1777863) (lf 1777863)) (lf 3424531) (lf 94561490010140))) (node (node (node (lf 1409392645) (lf 954849988058726430) (lf 1409392645) (lf 1409392645)) (node (lf 29140480991253) (lf 8560036922513145774088) (lf 29140480991253) (lf 29140480991253)) (node (lf 1892581) (lf 134155988795496) (lf 1892581) (lf 1892581)) (lf 3391869)) (node (node (lf 113809185431691) (lf 1144030862041055272) (lf 113809185431691) (lf 113809185431691)) (node (lf 8486430125394151096454) (lf 103364831641620) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 139104127590573) (lf 13086670900)) (node (node (lf 10671579275) (lf 116556286296116) (lf 10671579275) (lf 10671579275)) (node (lf 5436448841) (lf 15570567272) (lf 5436448841) (lf 5436448841)) (lf 17114833147) (lf 7527046280379342618640)) (node (node (lf 1053936882281627786) (lf 9298167936022699835476) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8120901705) (lf 97867943788586) (lf 8120901705) (lf 8120901705)) (lf 3457327) (lf 138546787024924))) (node (node (node (lf 9597689991) (lf 8265096195010743402526) (lf 9597689991) (lf 9597689991)) (node (lf 1414197356559417370) (lf 1098966279404814348) (lf 1414197356559417370) (lf 1414197356559417370)) (lf 7315693605) (lf 107212047826960)) (node (node (lf 10035389090457605750796) (lf 1008900880973873196) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8560226109437932765320) (lf 134150351650836) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 139654017663182) (lf 139651063988278)) (node (node (lf 8191210140627843104910) (lf 1135019264605519926) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 123709085524113) (lf 6567833613938326896676) (lf 123709085524113) (lf 123709085524113)) (lf 139104664527037) (lf 918813496874467344)) (node (node (lf 97318390292621) (lf 1004399483456716814) (lf 97318390292621) (lf 97318390292621)) (node (lf 1827037) (lf 8707664940288851722288) (lf 1827037) (lf 1827037)) (lf 3342661) (lf 1008918473160097820))) (node (node (node (lf 9597722763) (lf 1135001672419213352) (lf 9597722763) (lf 9597722763)) (node (lf 1564861) (lf 7231916387398939181068) (lf 1564861) (lf 1564861)) (lf 15638257831) (lf 13087211548)) (node (node (lf 12013723795) (lf 954857687056285740) (lf 12013723795) (lf 12013723795)) (node (lf 100344827939109294114947084) (lf 792727003643379754) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16577880243) (lf 1135030262339436640)) (node (node (lf 1368227) (lf 7822338331533634011208) (lf 1368227) (lf 1368227)) (node (lf 9003002018649834406084) (lf 104464611000356) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1148555360443678942) (lf 918821190502694940)) (node (node (lf 3288686607) (lf 1004399485335765034) (lf 3288686607) (lf 3288686607)) (node (lf 6510321693) (lf 8781713125362212110384) (lf 6510321693) (lf 6510321693)) (lf 3424597) (lf 1144052852273938460)))) (node (node (node (node (lf 1138823) (lf 86865042898974) (lf 1138823) (lf 1138823)) (node (lf 3288703017) (lf 765699906710355976) (lf 3288703017) (lf 3288703017)) (node (lf 2089183) (lf 15839232108) (lf 2089183) (lf 2089183)) (lf 3441009)) (node (node (lf 918813498284261508) (lf 1008916274136809512) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 117111478853765) (lf 1071944681774759950) (lf 117111478853765) (lf 117111478853765)) (lf 16040943787) (lf 123158389325864)) (node (node (lf 1319061) (lf 1144024264971190324) (lf 1319061) (lf 1319061)) (node (lf 1712209) (lf 11946688562) (lf 1712209) (lf 1712209)) (lf 17114783975) (lf 7822131135164449013776)) (node (node (lf 26940786663433) (lf 1135019264605880396) (lf 26940786663433) (lf 26940786663433)) (node (lf 2023635) (lf 104464745218086) (lf 2023635) (lf 2023635)) (lf 3440925) (lf 927836086473162780))) (node (node (node (lf 10000343173) (lf 1144001175226859550) (lf 10000343173) (lf 10000343173)) (node (lf 1387172460461703188) (lf 96766150443016) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1876131) (lf 3506557)) (node (node (lf 113810124955787) (lf 138546787581992) (lf 113810124955787) (lf 113810124955787)) (node (lf 99135754527527676485877828) (lf 846766899831537684) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1067481769849749676) (lf 123156241842228)) (node (node (lf 1279072873654468628) (lf 1135030259721961524) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 6510223433) (lf 6494001601647080685604) (lf 6510223433) (lf 6510223433)) (lf 17114816747) (lf 927820693310439440)) (node (node (lf 26941055131661) (lf 9372081013107238862932) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101272265) (lf 12617859114) (lf 15101272265) (lf 15101272265)) (lf 3408183) (lf 113254932594716))) (node (node (node (lf 13356032135) (lf 1008893186003435550) (lf 13356032135) (lf 13356032135)) (node (lf 516151) (lf 846766899294666764) (lf 516151) (lf 516151)) (lf 15638241477) (lf 1144021517400522768)) (node (node (lf 114908697059469) (lf 7527172396562072010796) (lf 114908697059469) (lf 114908697059469)) (node (lf 5302231115) (lf 103365100175396) (lf 5302231115) (lf 5302231115)) (lf 7449944113) (lf 954875284275494988)) (node (node (lf 1319071) (lf 113257751363638) (lf 1319071) (lf 1319071)) (node (lf 696403) (lf 8707655926492527198244) (lf 696403) (lf 696403)) (lf 1139548161054572732) (lf 954842293893496848)) (node (node (lf 130303739125901) (lf 122606956314666) (lf 130303739125901) (lf 130303739125901)) (node (lf 1810587) (lf 1071960077219250224) (lf 1810587) (lf 1810587)) (lf 3457353) (lf 1008919572671741980))) (node (node (node (lf 10403045515) (lf 112155286732840) (lf 10403045515) (lf 10403045515)) (node (lf 1564833) (lf 96766418878476) (lf 1564833) (lf 1564833)) (lf 15503777959) (lf 86865915314206)) (node (node (lf 46731190509573) (lf 9371954890327439704108) (lf 46731190509573) (lf 46731190509573)) (node (lf 130305886822541) (lf 882798996190953514) (lf 130305886822541) (lf 130305886822541)) (lf 68727597867093) (lf 138549404860536)) (node (node (lf 88255274378863047984037892) (lf 8265096218100487585864) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9003002017000365523092) (lf 130852890460196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9408965512754617893054) (lf 1134993975837704220)) (node (node (lf 7449485351) (lf 1071979318672736304) (lf 7449485351) (lf 7449485351)) (node (lf 8389369933) (lf 855787295239290930) (lf 8389369933) (lf 8389369933)) (lf 3359063) (lf 900806791724859422)))) (node (node (node (node (lf 1335435) (lf 954849988058710046) (lf 1335435) (lf 1335435)) (node (lf 11879678096) (lf 1044923083607834632) (lf 11879678096) (lf 11879678096)) (node (lf 12986944728738600517712) (lf 127556100358206) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3539313)) (node (node (lf 1171471) (lf 112158239719464) (lf 1171471) (lf 1171471)) (node (lf 8412634141899923931268) (lf 846773496498749454) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1941613) (lf 107213926858796)) (node (node (lf 1777801) (lf 1135019264605519924) (lf 1777801) (lf 1777801)) (node (lf 44535523155985) (lf 134153036365940) (lf 44535523155985) (lf 44535523155985)) (lf 1693419988264583256) (lf 774698303698042896)) (node (node (lf 57727649128485) (lf 954876378753957966) (lf 57727649128485) (lf 57727649128485)) (node (lf 2023575) (lf 7010555475006696325162) (lf 2023575) (lf 2023575)) (lf 3359007) (lf 1135001672419213340))) (node (node (node (lf 11074117765) (lf 9298059819944828796958) (lf 11074117765) (lf 11074117765)) (node (lf 11437512784544503578662) (lf 6493893502061884063756) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1892515) (lf 3408255)) (node (node (lf 927828394321764490) (lf 954857684640104492) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 128107132035271) (lf 8707628896098669903892) (lf 128107132035271) (lf 128107132035271)) (lf 1957999) (lf 138551552344116)) (node (node (lf 1302559) (lf 1144052852273938484) (lf 1302559) (lf 1302559)) (node (lf 123709085573325) (lf 9002758795676143108132) (lf 123709085573325) (lf 123709085573325)) (lf 1711436586065756268) (lf 1134986279256490000)) (node (node (lf 59926403964941) (lf 1144052852273938552) (lf 59926403964941) (lf 59926403964941)) (node (lf 1007709) (lf 8707746001783609655338) (lf 1007709) (lf 1007709)) (lf 3359035) (lf 138546787041308))) (node (node (node (lf 79791760605864921497911300) (lf 1144001175227400222) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1040447) (lf 8707610877302113878028) (lf 1040447) (lf 1040447)) (lf 15906676901) (lf 13086654492)) (node (node (lf 6493974569610265067656) (lf 9298059827641410191404) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8634004080183119200394) (lf 1062939682751217700) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7047094321) (lf 954876383787122766)) (node (node (lf 15100813471) (lf 1135023662652096566) (lf 15100813471) (lf 15100813471)) (node (lf 1990867) (lf 8707664933691781955620) (lf 1990867) (lf 1990867)) (lf 2089087) (lf 1134986279257047056)) (node (node (lf 130304812884109) (lf 1004393987374891044) (lf 130304812884109) (lf 130304812884109)) (node (lf 2056395) (lf 8707718983484380266544) (lf 2056395) (lf 2056395)) (lf 3490125) (lf 116556286296092))) (node (node (node (lf 1155085) (lf 8053489704) (lf 1155085) (lf 1155085)) (node (lf 12685025441) (lf 1098981672567603212) (lf 12685025441) (lf 12685025441)) (lf 8121032745) (lf 107212987891742)) (node (node (lf 14295408773) (lf 112155286749236) (lf 14295408773) (lf 14295408773)) (node (lf 8707854107422429315212) (lf 11409817642) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104664576213) (lf 711647907975233552)) (node (node (lf 1026915284114751620) (lf 9298167929425630068808) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 729111) (lf 7674638259462424887334) (lf 729111) (lf 729111)) (lf 3211529) (lf 109955994943516)) (node (node (lf 7449600043) (lf 129757338894444) (lf 7449600043) (lf 7449600043)) (node (lf 15101305037) (lf 12617924658) (lf 15101305037) (lf 15101305037)) (lf 3359067) (lf 1008893184392364062)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144001175226843166) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92487031301390908245950482) (lf 8560027915313891016712) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8302034753247350751392) (lf 8707908145663846449220) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3449251)) (node (node (lf 43432789811215) (lf 1144027563506122792) (lf 43432789811215) (lf 43432789811215)) (node (lf 13893181639) (lf 130851414065166) (lf 13893181639) (lf 13893181639)) (lf 68726792233005) (lf 107213927415852)) (node (node (lf 237595) (lf 113257751363636) (lf 237595) (lf 237595)) (node (lf 6510223439) (lf 12751994942) (lf 6510223439) (lf 6510223439)) (lf 2056315) (lf 79172890591248)) (node (node (lf 368683) (lf 9371954909019137376334) (lf 368683) (lf 368683)) (node (lf 5973385289) (lf 96768432144426) (lf 5973385289) (lf 5973385289)) (lf 3490079) (lf 112155286732828))) (node (node (node (lf 13221798021) (lf 9298077834343338311710) (lf 13221798021) (lf 13221798021)) (node (lf 1414164371210584090) (lf 738678309214519308) (lf 1414164371210584090) (lf 1414164371210584090)) (lf 1990851) (lf 3539327)) (node (node (lf 26939175854089) (lf 1144008871808237612) (lf 26939175854089) (lf 26939175854089)) (node (lf 128107132035209) (lf 846774596413046804) (lf 128107132035209) (lf 128107132035209)) (lf 8523735119) (lf 123158389325878)) (node (node (lf 10551960982613777367054) (lf 1135017065582231606) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 123709085573265) (lf 846770199440212004) (lf 123709085573265) (lf 123709085573265)) (lf 1711436585663037532) (lf 79172890705936)) (node (node (lf 59926403915789) (lf 1044957718224109576) (lf 59926403915789) (lf 59926403915789)) (node (lf 1007691) (lf 129753781469226) (lf 1007691) (lf 1007691)) (lf 3522875) (lf 1135017065582231580))) (node (node (node (lf 9731907717) (lf 918828887084204072) (lf 9731907717) (lf 9731907717)) (node (lf 69823216672799) (lf 8707628891700623392780) (lf 69823216672799) (lf 69823216672799)) (lf 9003074085041038983332) (lf 113262784528412)) (node (node (lf 3422724115) (lf 9298077842039919706156) (lf 3422724115) (lf 3422724115)) (node (lf 59928551661581) (lf 792724804620124198) (lf 59928551661581) (lf 59928551661581)) (lf 1657384043480219696) (lf 1008922877850550356)) (node (node (lf 15100813457) (lf 1144037459110920246) (lf 15100813457) (lf 15100813457)) (node (lf 102762974726248130400632900) (lf 1098981674178215972) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 14093884494345342271550) (lf 774706000279355420)) (node (node (lf 8707709976289488486540) (lf 14161313828) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1810525) (lf 107763951239216) (lf 1810525) (lf 1810525)) (lf 3457359) (lf 1135030259721961500))) (node (node (node (lf 42334217707533) (lf 113254932594728) (lf 42334217707533) (lf 42334217707533)) (node (lf 1614019) (lf 8707800028486463782924) (lf 1614019) (lf 1614019)) (lf 15638249700) (lf 10939170856)) (node (node (lf 3691241495) (lf 8053506100) (lf 3691241495) (lf 3691241495)) (node (lf 100949364644900102929465358) (lf 936845490254381104) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 138554908754132) (lf 79168461307920)) (node (node (lf 11208507526) (lf 927853681478058060) (lf 11208507526) (lf 11208507526)) (node (lf 581655) (lf 96768163708966) (lf 581655) (lf 581655)) (lf 3408145) (lf 123151745089564)) (node (node (lf 11142328850567661961230) (lf 14966833214) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 16980353229) (lf 12752224318) (lf 16980353229) (lf 16980353229)) (lf 3375457) (lf 774706000816341022))))) (node (node (node (node (node (lf 1204357) (lf 8264916051025648255006) (lf 1204357) (lf 1204357)) (node (lf 3288670225) (lf 15973736558) (lf 3288670225) (lf 3288670225)) (node (lf 778271) (lf 1099005865044639848) (lf 778271) (lf 778271)) (lf 3514795)) (node (node (lf 112709673787525) (lf 139646432886824) (lf 112709673787525) (lf 112709673787525)) (node (lf 97926681079912863791333380) (lf 134149814779916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16846266603) (lf 113260637044776)) (node (node (lf 10671546503) (lf 1008916274136809524) (lf 10671546503) (lf 10671546503)) (node (lf 8781650092566125297806) (lf 11812470832) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8121147447) (lf 1143993478645252112)) (node (node (lf 26940786663461) (lf 1008918474770874444) (lf 26940786663461) (lf 26940786663461)) (node (lf 2023641) (lf 97867675353126) (lf 2023641) (lf 2023641)) (lf 3293461) (lf 94561624227868))) (node (node (node (lf 4630618117) (lf 1008893184392478750) (lf 4630618117) (lf 4630618117)) (node (lf 64324987412517) (lf 9002758780282980319240) (lf 64324987412517) (lf 64324987412517)) (node (lf 1925349) (lf 134156257230956) (lf 1925349) (lf 1925349)) (lf 3416479)) (node (node (lf 87420906365063) (lf 123153356161064) (lf 87420906365063) (lf 87420906365063)) (node (lf 1646665) (lf 1098966279941685268) (lf 1646665) (lf 1646665)) (lf 139104127393965) (lf 112161125400628)) (node (node (lf 86871821664394) (lf 1135023662652096564) (lf 86871821664394) (lf 86871821664394)) (node (lf 6510223437) (lf 15839002732) (lf 6510223437) (lf 6510223437)) (lf 16980599027) (lf 9297933711458680799248)) (node (node (lf 128654337392778) (lf 9371954912317672259668) (lf 128654337392778) (lf 128654337392778)) (node (lf 15101272277) (lf 1044938479052324906) (lf 15101272277) (lf 15101272277)) (lf 3309875) (lf 139646432870428))) (node (node (node (lf 11208302727) (lf 954849990474891294) (lf 11208302727) (lf 11208302727)) (node (lf 16980091053) (lf 10738565132) (lf 16980091053) (lf 16980091053)) (lf 6778560549) (lf 918841536031588368)) (node (node (lf 10035389090457605750792) (lf 94566053494828) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8560262138234951729288) (lf 765702107344224292) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139654017630414) (lf 1008916280780783688)) (node (node (lf 8191210140627843072142) (lf 1144026463994478646) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1008921229322191048) (lf 846773497975144484) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 139104127525053) (lf 9298077826646756917264)) (node (node (lf 130304007577771) (lf 1071979316391034894) (lf 130304007577771) (lf 130304007577771)) (node (lf 1810643) (lf 97868346441776) (lf 1810643) (lf 1810643)) (lf 3375433) (lf 112158239719452))) (node (node (node (lf 10403029131) (lf 1144008871808172072) (lf 10403029131) (lf 10403029131)) (node (lf 12819341489) (lf 8707655913298387664908) (lf 12819341489) (lf 12819341489)) (lf 16040911047) (lf 138551552344092)) (node (node (lf 7748434236364146507923) (lf 9298113870836938735660) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100344827939109294114897932) (lf 801734202898137130) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16846315699) (lf 1135030264486920288)) (node (node (lf 1400995) (lf 918844283200045128) (lf 1400995) (lf 1400995)) (node (lf 8117540287063797563540) (lf 107763145932836) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1148555360443547838) (lf 954849988058529820)) (node (node (lf 7449485355) (lf 1071979318270083114) (lf 7449485355) (lf 7449485355)) (node (lf 6241820749) (lf 9003074054247129382960) (lf 6241820749) (lf 6241820749)) (lf 3473749) (lf 774706000279437342)))) (node (node (node (node (lf 1204359) (lf 900806791724957726) (lf 1204359) (lf 1204359)) (node (lf 3288702993) (lf 792721504474628104) (lf 3288702993) (lf 3288702993)) (node (lf 1826975) (lf 15973449838) (lf 1826975) (lf 1826975)) (lf 3457393)) (node (node (lf 918828891648401546) (lf 1135017065582231592) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 125908377247941) (lf 10738581518) (lf 125908377247941) (lf 125908377247941)) (lf 16846250155) (lf 10939727912)) (node (node (lf 14563942549) (lf 954875276826345524) (lf 14563942549) (lf 14563942549)) (node (lf 44535523156041) (lf 114361827065936) (lf 44535523156041) (lf 44535523156041)) (lf 139654554599654) (lf 711647914015047696)) (node (node (lf 57727649128487) (lf 1144026463994839116) (lf 57727649128487) (lf 57727649128487)) (node (lf 1827015) (lf 127554489745446) (lf 1827015) (lf 1827015)) (lf 3473693) (lf 954857684640038940))) (node (node (node (lf 11074084997) (lf 7600959365160463040542) (lf 11074084997) (lf 11074084997)) (node (lf 1387172460461588500) (lf 97865662087176) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 1925351) (lf 3539325)) (node (node (lf 113810124955783) (lf 139646433427496) (lf 113810124955783) (lf 113810124955783)) (node (lf 99135164195684672269221896) (lf 9002749779680795328532) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1135037413930401964) (lf 123158389325876)) (node (node (lf 1279072873654468620) (lf 1144037459110920244) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 5436416017) (lf 846768000416923684) (lf 5436416017) (lf 5436416017)) (lf 1144052860663513322) (lf 954842291477315600)) (node (node (lf 59926672416811) (lf 1135030259722158176) (lf 59926672416811) (lf 59926672416811)) (node (lf 1843417) (lf 8707718980185845383210) (lf 1843417) (lf 1843417)) (lf 3424567) (lf 116553870131228))) (node (node (node (lf 7305658333200028598407) (lf 9298167906335885885470) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4228309023) (lf 8707601870102859120652) (lf 4228309023) (lf 4228309023)) (lf 15638241445) (lf 107212987154460)) (node (node (lf 114908697059465) (lf 7600959372857044434988) (lf 114908697059465) (lf 114908697059465)) (node (lf 13893214411) (lf 855774099891798052) (lf 13893214411) (lf 13893214411)) (lf 7449747505) (lf 1008918479804039244)) (node (node (lf 15100813471) (lf 1135020364117164086) (lf 15100813471) (lf 15100813471)) (node (lf 679955) (lf 8781442902787499622436) (lf 679955) (lf 679955)) (lf 1139548160517701820) (lf 9298113855443775946768)) (node (node (lf 103915460010125) (lf 122607358967856) (lf 103915460010125) (lf 103915460010125)) (node (lf 2056415) (lf 1098981674983522352) (lf 2056415) (lf 2056415)) (lf 3375437) (lf 113257751363612))) (node (node (node (lf 11476787339) (lf 113254932578344) (lf 11476787339) (lf 11476787339)) (node (lf 12819243169) (lf 8707664920497642422284) (lf 12819243169) (lf 12819243169)) (lf 9076870068535266164902) (lf 900827138461597726)) (node (node (lf 46732801187861) (lf 1135001672419835948) (lf 46732801187861) (lf 46732801187861)) (node (lf 130306960629901) (lf 1044928582776586282) (lf 130306960629901) (lf 130306960629901)) (lf 68727597867061) (lf 138551552344184)) (node (node (lf 125905692565637) (lf 954873080219074632) (lf 125905692565637) (lf 125905692565637)) (node (lf 729171) (lf 134151425392676) (lf 729171) (lf 729171)) (lf 3195139) (lf 94560953106460)) (node (node (lf 7449485327) (lf 11811840048) (lf 7449485327) (lf 7449485327)) (node (lf 6241755165) (lf 1062952878098710578) (lf 6241755165) (lf 6241755165)) (lf 3408215) (lf 918821190502776862)))) (node (node (node (node (lf 1597579) (lf 1008893184392462366) (lf 1597579) (lf 1597579)) (node (lf 1466419) (lf 10738532360) (lf 1466419) (lf 1466419)) (node (lf 1585320401457348696) (lf 129755123646526) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375481)) (node (node (lf 1140973579) (lf 1135019264605519912) (lf 1140973579) (lf 1140973579)) (node (lf 8412670172895966150788) (lf 8707655914397899292686) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8389501005) (lf 94568939175980)) (node (node (lf 972865490509791368) (lf 1144026463994478644) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 53331750412361) (lf 1540256) (lf 53331750412361) (lf 53331750412361)) (lf 13872496543863466164312) (lf 79168327188496)) (node (node (lf 57727112224777) (lf 9298113889528636407886) (lf 57727112224777) (lf 57727112224777)) (node (lf 9076798002143725928598) (lf 7231916403891613597738) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3408159) (lf 1144008871808172060))) (node (node (node (lf 13221601413) (lf 7822338308443889827870) (lf 13221601413) (lf 13221601413)) (node (lf 11437512784544503578646) (lf 6272559594774731063308) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1990891) (lf 3441023)) (node (node (lf 927828394321764486) (lf 1008900880973856812) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 128107132035269) (lf 93468420816916) (lf 128107132035269) (lf 128107132035269)) (lf 8523735119) (lf 112161125400630)) (node (node (lf 10551960965571011592206) (lf 954873077803057206) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 114912858316945) (lf 91270471270436) (lf 114912858316945) (lf 114912858316945)) (lf 1711436586065756252) (lf 1143993478645448720)) (node (node (lf 26941055082509) (lf 1004392885984198664) (lf 26941055082509) (lf 26941055082509)) (node (lf 761883) (lf 107763548586026) (lf 761883) (lf 761883)) (lf 3391803) (lf 139646432886812))) (node (node (node (lf 9740205152082650513412) (lf 9372080983420424912926) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8523341855) (lf 6494019602851450667020) (lf 8523341855) (lf 8523341855)) (lf 16443547845) (lf 10939187228)) (node (node (lf 7674566190327676371080) (lf 9371846803936382615596) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1679437) (lf 1098968479770247204) (lf 1679437) (lf 1679437)) (lf 1657385143260479568) (lf 1008919579315667022)) (node (node (lf 1319057) (lf 1144030862041055286) (lf 1319057) (lf 1319057)) (node (lf 1728659) (lf 97867541135396) (lf 1728659) (lf 1728659)) (lf 14093884496544902529118) (lf 1143993478646005776)) (node (node (lf 6936768500368374268044) (lf 1004399484933111844) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663131) (lf 8781505959779352690736) (lf 1663131) (lf 1663131)) (lf 3359055) (lf 1135023662652096540))) (node (node (node (lf 15944059559941) (lf 138546787024936) (lf 15944059559941) (lf 15944059559941)) (node (lf 1450145) (lf 12617613324) (lf 1450145) (lf 1450145)) (lf 7047028777) (lf 1134996726899245086)) (node (node (lf 116558232961156) (lf 113254932594740) (lf 116558232961156) (lf 116558232961156)) (node (lf 61028197523471) (lf 801737501433020464) (lf 61028197523471) (lf 61028197523471)) (lf 139104664461525) (lf 79167521783824)) (node (node (lf 125355399856260) (lf 9371954905720602493000) (lf 125355399856260) (lf 125355399856260)) (node (lf 680007) (lf 8560081975002093977638) (lf 680007) (lf 680007)) (lf 3293449) (lf 112155286634524)) (node (node (lf 7449436175) (lf 134154580099188) (lf 7449436175) (lf 7449436175)) (node (lf 16980386013) (lf 104465550524466) (lf 16980386013) (lf 16980386013)) (lf 3391835) (lf 86869471985694)))) (node (node (node (node (lf 872488965) (lf 900806791724974110) (lf 872488965) (lf 872488965)) (node (lf 12013813906) (lf 90169080578056) (lf 12013813906) (lf 12013813906)) (node (lf 1013431976714764448) (lf 8707908152260916215888) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3506553)) (node (node (lf 5301739535) (lf 1008922871206674472) (lf 5301739535) (lf 5301739535)) (node (lf 15503794375) (lf 738678309751390228) (lf 15503794375) (lf 15503794375)) (lf 139104127639757) (lf 1135014320024813612)) (node (node (lf 253979) (lf 1135020364117164084) (lf 253979) (lf 253979)) (node (lf 53331750412305) (lf 13154648132) (lf 53331750412305) (lf 53331750412305)) (lf 8523849851) (lf 1134986279256391696)) (node (node (lf 94569476931722) (lf 1135020364117508174) (lf 94569476931722) (lf 94569476931722)) (node (lf 8120901717) (lf 846774597889441834) (lf 8120901717) (lf 8120901717)) (lf 3309861) (lf 116553870114844))) (node (node (node (lf 7231862348606289805445) (lf 7822347315643144585246) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1414197357364789290) (lf 765699906978791436) (lf 1414197357364789290) (lf 1414197357364789290)) (lf 1990819) (lf 107212047613968)) (node (node (lf 44531361898505) (lf 900814488306368556) (lf 44531361898505) (lf 44531361898505)) (node (lf 128107668906121) (lf 1098981673104474132) (lf 128107668906121) (lf 128107668906121)) (lf 1144045712696983758) (lf 10939727926)) (node (node (lf 86441664369572064459407374) (lf 954875276826345526) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 123709085556937) (lf 7010528450110397169700) (lf 123709085556937) (lf 123709085556937)) (lf 139105067245757) (lf 1134986279256506384)) (node (node (lf 11068532859376786292748) (lf 116009215295500) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 614427) (lf 134151828045866) (lf 614427) (lf 614427)) (lf 3350935) (lf 1144024264971190300))) (node (node (node (lf 13490004101) (lf 954857684640038952) (lf 13490004101) (lf 13490004101)) (node (lf 8523341855) (lf 9002776796880513089548) (lf 8523341855) (lf 8523341855)) (lf 16040927463) (lf 116559171977244)) (node (node (lf 82814444134824463330082835) (lf 9371864818334892130348) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 100344827939109294114947140) (lf 855775199403425830) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7852679219) (lf 116561319755860)) (node (node (lf 303139) (lf 138546787582006) (lf 303139) (lf 303139)) (node (lf 102762089264516544363790356) (lf 12617809956) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 115457101795695841518534718) (lf 86864908501020)) (node (node (lf 8707709974640019669132) (lf 14966620196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510321749) (lf 8707908134668730171440) (lf 6510321749) (lf 6510321749)) (lf 3490127) (lf 1144037459110920220))) (node (node (node (lf 42334217805837) (lf 116553870131240) (lf 42334217805837) (lf 42334217805837)) (node (lf 1630403) (lf 8707908114877520871436) (lf 1630403) (lf 1630403)) (lf 128108541542600) (lf 13086654504)) (node (node (lf 1237139) (lf 138546787041332) (lf 1237139) (lf 1237139)) (node (lf 100949364644900102929432590) (lf 1044931881311469616) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 134706416615636) (lf 954842291477118992)) (node (node (lf 15436406946) (lf 8265096220299510841420) (lf 15436406946) (lf 15436406946)) (node (lf 974871) (lf 846774597621006374) (lf 974871) (lf 974871)) (lf 3440913) (lf 8053391388)) (node (node (lf 11142328850567661928462) (lf 13154017348) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 1135030266232471756) (lf 13154877508) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3408225) (lf 774706000950558750))))))
set_option maxRecDepth 524288 in
private def p20185 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18742d78d089a4f121442c4d2585360ac2691c61b0c3a1832642c3eb190934860778c849a3f03bc0964d1d845204b211ccccf04710da61a883fb06d130be203825d185d339e2038ce69a370ec403080db01b20194048803700660b0c68cc393022d345e63f857c8bd3181c2f44d1589022c922c1c5c10b05175e31985d69a2710142828d128c17182c26d4d138972136c2ae860b993e182a688c3c1076a04b2687c37506e608e2686c34d073e03bc27883eb06c133061a88cc098e30d44638460f8c22183a685c28b06c934260bd82388b4b18442d24d078a2a33ee67d8624987f101461f4d0599d61452681c6330c6233fa680c4ef190133fe12a855898f70e8c61884f118f5328620083e30a3e32822f1c3e90bc533f607783eb09e2321267dc6270c3133e62c886070c59178e28f8505069a0e7c27685e299ef14842778536987f30fc09c485b881a216a67ac34d09da0d82679c409075e107a678c40110ca17fc313858b07ca03a465b45e386c2178c2f486270c0e186431a862d0a22155c264853299d7313c30c4ce980ba016400e4c8d8a0a3232640c40107460f8c6404ce5846e218e12088618b5a217e31385b68b5718cc2d545538aa616aa42ecc9f0c2d17b631985ed07012166285850d08811f9e1e08c9a86d30eac1b4476f8c72177630885dc8e2b21643b78715029a1f9c431815b10c1216e29285668e2b1dbc42c885f0fce1c5467283990236101c67447158ede33ac430840918fa107c42d83f50e2a2174677c08f19db01ec5234ccd880e09746664ceb8ede218e08d840710c60e8c674c3e5082e17f4319859519cf09646174c3380f6290a433c507186521961d183e5082d216e432840910c6107c21183f5068a2174257848110b6125c2398c2290bf1dbc42f886719cb0ebc430486790b20e641c4838710c60f946638cc910cd331e20085070a460944650c5591942105a42fc76f10be219c1308859193b093458e485f881e216464e886118fa217c43287150a3e331c319863119a5331e2078c7d10ca0fc443185890c460474097812d0a6e01ec07484eb09da331a64ec40510c60e8c1f284170bfa18cc318825b080a218c28385230ab12f0e5d0827103c62f0a42fc863081e31f443283f10a3e101428382510ab218c431986230a6e14e4276885f09660d0c64e4ce3843230ea670c473092e301266fc3a519bb11cc28c4cdb880a097c64c441387420cb42094cd98a3e326a669c4050a12334a66bc44f02e5333628f8ccd185d31961a88c6499ab0fd41a1841c99a7096c2ac4cd1846e333e30e85ae999b30f464d4ccb8c4e189429c4cc7998e2172664c40d04c2050c1ec8566994f329c2ca4bcd83ee2f32663c85f198b0d441fc836899870d441b44cc185120d9265fc337059e0bca65ec075025d32ee1a883648c0b181c3024cb981c6087a65bc11d025932d6203809b027932ce25a84da996301ec53b4caf821a2b02656c21917e932161a68c84995717fc31386251953148429b4c87880a321a653c6330bf9321e20b85fd0c6616543188c86994b049405181408b6717042d94ca39912178a650c5fd193f18cc3184c9d892e217264dc4050a1209742ac4c998972156a64bc11f0a42101c07e8219049e09042db86270b2e04e264ac6270c49324e31485e506c132462f486070c5a14da2e4c5e30c4e17222f2c61d0bc9323e1a6839b06c231446184c8d880a147c63b855919171894644c6270c69321e09c837f0ab132161b085e50c3a16340964c8388be1592640c537082e310e62186248b3b181c2ce4c7f8c4e162a63ec3f7083d31ee28a8c798c0a181c30f4c778a3e14da63ac5950c661622259c409096531ce092814282db00a40b64c7187f20a241b3446d88da11ac1cb404d82ca11b40264c6f80660242636c44908f906962458069039a0692049c07107b5023e0478005012531ae24581a098d31124232847c98cf115c27d4c6587e60da22e1c06f03450bbe2fd85c285d30ba417783da8adf0a8400e418387520e5a026c04d03050d8e01d83628aa718cc30b40018ade000214bc27d05da0a5a0bcc163007205e22a5c54b0796154a631c27d052d318622f847e839f058c01a81cf02e1317e024818098bb05f40bf800d085e069a2c3c163007a116c0bb457184fa00f422d829481e303c42b8858698b7058c01e845b02e931662488073034912ce1f983a7083912be25784270965315e2bd8c558c66165205bc4530a9102d605a800d016d314e399874d09e61d52614cc291849307e1928473183d30a661384c918511fb6037848b034d120e24187ed08ea20ca2e6c6110b99120e23b84730fed12062418425090128760c7818714390c262058308986f12342614149986e0524165c1250039061614f82a103090b16165838505890d8e13e836308ae0a5a628c5ff189f189c2f14c4d87d60d7c625c12b1893179430e858c988f0f940958415188b162c621c6270bfd310624b895a8bbf0b341704561881a0e5c2b083da8ae715cc2ef4309853a0c22263c48d034d1316263842f098930fe2ac8c3d8b3a181c31d4c3b823a090261cc071034930de0828123029130d6225847a8947128c22044a1894212942204c33843208da352c4f70d4a1a8c2204c3188020e6c1ef8416985f03f409c406b80ce01ac1ed4c2d81c6088a615c15f02d9) (ReplayFast.packedGroup 6 0x13cc6544df398aa36aa65ac259196937c6129813a9bdf00d40ba4ded88a213fa2d0c5bf0b412f765ee835b15750a566618cbb0a9203d422982948c370a14077861a9bd703bc6a540ad824a02b40a04de988e60e9428282cd053612dc17c8ddf0bb530be08d8c2e9bcf175c17d4da9896e147c64f8da90ab6025412581469bcb046c09c42a5854a0e5a635c0fd18d5378e31185329aef0d746bb82e69bc314842e24ddf8be614626eec4f301de2afa2f7c5ef0c3d376e2c48c550bae36be6d781369bb3026c09d4dd789de30426eac43109f5374e12085bd8b7a18ba6e8cdc11b9f31146ac44e189c213ea6e6c0650115372e2318c349b930a741814dc787f233141b384eb050621926e2c3bd05c9370e2f985cb10c9370608d812c9b7f18b46dec605083136ee16685c49b730e1c1ca8116852700dc1494db788f234ba6dacca7082936ce17f80bd09b5331e2848cc69967025405e8cb30615140614d85009b6317743014daf86fa0bea6d6c3110d4933ae67583609b57093c08f8d749b53327c2eb851f096e155c1bd82fe9b4f12142564633874e18ca6d2c28309d632ea6d1cc7f0255341668283609b4300dc14a4d9f9ac614ca6c5cd8b0c7136761ca81429b37174c2c74c6b823e31aa6ccc51f1b2314146c84d97811e01ec5424d958bba166a6c9c37f0a29364625b85569b1f00cc0454d8d9a1a13c468247e798aa327c3f38c2e8c4b189431a4d8b8bba0bf26c4c5050aad17262e4835c8ae715cc3164d878a46361628285589b0712f42ae4d4589d63512168c2d105e5360603280909aff0f946ac811b1afb17f462a81369af731d409b4d79850a0d7c16f8d778ba6179a6b0c3df09e231326a5c3e7050a35841af4d2185f2135c309c5730c25336e2828cc78a3e1562647c49709b1115e22b82948a0312ec17f44fd8a0210a427e4c6b8a46093c61f4c5d877e0bea628c3df09da313620a8c5106c1039e08280e6988f12542a54a1d89721572432c8650a21116e22d817490cb0dec15645658a4a1592352c2cd05f115d628f8cda800300042ba463387e6107a313c0e9198900b6016803106cd0d961a883648c430f8c6a5461d87d634820a4c40f0291186e1a68c4c8c231004623460789ea1a922fdc3df191d17e61d18cc682db111c0b645f787e231da2fac40110c917060b38c5c8837059c6354287831a287209dc40702750876200841a82c3058410e427b84f60a1a17dc40305f50d861a6836086bb0d341ae4419880210622acc4050ab104fe203813e826f101c09b413d880e04f22adc4050ab5155e20285568abf10142af42ff88060bfa17cc40305f10bf620182fc8b4717042d145bd8b8216f22d4c5c10b510f0e30383c28bdf181c2f745918c0e1642000c6210001174e30885d28b0318442c040df8c3a037a2f9c61d0c3517c631385f08ba3189c2e845c58c6617ca2dac6330b6916fe2df85c48aef17ec2bb43c38bf20f0a2f9c5f5078517c62fb83c2870317c41c045ef8be60e022c2c5ef0701037e2c280de882710042094d7581fa04e62038138882b100420a4cc187520fe4660455d880a1572685c3fb1a15320e2068c8299ab102466a4d3d876234f2639c40f18e532e60b48cb88b87059c2e14c5f82ca317a3f6c1670fd906160b28184898f059c263417782c605da274c35509d130e60b38c3881cf0d5c073417382c605ca0bac16302e905c60b18170833f059c0cf44218812108220fc409083d1076204841c830305940c0417f82ca05fa0bec16502f90db61a8836c86cf0d441b3436b86a20daa16ac28105a90a4e13e8292852b09f414a430588160c12211c40908450a9613f82a4834f059c0d341a182ce06820d1c16703450c1e20583068607102c181430b88160c2a2b6c40d0ad9159620685648ad310342b4422382d2088a10fc169043d08860b48220985b05a46164147881e051a0a0c40f0281050e2078142828b103c0a24567881a159a2b5c40d0ad50cfe1d6833e834b059c0d24c5982ce31626b9c0ff022d35c614e833b059135be24b8b269adb217428a4d6b886211f2685c35109ee342a641c50d190535a6205829d072d32962078ca4992713cc649433f88120fd419f841c8c4b189c312858b87e232a220bc3f10802162c20b4d678422136a2c5c5ff0c4e162c6b2c3f1196d356e2798d5a999b046c66645d58c0e1752649c34d07e2324a6b1c5e90c5911fe227847e992714dc0778c929ac317241564ceb99d6146a6afcceb0a2d357605180a7003901b603681268b2b18cc2ca8ce69ab70fc46904d598802105a6abc11b19cd352e1d18d4a9aab13b46a84d538a0e14526a8c5211901353e1fa833505e13536282851f07e213bc6a5c5150c32352631386250a6d351e30c851099af058c66b4d4581d2330a6a1c5290a4e11026a0c33705e1172e30e85ca9a7f182465b85938b82164a69ec1010296018408b4d3b8a32185c318c633080a18c42ac4c7d881231f269ccc790a3134de319863119a534d62fe8d338c6618c464cc52304aa101464c4cd38a46334a644c5091a6233fc2dbcc890b6d321e1f28523023a095c643837506e630fa698c52304a2338a681c4050a46141428c8d030c2d34be28385189a5b17fc313858b025d33fe291840519fd34ae043801c86bf0d341af4d2980f604ba1b2c36519820a2c25645af8b32)) (q (ReplayFast.packedGroup 6 0x1a4c35886530c82129c04686a700f631b433e8475049a29e234bc01500da07a442d85250ad2153c24283871bda02dc75e8edd0d2e129c04682190c861adc65886568d2f086434b406d83d201b41098d2680db216c292856903d2153c24283871bda02dc42c850d07220e3420684ad09860cdc16783db060a3b140364ee182b631f276fc45902e50efe07783be845f13c41174e059c0a11f276ec5250ad206a45e981e91d693b6e0de8b3c9db300d40b84d2782ae09e2642c1e910b60e1c29285691bda153c05b8d2689ef36d409b44a387ca1b0435f839b01de321409684eb18fe17fc20a832712860ff425141e984e607a205bc3fb09ee02dc65d45a9823a1872117cd0d01de17ac2d4822e96d72d4452881bb16d53b5e11d8af483d307a412385250ad22f4c76ac19d15e9123662c848d182f30e41ed4bbd9686089c0dc8bbf0a8a2ef253dcbb317b206ac0d781ad16ca305c0e98a7a9d9f08145ca4ec79c5214625e9c48d03412b3e1278bd28473064459641e983d2091c42d838718fa14942b48ec7047223143c383e50a061c542ccc3a308ea34e46ac423984e2086428183951d9e1c5476a87fd049e36ac07e8afb159e16640c382389dab051c0998ed1849a05ec56f41e99d8e091c0f488c715d7086445c41e98a4a15a442d8395048e3b446398147033e04cc0ce8aeb15b607a41388ae49da33b1c42d82471da23aea769c7a304321eca768c2711d9e3b4447e8883041a05ac5644ed18432093c43a820d15f53aee40c821910512d56495821912b12d1608f8867049e3aea59dcb3b168a2f140d58b54968b06bc0d98b4496772e8c5c881b916753b3e1ca838702e200bc01c81169d9b01ac6ae808a9d9732ec07b4ec9873e33f2763c4e71619216600c801b10b13b1605584c29d8713c47334ec188aa05ca75fc03301ed3af6004800b10b13aee2d6885f04793ae61f7807f026104ce2348c5e825304a41db813288c311842874eb783423ad60ce8bac9d670f8420a4eb184c20b2a757c3e1064e1052756c08f148d3aae01c836c9d532064283880c9d4f00e401e83669d4b060428684690ad9389607e8507074609747518e251ab13a8e69b85fc9c0338046ac4ea19d42126424b88b29d43245424d88ba9d3f0e8c2cc8c550be617f428c84d5043938f671e85fe9d3b0f8c20a4da39b46165a61ec3bd05f123ce19f88f28acf17cc66f44e78442139c2728566985f097461e8c2e9d3711b40c04c71875231c274cc07b14f52b860f58ae09abb00cc01b8366859704146ae8107820a051c0a2810705953a5e42c856a83a700d40e94e9580de131a6abcc551aad3a4e1c48393058d37e66fc8d7485470a8c0548304967f06e459f4e9190220c444094e8f89e22caa746c43709fd2a9655282251599388607e863d99a618f47104105824604140a145fb89e617ea2d0c5a104f5039e09180e69d17047c2908e789d13093c07e8867023e3a1e2d8859d027d3a1628a8cfb0a7916ce68685b310cd3a0e00981a28947152424284a2877f0e6c1f5832900f6105430885ff077e174462782e5188e0d82740cd0d01de086411642fd859a0bf273fc1d903c201a40d34e7d87ca17e26c6c39f1b19397e4338e5f1b5534a61f78d289cf7026c10580c49bdb216c292850b0a9a37b42a74e6587ea399273cc219049e218c4334e77867a108273ac5070a0a1eda739c4bb133136766ce841f070e0e2466445ef8bde14626cec3cd079609846ce8e7184c2159a1d6c3ad1cdf0d142114e6d89da2caa735c2cd0be139a6239890c9ccf0e7c6afcd5f06c139961a184209cc7125c290853890cf03f44334e61886e12b272fc59d0b6135de1f382851aed39762778d5090cf093c4334e5b87c633421e1c3c30c59396624b82cd1a41395e1f484ed192332441b04e55849a06745d94ba184322e82729c1d70fda07825d0c24d033a2e82728c5070a0a258a668c4ef19a1393e27784ed124539267248e511c9e2e4a728c1ab036e2962727c1b114c539265a38e49167939360d581b91751392e0d98bca9c9306b45264e47886213fa722c0391c8711640ba4e41849a09544b04e3f8076318a15dc2bb056a0e5a231c46308c20e5a71ec5d105c938162258e049c77304458acbf5044e2d7a584cb09162918c6318841483a711540e945b38b6617aa0e9c1d302e938e6207840d04c538de1ef8d049c6b0e7c27883e71a0938ce1cf83e709e2141c682435f850a0d7a718cd6318ed38be27887349adb13bc28f8d6d0ab138b6282850712ad38ae28a8e2998f21052713c5050a0e257229dc6290a752c265848227159938961db83b5187d18f62d9863c9c470e7c27683e91a09388612888669c3f23f427688fe99a3341c67b48618a12334431b4237843209442848d3110c208da70ec5071ada334a70dc11d07e204ba70cc3310831385e1d186109b830f946e04e158a0a147c12b858b1916156265ac0fd196918c631885fc8b7716442dd4e13994e37ea69fc3eb1a7e30c2116c5eb0b5208b2708cdb105fd383e27685149c1b0fac61885ff18fe3702705cc950b2d3826105825317b1311e2758c469af30e746bc4df39be61622703c06f00393816224854a9c07147c64945958b2a17f2700c7e70bf937fe14083da9bfb160c0634dfb87be10526fccca7186130f661e855c9bef082c04d80c69beb) (q (ReplayFast.packedGroup 6 0x3bae24581a69dd3027417d45338a3e14ca6f1c5070a0a221a5efc20d17bd27d629089f51bc514ce2998cda9dcf1144229836c93eb101c4fa46a78d4e1572772c0a901b13b8e24e85349dc3161c1624edd88b205da6b6c5051ad93b6e1368b169da314942a74ec58622177a0e2c24f038923e627684ef11f13af612a86309d3f095c6c34e9d8496005201bc037058909162da819d0489029614e80a49d1b109c7464e99833a090a1b2c3a906c939e601681169cc733ec1b944d989760bf430984d893db0cac25d82fd0c2627b217ec4bb05f9371629c83b51b89395e27784970a69194e13f8353072d190632984790c81392e1f084129c530204042801c9ae70eac0798d72976b31b422489bc94d729ac1ad8a38972f2e5c0dd81ad17692e5e5ed81b5172d013e081804e9a333b040b984590a910e161c28d189c270a840274b7780c232c45bb4de185920b0c2268c6280c7011401580628cbf18d442f82408caf197c330801c8b93196432b801c8a27172415643738a260dcc28d4d85896e15743b782fc93eb047c6f04405873e27d202dc10300b6045a1ddc405193e17b41dd8d8487130cf420e838507120c141eb814086bf0f9c1af4e0187ca38022ccc5070b312d1610c8b449c1b0fb47314dfb823e39e266ec3a119b935861d18d609a970e746a5406d87be01b21a7c1ab1c95037e1a780de9bdf117c6364149820205226f6c02f02e105b6037819e82bf057c0b641c7838e106a2f1c4050bc508fe1d3823e9b3f0ebc7704d9d82aa3672685c3a91a1535de1cf86ac9a9f03bc7064d2788260cb4301860f09b9341e0ad863283070d440c14cd58a0a341c63b46ad9ab60f04649469f8a461ab234cc6990d3e126c3694c9199221aac27686b4996310cc215847c992313c427786e0991f13cc6484c858736395a635c5090d251a6624b84990d3114ce31a8c950a65314616686ac989b18d464a8c76985709f41408d4e974f0e9c1f98cba944b0a0421c827f08660cf45124acf86822b3a599c27d087a10ac1d584fb197527d627689f4944b130418142d389820c2a143c18b05a60a1c599819314492dde13e827f07620b1a5a5c2570ab20dfc09c4acf84fa09fc515c06107620b0a169c18b14562d2c0c48b76838b047c0e28138814b0294169830493eb0fa46cf836093db0cac647423f87e60d9a11ec23f078208f229ec20f13d914d629a83b50a7927b624c84d893cb0e8c62849c581fa04da0fbc419194e04ea032c06513ca27b40fb89c4852f276c4db4037806e114c14b49bb833e06840028ace8927124c22049b7936e26ea4f4c167034610e400e49d993ea27a40dc89d8959f109c0ba49cd939a272a4e7c069033d27364e781ab13992a962278dee93b711940bf49bd885e12b24dbc9b7137a064c4ed49b7832a26da4f5c7af04a21f624ebc2bd00c526ee4eb89bb032e27aa4dbc199136d278e234817e93ab01240be49b99372278c4dd818913ad26e64dc8187031a26da4dcc9b90326275253cc0470301270e023817c80cb01944e14a2188ca060244ec40b081a22724f3c0a11131227625d889c93c3103c510840d081e1fec12c8886938f1424635455b8d4e156a44ec4b91139270e4f381e5138d0196205840f03ce07b40f789e11386012403280b89443094412b87ea9437046c1f2812a846b0e6c6fd4233846a0dfc1194a19804230aa2dfc48b038e170a2bcc5bf0af1216e1d7815919a921661ce8d76862f0e8418b84148d8f0e8474e46b787420872358c0491d491ab618e84b70d4e155c1b9837b082a36c417c46a78c7218ec2ee860505f20dc420a46978756017407a81168d270e8419686308d07298c5a381bd179519fe0d381d68ca711d43ba464188e61dd211cc47310d5062e0c58195031e066450c418b8472065c0c58a20847308e450d44e7974e2d640d58bc883d32d6453881b7179100560f4801509ce2fd2303c6070c8229640d98a4c8c8306d476d460794e62d6c0d88ba88a2f062c0c78b468947005c0058090877f05ec38a41fb8dc611cc363406d8736313200ac1e910b6142c281801507ba0fec1fb806d085a13fc0fd86b10d5a0e362cc867c83f7058c10b8e3a80db01b40f48bfc80db07a4036823b175907062c18608829305340a1406d83d200541fe83f707f60f7442d850d0a16140c292856900da09e4693814d1c0a052460481c108ea086443f887b0ee61c641df888083832d5475d8ed3023608642518952829305240fd81c10e66244c5aa8ebb124a0cac6d581c58736384a0e0c4750fd2071443941499c0a07043998ebb11fa052443a41c183821fa44398869038b36ac1278e9f17b107062cc8731102e23ec0a4c211159d01b60cd81e9002a0ff41fb83fb07ba14942b484b510b6140c1ca820117a6084c0e281c1098e00340028013002e01bc07b814904ee2a9403641fd874638a428b41fb91fa11d4434406d80da23d4394880d0f32094c74c406d80da3aec40b85990fd101b66d5824d0b36169403640b780f60322036c1fd03f6026c0bd8716802b07a442d85250ad2153c24283871bda02dc42c854d0a1a140c1c6840d002a3214008801705023b841ed8127029a060403682190d821af4341865907ca1662036c50d0c0e3b4433f401580da216c292856903d2153c24283871bda02dc75e854d1dba143400a86970c0e) (ReplayFast.packedGroup 6 0xbc22781769f2f05ec1268b8c9f2b23ec0bd88729f27217c11e4f9186ae0d4407b4f8f8a0a3e3629182550d2539e61d580f51cf1138e27182209f170404652814101b2048c67449c5823e27127c4ce5300723bcc0bb81dd084e3e1e03781a69f0b343407785eb0b2604a27b2c00501651a0e3418f6485630dd41be82b09f0308640b58b52843b0e8c10e43a78b12188c6b2858b01d20e9a0ffc17b03fd1a0e7c08683036e29ca7c0c1bd0372298a7b2cb5b1f021a0a6ddc48f03410f262eb8c551ec90e4e1f0832908310e2620183e11b75054e055838902a60f241e68305072605025c5c25b02f62e2a7b5c21f0442003c21881809b7b36f46694f25873a324a774c3a31cb53b366d58ca71e5937a61f28d589867023c6194c5d87c610621b8c31f18ba17f41b8449187c63da217ec31305f90e260a9838886bf0e6c7b540cb873a0d7a031c0cb00c5016e1d8805a80e712440394ddf874a377a6e3c3a51b8d36ce1898de899670c846d940bf817e32ca71bc3511d990a561fd82949bd70e7c71b4dc3874a370a6cac39d1bd5186e1ce861a99570f8c6558f249697047c64f8c550a462d2a61fc0fd187d0dc604e831f1f0a08741db83b306e204ec6ca8ee8934326843f3894c9efb1f9c7be4f85863e106462e85fc9f07077477981d69f0306ec5264f7f89e63572647c3e30736323a7bec5fd08310bd6140827d05e93dee28f85389ef30f8c1ef89a8987f142461f4dbd9b7a18ea62ec5d718aa027409e813b06fa317263dc8f518f624fa052c33b01493dde1f18cf69bff12741724919863a24621a9c3531bfd3c0678089969eeb0cc410e41838a06060a7b9c47309ad3dc6215843d09fd0c1e16783069aa713c46a94f6f988614e27b6c8f912aa13c447f4f6b87be0d727b4c5211ecf126429c4daf8bae31541e083bd1b5d0a4614883669be3126410784dc9b93047c6f84333859e0ccc6e44f65813a36ba6f8c09b1be13d8e23a88849ebf13c47af4f6182d62da27afcd0d189e18641b945958b2a10527aec3e51e8e105279fc2091e7d349e2398d269ea33d4431a4dcf87ca373c50d4f1b89e23c6a7adc46308f933ae1d183df09e233aa6d8cdb108293d6623c8f578a4634ea7aac2591a4134be23a8d2e9ea7141c67342fb80ea0bea2b8ccc306da0ea42b84f5190be090a229c45318c53d3e56c818715c53bee0de8b009b5b3bec4974b1b83da2c6a35bc29b0d6e17f42eb8dac9a77141469d4f4d807205c250bca1715b206245714f4b81aa036c19d80b8805b0ec407a802c85f7035406d8095061a0bea1d3c4eb074d02261a080889e873d0c6db4ceb88ea33aa6a4c52107d235227a4c5f31aa53d1e2ff8c7f1b813d1623a85071a5e3d0e30b85ab19cd3d0678a8619192a395a157c29b061e0aba69cc4971e31342623a85071a71339e07e82591a1111462298451197516be07e82590b5e339a79fc0a10c253cf62e785d71e1d3cee1f8849d1e6633e429c4ed79dae2c3279ccc9519ed25a6196831d12d13cde67b84791cc5383e1cf8e0e9e6b13b478d4cfb873e0fa42768d5319f632a26dbc3a51b6d3cce1f7807f025d315e62b813a9b2713ac6c940f181ba03c22d3c42b003903c607885a6951f027405a8a8e8c2712ec3094f3180f204ba6aec4990a6902366ae808c805b0a340168d5d1d4e00fa797c49707e201ec195812f1b8b163c2c985d30c5e3712170c2cd1b360b82796c3a31e4933d61f48cf49e5713f46d28b2a9e533a2c3d84f17874a11cc14d834d0bdd222678b862889c311d423988888113022406d43d5866a1072178c34509650a3e27e83d50796138414782f09e4f0f541e58cc105121384178c45105e13c961f18d589e470f8c715c3a31c553c862f983728c27136c30982fe9b270dd46c94c6786ce319c6614f1f8c1e18aa78ecb07142e064c56c4ddb813a0b346ed812e9e270dd4789451b88e60e942f9851b06f6337a78dc3250b9918761cf84f10c393a3e74787a48c3b046c30e4f0189e2247a445c4731115179e14285e68b9b0f9c14284730b99179e1cf83e706b915662f085e7193e174c780855890cb2194727892c8b9b0e942e64f198a0e3a126f0c29d06763782561cbf7158608945b248659c9e13c44d245cd86ba179c62785cd0c32219278bc5f31e2b11d41b94f138be6364a705ce0b1b553c2624b849b0e4d319621284c2874f0e9c632456f84fe15ba6d2c4ef1e11146e2f985cb0a3636941564c5798ae03124fac2cd13e93c46276853684bf097c66d430986760c22787c31301420bf2690c313014204fc6ca82fc8c1b135c690860d06f6377a691c3731a46135a1bbc2cd0bae17141bb86a49e1b10b421f84fa9bab10946ea4dd39ba632a2776c4251dd9194e219843d0a1e194a785c42b086611ea784c4ed12510b4e219827f08720a041694f0781363a22782c4251c7d3c0e2838d05873e3412780c3bd05c13bfe74589509907320c7024efd884e10bc23e4ef7807205da69bc46318d911b62398ef6809705f40bf804b08d9115e1d38c6508ae08fa150cd370c2d01ce03981a683070a840c14e6188523982173cc5907b50b8e17183b305cd3bee72f895c9df3095c127895c9def082c6894ef5842211d426e488b88ea222a11cc475047133d61cf8cf49de711540bb4ef18896375423e4eef889211ec776c42f0951)))) (q (q (ReplayFast.packedGroup 6 0x136402782471a160fec3558363027e073414b804901510a5e081806106a20ec47098b65019a0b246368def08c622744f08e3913f104fe0ec85510a52069a054c04b13c60192027c06102ae084c6b981851c5215b402d80e900ea0bc404480a9009e0b842d887cd02ae084c03080891ae6061403a8e2900b603a42b680a9009e0b842d882f1027e0fbc1f88988827f055c030821301120bc40c280751ae638a402d80e90ada0b84054804f0b62046c14b81310b1231542d5813e852f256c4a083f1052e183209fc0fd04b204fc7a989e68c1b252c1668c4105c916c61d185b1023618422d8c5b107c20e8c79f87b50f5a1e6405082cd09de105479185fd06f6379a2ecc3a31d8d16c63e4879d0f5613bc2838f2285c3013c054806102ae084c6b981851c5215b41d8805b010a02042b780e900ea0bc4044830d01b20b2404a847105c20e8c6e785b10a0e146430b85ab0bb20c447a987768bb33d4c3bc45b18f5a0c443d545ad8f920c443e84573823635ec50d42e185c2256c45487dd04b23d4c07e811b1d0d0b8617088810efa03f412c811b07e2368c09f42e188e20b843d888fb02360fc427781311e421632170c0fd04b23d4c2d8859d027e046c69b404f815201840ab82131ae60614714856d0762016c04280810ade136403a82f106a2022402782e1061a036416482c3009211c41b18573104e205c42787f502f613bc5bd8b350326289a2b9ce910ae60f8c27783731e7218622b9c843062220f2170c06105c215b619d8ee485c30b84184c839102e213c69187f485c307f41f083e507c61f220fec2e110221fbc41081fd10790b8618482e1059a208c40987f103fb141c277847503f90c261d1882b1a121fe2170c3a31d6617fc2e8849705c902a61d8806102ae35cc0c28e29010a02042b784d90426022405442979b3604c2146c3e514360a2e63f85ff0831060e45688951136229c1f686208153055c02d80e900ea0d4403083b1009e0a2c05489e30092012c0bf8309078a10242328dd5197626dc14182968153040c02d80e900ea01841d88e13012a033405482c309660a0c14b82e11372060c14642e1928625644a6831115a22bf40c98a12852f22b444a889b0efe229c1f6831105c23702146c0fd04b2339c2d685b10ba2167409f83b702361f3c3ed8ec50f8d013e20780a70096013a145c15702060d4403083b10fee20a441d817b05160a5c025428b9c26033405484b3108221341888a231662064c5ba418582ae01846b9821301120ec406a80db012a0c341a2833b18f20a341458265043e0b2c2b9818513aa15b43fb88291d7605ec5c3456d8ada220c129838c8adb01840ab821301b60cec1a2830d01aa025404480fd1ca603a402d8f4b00de076c7768c6d050e225444d82591c7906161d88edd0b0e05dc26c836b197610942138391030a03a41e584c30ada39042ec8e5306ea0dfc07e896112b232844af45d990aa1fdc41484b9171515ce1d88d730516099404a835106fa15cc2ec850701f20dd4306891b001a05f47cb499b96ca076a48dc56f003a136402482871372118c778460d8fea1fa472d87f885173e0c037856f09b2078424584a905163bb463682c689b3161c0bb844f058d0df61be860d1f2a1f3408d84d904b2266a26cc4d911263d5444c44d98a0e136448884ef19ce154c78a44d9892e348c48d820909b1348e2778f408f9b1f743d087cd0f8a348c3be4f9589ee3cfe1d18f3f0f921e04684cd091d653cfe1d1850707c63c8c20a84ef0c021dc42f98d2e8c1b3cfc1d184f70f5a1dcc3d587b5097611d416684970c193cfe4ad894b11f625044408d2389de12ec24b84751a450df607c837d01fa045c0748f9512963cfc4404f959eba1eb43b98f3f88ea3cfa778cc6d08fa109c2278f8703b50a3603083b1051a1a5c07a836b1de23a4a27bc11b07460f9427b499b933634844c44f5d87463d7272bc3a31afd394e72b894312b20f841298e529caf09646c2899f0fc2263408d8d209b0b148408f89c50b2e31fc42f824116aa370476945d98ae617647ca88428bb3395c6c288110bb232547064f95909e1db441e83a307ca36c66d882fc9caf141c2778f230ed2148408e8219049a33922b9c8211046203441582fd0ae6395a729ce53023607dc4a58d211281394e3d687ab1c7b047c6904d8590220bf44094d379d121e820fbc11b03ed31e603081570426035468583fb005a091c0bb8e52982b0e8c07e8c151afe1e0a60ac3a304ba38043bc8d850eed2d964dc8d37050d1aae03083b105860b1c066847d08ca013a310c2cd0622125c71e841883830e4c0e080c4871b28cc1388bfc82871414283890080bf0534080840f04c2050c1e98c15070e017c00a887711fe012c7cb405f982a0e1c6ce814d020209840a183d3081e017c47d824d00963e545c6405f98f20fc460a850316ca0e342908c150a062d940a6810104c2050c1e680150c4213b402f8b330d55017e5b28c79182a09841f8814d0202050c08c8c73020a0e8c2818d590bfe180463f85f3025a146407482391b72016c02f801c846308c458e4c7984c21e643b889d51f2d30560a68101199114461d18473082631e42884b6582020534130814307b215a409988fd049a21d40bd8b8c84632b8c1188b0c8b4f058c2d3817694672f645c6818f031a061c60a8a3316ca) (ReplayFast.packedGroup 6 0x3a40d384c7084e10bc247847d0ad20a1c09f83e500da02a429088ac80db0e8c6f1806d10e23344451406d93ca358443b4037876201840ab8019022e084c0428039000a022401b8c6d085e3bb4123867e806f01841d88157022e006401d82c70722000c026803904260a1c044804f01d2021406d830d067600dc24a800500da091c7a58cc901c614844568897114621dc7288e3481c70f9417080a91ac20e8c4528d4d114501b603083b102ae045c00c8039042602140028eeb03ad0136026818108ca0b1a01bc037050e2d942248c6d078e0d541e88eed09fe091c2a640378efe1dcc3b8877b1c661dda00cc157009e01841098089076200640c1806d006e12942298ef3058a0b1c186838b009a2d9409f403780da060c00c8427084a055c030821301120ec40278de1022e03a45bb800901ee003c009835701c200dc0c082d5042602240718555026e06140e681430f321dcc67587ae839b1d9c3b283e70519061619381cc8287050c3e18d610f39050e12e80fd0a0a0e8c2aa83e11d66050c2fe8475193e0eec3bc8c1505ee157209bc7b30f8e1f3c3b5825d0a120f841668327096e1a9a071c41101c614c41ff82f1081a0f6c28e8137190a1e7c3b38e8b0f5d04de3d18c8f0fa9038e09b80e30fc104de07185ad1e7e1ed2071c2971dba0e3a036c06102ae013c0048b770762045c00c8427030603dc01b82130112378400982d5084a003c0c080e9046e10341b1806d050e3b742c38297058a0c34071818480db01840ab82130112013c00c818307623784213811701ee004c16a800916ee00dc11b840d06c603841ab80e9082208c476e8587052e0b141ff830d07b601b428e807501aa025409b8405056904de1f28401023610642fe85ff18aa04dc1bc837f01fa17c44418c7b059a21f2118c06102ae084c044804f0032060c1d88de1084e045c07b801305aa00245bb8037046e10341b18425001e06040708357085230b40748411071e0ffc27e845d164e0b2418682b30ac210147ae8231110510163fc84970fdd0e3e1238e7e86c710941d8811701ee003c0c080e106ae0f940748411092a12942298ef316ca0ffc16283db061a147415a8f4708310b8643b8871080a21d215ac7f90fee10143f9403781c2084c1658141056a09947c480cd006d08de00c842502ae01841d88117009e03dc007818100260f940c18213011203a411b83a3051a038c6e7428d851a0a1c2c382c5061a11d40a1428d9bc61fcc3f78e350fd108de00c842502ae01841d88117009e03dc007818107ca060c10980891bc203a411b809501b203541868075051a0e3a11bc3e500c20ec46f08157022e03a411b82e1023601d406d830d083217f462a89a11b5e04dc1bc80fd0712250a15ac0e10026084c165814104ca3e240d380cd1dc2076211bc3b1107621043fb8847059a0c44143823509b217f414c8de68307055c03083b1022e00642148427084a084c044804f1bc22ddc004844f0892112c22680f7001e004c1ab80e103020b540c18237056a0a5c16441438bb20d8c0a1438f90aa20ec42082cd0d3d0d8e2ec8d611c590bc63c187d90fc633ac3d342e19b9e0dd42b942c981b20b5420883ff07b614bc75880b8839b0c743e04185830a0f940e689a9130218844ca42378762045c070835708e20b0c186839708c20a5c50b8236852f091c2a5423786ae0e5c281841107fe04fc2b0810507ca176411b4183881a12fc4f88a070996281200cc15700c20ec408b804f0426022471f817700320a7c16382c308e2119418682970592118c20689b90efe060c1ef83e111210b261ab80f6852f119423883e501ee0d5c231840f081a26e40c1823790ea22846a787f68307378c2ec401982ae05dc030821301120ec408b804f1bc203dc00780130032091c1328105030507f607e82368307055c03082130112013c0c083b1022e38fc074847d050e0b14186806d01c701d47a540a9912a226c62888ae80db04fc20881828033055c03083b1022e013c07b800f0302038c0708357002605dc10980891c7e37840748b770012006403a80a903b207f46a184a108fa2d9416282c7061a03341c8838f028201b20fec15702ee084c05481d900c20ec408b804f01ee03840448e3f06ae10441ff847d09520b1c2448487071e0f6a054c15700c2084c04483b1022e013c71f80f700260d5c07080e30032003c0c081771bc202a20e6c3e5073608d46e785ff1032214c64a8df48153073403a815700c2084c04483b1022e013c71f80e916ee1044004847d050e0b14163830d019a0e441c78141015204fc0c1c183030b0f940fe811b1c2d04fe3b98f3f0efd02a66a1806d09fe152a036c43709d20b5427583db07ba02a409f806d114104fe1d18e2b0a0e373c3f540a98ee61dfc781877a803305dc0ab8061042602241d8804f1bc22ddc00481e11f0611f424582c705aa11042548391071e149c274854307b50026027815700c2084c04483b1085a10d4004801918c602a407b81168153018423e8e928103141c2d7404f80c2084c027815705e202040b18165086a10b4345847d050d0206027816302ca10d4216816902ae01841098089076211f46b882870d0e19f4340868f0d0a0c4c28383e11c5613ac2778691048e2c22027cb7702ae01846b98351042602241d88185010a0204714856f00b6)) (q (ReplayFast.packedGroup 6 0x110662a8de482b305640a1442d8a4633fc213c2550c6a217c1174315823601ec18a8dda880b01ec6e48c751c350c461258dd8838b0f8418881c4880309546c143db860213121eac44f1eb50eee22c8ef683ff081c0ff43a998b2122c60b439188ea359a1b1c37906c50e3e412881f105613b42e642df85be1324156438b820205021c4c09f0c250906283824119ca3c4c2dc437d89e626021bdc37910310d8e1b1881a85fb324417e437986f2214c279884686f313bc278884886c713b440a434f89e622b2184c30915910d160da8b3886132b940d88a4085e3314c178823685fb1b7c35984f30ddd0bde27684ef10290bc62768e2e85c30b84726834f17250b865a38b5b035e2cf216ac4ed0b16358c67a42d180b2018408582a485930fac68f42c7897a027c6c58556858b175c64f86a506f6155a161c5050a210ad61fa83d485670fc47b342a9991638320edc5b503b50a5e6218eb285130f2c04442378e5e1cec11b870d0dfe04743a682970e96367c6ce874f0ea21484144429783161d3c0668751051b148c144c251046108de39d872f1cbe1d32118c2190cbe334a117c11d1d3107f64fd804b1719076e2908e9883a7148461d41cd84ca09c45ec41c5897a0b342ad418b8a0e3ba20c4c5211ba5061629082191ba5060e1888eb3071217f20b0cee706da330c17683a91b41054e16c82a904f5050e1d78422827f08941148ad6826f046c2d7410982122c0c5708a8c821304240f781f915b9042654581ed1511040e0458067028103e607c8aad16ba08a45a940f981f22af41138abe81f308ac1128bf281e7137c0b040e3962e2c741338b0681c3056467940cd84c20052051c5bb026102260ad8cf2810b0cf40a9406d80c20ec41fc828918e20d0401682c301e615bc04182d080b73b5c58e404f8312064c5be404d95520894586403f96be2b041128bf4806f003c00980b28013000c00780f700b500165bb80190012013c0ab8061042602241d8800500ea021401f80e101d2042407b800f06ae013401b83ad11f624ac48889230a0e0f9c05188170596092c03640a3806e00640ab821300c202240278009000a021403a803f16ee038407483ad1222248c1f388fb1256141c1d880f7001e01341ab8109049e01b64958e231a0a28cc49684eb04ca152c0e98b64806f0ec4030815704260224027800916ee0014070808501ee003c02680e9003201d401f80e5075a00dc1658265014603344ac8b5500d9028e0518940806f055c1d68019009e01841098089006e261c4a087c5107216cc4bf403782ae0014027800916ee0384074821300c2022400c8075007e0ec4072803681c301841d8805b022e03fc71440cd876201840ab80e51a7a040475880f71c4e003c070804d0282033407183e709e2399c2388ee10315038e4a880a3843201b60bd8b7e806f0eb40428213011200dc05182cb04ca038a01bc3ad010a084c75880e3048e073c03680f9006e2d5207cca2f178e064c5ab40e394622f445fa81930432038a01bc865006d01b60368844806f0f9c23a8036814703e40518e271c6a254471089a6814725644d881fd0fb501b64a889a31d16269201fc3b102ae39bc44f8893114e1df443983e701de343408e8c4a800b0064109815700c2035406d8095068a0014123803f0146055c1098005048e09e4030815704260354002806d048e00fc131406d848e0ec42928c831f1227541c2806c81cb087c65c80e5022d03e6413884d1072211442885091c69038e4ac87b1045e2542036c2c70b0e0a1a01fc21302ae018406a8f891a79001603081570426036c1a280d5012a2ddc00c800901120ec40368d3d00b60e1408b80ff014600fc26c80051e9500fe01f817d050d00fe15b80a9007e381c0ed40a38fea038c453406d80c2055c10980db068a03545bb80190012013c04483b101d2042403680a7014601347c482650596052401c83d301f2266c44f88811126229c719887281f313f40e581a7098e109c217847d050e229c4328c2880db03a403081570426036c1a280d5012a0064036806102ae084c06d834500320224184806102ae084c06d834501aa0cec186809501120ec41be404d83023c1402640e391023a2443940a99dda31b2036c84d135e25641278d84806f0e7c1b08d5f0bca141c3148ca912b50066004804f02ae0184109808916ee006407c810101fe040c71480d501b60254186833b007602a401b80e300da20ec4208847073636c2036c0db061a035404a806c81c71dac3e387cf026e1f8c00a824b1c7902a61d1815700c2084c044804f00122ddc00c810301fe38a401d80db06760c3406a8095020203e420a85fd0bfe180462a85d7189e17cc05480e309ee343409f8d2f101904fe04a87ef05fa1fc2071c3a301c61d6c697876081c702544e287ad1e1e1eaa054c3a30152395c3bd8d2f0f5d02a63f98d2f104900ee1ef83e107ca1f0a01bc0f9020200ec01b885280773de401d406d823635f420c403b812a040407c806d0f6600ec3b5406d8a42100408e806d107621044238e0d059a0d341e1406d807635fc1cd895280771484200811f138a165c62a85fd082a08d41b789811cd6265201bc95f038a26a200cc04f02ae018410980890762045c00c8003000a021401c803b01b60c3419d804d006e07840ed824704ca01841d88157022e) (q (ReplayFast.packedGroup 6 0x17f4301860f0bae10e421984bf0872005c0d384bb09b60bfc0f28bb886430f3c05c831d02ae2c8205cc0b9079e0c842db45f181d213ac2e845b79b3e17b433086e1023a0fc46cf86e102b602241fa89d107861b321e8c3f708120f42190cd9f06420fac1f486668643367c0ad834d079e100c2db8667023a1a543798613096e364431a86370c7217c42e585dd0c1e0b34369833f10b61b2419086488d2b367c6ce867901121b0c07e824f07ea348436945b786b210f42158d9f09f20dde276815b165502e61e784bb0cc602e437383f10a4204741e784030d2a1b7432f86cf06260ddc2db46958cc602e43738521073e324c357467189da1b7205cc66301721bac3578c890d7902e61e78439002e10cc00880cd0ce2130c05c84bb01422a72348cc8b0a71060e64a8c7f07ca04742908e1b030614e416e89fe86a703341a9468f8aae1b0a344c26500291a1e2b58d550d351a1613081488d0309f41b3836b07f613ac6a886c28ba30fc46b285930c5e32a216fc31d046a18042e585ff0ba20f7c1d0829b059a0a1416f86b68787148420182cd078519fe08086528cbf0fe4599465d8a0a148c1d18ebc8c4b148c6c8423f847e39145d345c78a6e32546a3432186420e94239829b0b8d09a66018269164118866da8de48c27148c29086f28c23047c6fc460d9c1e13b46a486188bdb0fcc59943cf879e1aa21e8cd9d06a714941a943cf879e1b541e88d070dad0f4621e842b07a213ec1fd86d904fa0eac1b38cf10cb90f4613e83d107f612a21e8c6d904fa2e9c36b8e5d0db50f3e00d843d04461b64219801106b213c47b886bb04321a240c0817b17090e5e1e883cf072d0f161e283c708c5179e1fd8cba8b9b0cc424345c588060b342e285cc8b8f32cc692458581ee000c7b2452f99b613b4312438184322c32157c403061e0a6c1a683e7050a16142f683810ba2171c2ee82ae877f11e469d42a182f609345c682651711096e0bd8b8e84631c540bd82310022006c5bb86951e161a740be821f08ea08645c142318e2a08c40bd853104b609245c4425b8e2a0404118817b0a6205446528165020e09ac0bf89d502fa270c7b5824b04c209947c584251baa050400180d502ea04640488e3b0a5e0d0445e85e7116108c60a8856b0b6603341df860d0e2a096c308823107460a846974231846222e2308c8b70463047429182308c1b0efc2d988ed11960f94207824d0e2a08240bd860d0826235c1d88061039a22f4072821913e6012c5bf460d8bfa16ac465824d02f608cc10c88bc862f12ec18b829b1c210efe3cb82550f0e326431b8ccf0f0a08641df82328bcf0e942398f568bbf11cc69d454b8656152a2e7c29b063212dc61e8d888b770a6c6ca40e187ee03822d9cd9f0ad515762ae83928b5b13c42838dea8ad723bc46487150f2a15ac47583e50b3115ae0ad88bb0b5a0ebc2b545ad90b6237447782fb1e3618cc473456b8f2a1c9c20f83f519de237217dc5b3067e367c25782fb0f1635bc3ca42fb867e0eb40478d9f05f616b467688df1b3a050c4018339151e15aa17dc33f075a367c25782fb067e0eb404785bb19da12dc46082510ab622ca2ddcced067e16ec46c456b895e23642b588e0858b0c4c24b851f1ef612dc16286228b9b173c17245bb8672050a1e1c3c31c1916de3118e0c8b67367c46a878911a616cc4008d9d11ae16dc3118c9f19a622fa2dbc3f119ee22c22d9c7891b3e23541f888d30c66050c67988d107ea0d3427688cd095e125c2d9833d13ea233a2d9c8cd0f12365c39145b187ea0cd421045af873e13b478c456b892e15aa2d6c4af05f71c947848b26855f0abc02882fa8b2b17b42f085e68aff0fd40444573867a05622b7c48518ca369a2b6cea71c85144e1ce8285061e0a6c289456b817630ca2a5c11b0136152a2b0c11b1b8231d409c455f89e208b22aecc451a51156e28485231a6216dc2af455789e23a02116cd0d01de08b22a8c3e5023616522a5c20b00f6315a26cc17b09b1150e082821f170114be2908aeb0a53218c119446b82fe278c235856a8a1b047c04044f782fe278c2868564872b051c0a2839507b239c2083c17f13aa05f42198003020d136610c824d17010d4e00b801b024e0d4a18ac50701de0c52264c26d0029116e7608edf0a950c561f58ec28563057473b42ab87de0c5201ec19d15d200f457682ab09b22b1c0d484c915e605c40e781730006001c01c802f147e1094214844f1542283416e8aef06b614a4158819103022b6a158c86d198221c201ec4d9158e00f40d4845a8557136456381a90556335c57742ab89b22b1c0d48f4d09ee283426c8ac70352316c57682ab15423b6451f82dd02e2001c76f817315e610a41ad82b10a5308a41118ae68563241448183f9056113de26c8ac7035237b226fc00d011513660d98af4899306a476f44a586b62c7a03ec4a500f201f43e344a9875632ea252c74500fe1c0a250c4a1147e06ac51e44a1836e06b45634495892a291c58381ad15e912560d4808e891f123c0dd81b515c9123e57881ad160112265208a43035e28fa243c3e5023a01e46968418856300f4755413d865e37dc04d857b0afe31542e582b102790bee14d82cd05f6177a18dc29b06360bfa232ccd311ed11761d18505077a0ecc318445982ba18ca229c3f5066a0bca224ccf90bed) (ReplayFast.packedGroup 6 0x32a4074865505e214b470483628a5b14940ab83cb0a5603a432a82f104ea0f643428e0906f514361d583788977213464b895886f30fc420c85370bfd043e1e5808907b21a14295852517fa094c08e83f107960de4074810f1aca114463f85930bfe18bc20c8cf710990de632a84fd06f2206440b83631aa10de61bc8abf01de211c72e884488a3147440c8817043a32042ff853706c50cce1108bf485130e6c6ad413d87b21a1419982890102114409e818b192e1daa228c7db1e521da2225c4ef11123dda199c7990ee20f6434287a30a1a1d7a09ec7b31cba1ec2079c0e9195d03b61268bed1786150a040c52501da0f64342876d01021f8472f87b481db0f64342808101da149428e83cb011203ca076c0ed010214ac2968525027a0ccc110882b043209941358bf11782079c0f7864886670204292813d0cf219dc076852b0a5a0f2c42982211056155c10c884907563a5c2288332870311342258cba86672fd45fd8bf904e2132c5e3413d8102149409e858918fe31542ff8de906ea0e8c6f2824f12bd04f629585250a3a0f2c09e41ff87420cb42a8413d8236370416480e90caa07fa076c56307b2052414480810a56149428e83cb01e60f94076882b12be046c1d18cfd12aa19540748dd081db020414480ed0a5608841c040f3909e26bc6fd895a81db149407989af01da256a079c1570ac60f640a485250a3a04f407980ef109207fe4d48dfb12a903ce29280f307ca0ccc0ff8dc1109107fe29283e501e60ccc0ff85a91b820de2199c1ff18fe17fc198841483ff0e8c1cd89a881e708dc1cd80f2827b14ac29283cb021a1952079c11d0eaa33f411b40dd86621cfa040c52507b2037404081491035020629287a5023a21dc47f8081126103c6129854a81bb14943d282650a4a098440d88ff0ac6092c29680dd0e6a37242a5859b122a169443b809b03fe12ec48f8333121611dc029813c81bb03741098eb70ad503760ab8b07041221da012c0dd004a03c40794681853611dc72c467184322202330c4ef0ba119561d58c668c9b13bc27989528a6f0fc428e83cb18fe32540968d450a6d192654c8f87173d13fe0e5841a88d311a40c0800d098d0c2e22f830a86ab0d541a8844b09fd191e27984ef11c902f645c84ed1169010602080bd00a918860198f908c272f2c53181b5172517262e481b7037606b45a045c98b92293c0d58a5c8b9306bc0dc8a488163004400b80b08a27249c142890a894329ac532430989420c22062c20f018905460a88eb082bf082c2e440298052057a1f3c3e70a25156e128855a872b09841ca41538886054a169c2d30031180e51280188bdb00bc76e45cf985600622e1cc5f085e170a2e4c09f13d90a561d582948b6f0fb46ff45a187ce35e22cac39f1aa515963b7831a89f70f9431041c18652070226dc11b1e6112fe08086970595121e1238267117a08145834447805637320afc4470b42057a222c1b9037628f2148c3f905210ffe5ee8bea86df0ff4124414586de05b40a2437d89de0df21e7c445143105161e7836f028a04940cf43cf86de099c0b68bd3021107e61e781b9037a294c53481f914690f3e1e78b7917ca07e454b43cf836e29540f68a80870f0e1c59b81ed16d90e1e5968b4f03f22a421b7c36f098e3a54092838a86df070c5838ae303da2ca21a5c4291ad507de1f281f686930c744a4412b8736324a076c14d1cbe213a03bc3eb00ee03b409543478ce21b9a190c39f069a100c14d859485ff0e1c2b240c580f2031216fc5db0c6e173a134c15d075902e608d813a80330f3c00c80b904d219d406686f105be1b8c18e866507ca36f436042698032199400c83cf05be1b8c1f2831d083217f462a826885bf367c05c42699b561b0205cc0190dde19941f8811d079e02e42f6865f0dc61b4470683c30c5a0dbc0c1c6051d5d02e600c83cf0dde199408e83f10dbe0d341e186d1017215fc37140b98dde1b7c290839b19261aca00cc3cf01720e8c00c831d0306199c1f184150bfe32547bb865483070c740c185fd0439060e005801b002e004462a8c9f0c4a19a4066864f1b56172200cc26901720f941e783a3063a10542ff8c7f023a09f421e842b05fe0c8409680e900320eac27d836a80330f941d1831d082a17fc13e801903060d1a00cc3e507460c7420a85ff18fe047436986e105be3ccc36480190d0d0c860ab865f159e3c2c21e842b09f20f941d1831d082a18042e585ff192a31fc08e812d06420bf42c543218d921b8414d8473055a0d6c59142ff84d202e41e7831d08220bfc1a4865f05fa3544370868f0d690bfe1f283a3082a17fc64a8c7f05820bfc32f843d085613e417e8c2085ff047417f8b33064234a436983479aaa1b32190c6491c1a191a17fc41107fe0eac1f2811d04fa04b4074836b0d0213ac2838d510a221b22134c3cf01720c7420882ff064200541a983fd069209a2190c2ff079e02e41f283a3063a10542fe8c9f0c4a104432684870d42091c1908f0b06961b2c2398c0086430f3c05c83e507460c7420a85fd193e189417f864d090e1a842ff8c7f023a1044160834907fa129c65e82f485830ec413e827f19620b0217fcb7706420f3c05c83e507460c7420a85fd193e1894208834707fa0d4c17f86ca86a710341a942ff81720f3c1f283a3063a1054239829b1e16))))) (q (q (q (ReplayFast.packedGroup 6 0x6f453846878a3e1a4464d467d9a66188a33cc49b17bd19ce10281cc829f0ebc0a78101022d191e75a8714817b191c05e42a18d460a8433e403b80763562338c0131d7d138e28385d885a30454168422b95b22c342718cb9165608ac554466193aa270c06a4613850e0c822d4ca83045229ba006c003001a0242181ca9b03ca2eac0f78a9284ff09fc1408303003115b677c882704a221422a7c1f9116d149e20d8dbb0a9d13d61fd852709ea153227dcb7103562dca25dc32309f5121e3098487097606b453944bb9752121e0dd81af14b1004e00980070121111e38a8b0715c6111c0c78cd71649111e7a78b06805f073c0b8802f01a910be0778d0d18923ae20fcc1f9088e091c13284ba83f3111c12a826704e62c720cfc16d0342106c5e989cf033e26ec217800d030207e2223c447070f0f2c2d441f983f20e1a223c56d04e6121c2238b1c8a3b03bc1f58c4b1a1912ee12a84bb040a12e45e98bd6886f10dc28e46558676346a2e4c03d0c9217245804649807a2bc22e4c1ab15a916a613982470b52106c4dd89cf088b17242228ad5036e290a2e4cac91df629022d4c19d04e62bd2223c25304aa2072081c02b088e040a1a2c5c9068915b6132856c8b3704742cd45a5833e05b4038c0710281166e28285858a46067412a8f5119fd15b60808273019a31cc123819f033a2ecc72a82551201158e1d5856187f6316c2b685e686db0fec1b64551956606ec51b454b9736297c0dd8bba8a87150c0d681b51571150e51c81af147514de2b68cba888706ac0db8a60836306c45a84345888614dc0de83448a6f292c0d98a568a3b14745a4452d8026001c04541b1973a06c4536452b97d214a60de8a6c8a3b2f540d98b948a1b29445a881ad1685140e2a38541075112ee0ce82551d9d12461288bf6886f10dc5b081ab175d10de0d78b3e85ff088410f84371d050bce55a8ab303722aaa100c20116d606e40db8a8484eb15ac107873482772c9c13a8be8824b0cc4129813a816b0bfc63e40b390fe1fcc179877a808b011405a80b3024a0522247c473111d122607e8d20843b13bc28f84b91b120fc4626413b8136047c09d8ca70439062608e818888ab13cc595432184aa093444342f386621542154c271162d08b61548cd281db035c34283d904c215a40918101029a33242858223024a131c28181470d6208b4076814d020209840a38ee900bd03b6440844101d908b64418875043203b206bc22d0a62035c3fb42db87c638341938dbe845b14c409a822d01ae229a116c22d1d9a0f8c127811f01fa1dfc2b08dab1bf203a42cb8c5505e631fc64a85fd05b604ba179cecd11410b6e79683e30a42162c6ac8c5d0a7213ac1cc82db198a2252116c531026a220c06bc0d705e6115206bc22d0fd221dc3b88869023e03f4283824f1a0e21c41d7815b09da02241fa842310da0c8406b8d2918ea3792190c3ad067a21ac190886e845b123c116877307e233dc31685e91a1a341c43f422d9d161d6c74584ef043208b468387f288ab115443942f385e6122472e848f8ff2397c44244898fd221dc766886888ab22044548e8b0fe90bce3fb88751106325c45640d78e3e1c6438b871d1d161c22043c3b11ae100de01b858480630f5c1e68087066e02ac179803101ad11461678d40888717245a68b990362299a220c67110e50f2e133801486f330e41734297891e122213dc06b18dd033e1398b0680df011418080cf00dd009e221802704f501be03780b2851f10944de428b87fa0bca0bcc45503a205e2144c3e5051604a2136c11d1e5d076e10c824d0311072e1268253101904f62c483750881043e10c810e82572f4454d81eb1711043e126817b0a510436731858a8103020409e810f025604341e5808907b21a1429585250442072c32a80e90cc212ea0e5c4fd039613cc07782d516aa2c2a0e5c9a31dfe2112095c081027a043c0e583d90d0a14ac292851d0256047411081db0316211c1d582890e1e08641f8826d1066104c2fe85b5049a074a144c33106f109b6339806d000a20ec12484af092e2fba0edce5d1051072e08e82890a3a340464b86bf12a60eac1bc832d064e0cc449d894300da1cf20e1c327052e3832096cf6903b6188a087c10f010204f408683cb01120f64342812d102e070c47d412d810204f4086810f0259070e1278b1c825b14ac110813d01020474292851d025a2c7402d8b17049e09240e188fd03962c1c6408b2711f2134c286412d879602241ec8685027a020408e83f10a4a147440688191d5209b4096845119020eac1b1426d87461fa469784750c32176464a832d0922203c00287fc821f020409e810d0496158c1e5808907b21a1408e83f10a3a043c40b88fb1b56165c42f824301c6079c594410f81c62ca426784cb1ede1062086c26d02ae0474292851d021e0c34147810d1a020a241968327066208dc3a08f270e89043614783cb011214ac292810d0a5a195427e8ddd1bae268a147c10f061a055c1e5808907b21a14292812d12561cc4296832b065e2444483828f1982393c608412d86621ccc3858ecd0e51043e087812d0a5b09d40ab83cb01120f64342852d097624aa296c52b0a4a0f2c296810d1aee19544228e09046d14b640b8e090e6104b6087827502ae0f2c1ec8685023a0fc42958525083217fc63f8c95025a) (ReplayFast.packedGroup 6 0x51c04a80ab0142001418b83a31d5e17f42ff85d7192a38341ca40a1823a0fbc2d284470386119a043c0310076028411b80870aaa02cc13688491b3e211435283928167028401884f7007502860508d9f010e1554018803b0a4602cc42283270d2e09540e2863b107e181472588310676098c60940b38142021c6cf8c87045d0286043803100760fbc29180a11092125c33e85388143055c018803b01e20eb412b8523014202cc4d48473074a34ea059c52307de02ca078cc870a460fbc4d280b38aea125c34840a187de148c4b8896f092e14e46458e9e810f050c6cf8087046e00c401d80f1006200ec11b8825108a0fbc42383a30b3202ca043c1431b3e00c401d83ef010e211419388250fe6211c23a84e2810f050c6cf80870bf2269a043c143023a00541258157006200ec1f78087064e10640fb843b164217f4050861f18aa36ac6f2869f12920dfc19d8cdd126d021e1258d9f006200ec4a880fd1a42264c0f3824300c2001404388e308e206fa121c9a312da11cc0df88e30426227c240820917c506fe03f849b033a081426e81bf0b4618520f3c157006200ec285800504d619520a1c031028608dc01d826d08d9050e0ab811d006200ec0a1884b135a1a6c16d89a7075a25cc1928253092e3834311862b0b6a183c12189ab1ee611cc0f384dc828710340ab811d0062149c1d783ad01120f1c0a1804b061a0cf4240803b080e211c1c787f30906096a203c03b09ae101c4aa8489132d135e240803b07de125c70686230c56175c307854f0426135c4458f0f1329135e24b8be309ae07b45c7454f890212bc223888b1845070e1d181c28a4f055c018803b07de149c193854f109236fc7064527934a149c4a885211c1a188c2da8ce31245153e129853d962e099458e4527908a093c4a8450b864e0c944b64501897239ca27bc0f1046d08b61168e0d191616f2264c08f14ed11b60788848838301ec0e044019b561eba1c3c11d1e650d2620084bd013e159216bc3f109de171a117c9511912248a018c57f0061084623984b70c161892096c2b31e3e14f2018c12d05ae00c410888e3048e03b64d189510fa6248c64489a7134a2194086847501d9084616b803112a21f4c0968211045e269a0cfc19f173908460d4852319120842117c12d070e0b5c0188951045e1f4a108ccd30a9e18d44d28c95056504b62bf812c819304a468b80c8825b084416b803111c61f4c4a8846d134e1324422824f033a04b44d283fd069104b608e83f1025913264a880cd045f2694290822f056511b64a88427823a1a8a1c4c523084e3262108c57f04210c1e14d820b0711084616b80310fa6227c4a88923134611d464489a7094e2694432810c82db0cbc2364031807600c43d78211018e1d9c3ea816d0fae129c3c7819d168a1e7a063c0cd018e1f5a108c7d90f5e334c31b85f30faa0e8c697877a82db1ebc063c7d503161e7a029c3e51c3100c60188307020205341308147012a0334063816d046e014c2e6856a82db04040a68261028e033408e83e502da111c23385f50a4213242ff803d1995031e080814d04c2051c04a80cd09ee08dc280805380a6397402f405387ca0cc420c85ff0c1231fc2c18d6501d2228410880c700a2014c08b83b112dd14061f289551352166445144f7820205341308147012a03341f280ab000a25a418b84190bfa17fc2eb8c95072a3ddc02f44c98462230a233c9551caa15aa223c95311ca26a4126812c872b265c2808970862f25a44ca831712dd0c1e01d8031072a0c1a21dc6050b3a17d434f439587fa129c264801504ca09ac27b85271d6a111a1a4c5271759016e1308685072a332408283d90a16088c2b48e9500b50c1e2ad83490bea17f41838c551b563db21a4c9531352325c49243078bfa17fc62a8c950b161a82018c03b0bf200c411b82a313560f944ab859911490a8e1f283311a6a1062018c14d02020f94151895713560e8c01884150c0217cc182cd2f114900c6186831d00622662151c14d02020f9435383a3193218ec3028415061a0d24018cca5059e02ac15182d302820c1418381230062119c260843b00390d2648c8c8906911a9e4a98c89124917e62fc884b12ae0be44d545f987ca321c41285f9108d1a962fe8c9f0d2d1a8e28485848c93067432446a192aa36ac424469f92a636ac423469d823a3cc2012c5fd0bfe16d463f8c9500491a6e291852113591a5e64c884a8b7b32644ab422f8b7a08ba253c3fd048e129c768422f849a08ba2f7ccb5194e3dd22edc0a10a01156e4248825108e062c40a42f985f217d2203c25912a9020e0418d2a85f3355c2fe403b927e00ec4c2898105f225fc73e87c28077260420388370076260c17c897f1e5a17f462a8dab0bfe325463f85b50f86094c012403b9302101c41b811f127e00541258d7518aa17f417c897f074600ea203c0cd13060be44bf8981127e062c48742f985f220dc49f87c31b3a261425c855b121d0be617c823702b60aa41dcc20b160d0be60ad83af080e367c4c1808907ba108c1d6830d067a24fc4bd80fd0d36176c314869712ca0a6c4c0850708e60e9410985ef077228044f782f91dde132c501469b92ca260428385668d2f3da446d4025823a074c1f8858b1aca386c68e802485bf377c16f448f891e22b234ac4990936225a347cc0516b2)) (q (ReplayFast.packedGroup 6 0x164c3178ee2846708cc3ac885b132108ce11e885b0466263a11ec757046734346b18f7e829f06a405d8079154e29142968ebe813b046c04e80c50af615f41e48c7f07663cc2081c09f046624bc40e81a91b3e092449a810102b624cc18d873700f2341c01884fd1b4a0b5453a80e90206053a119c09f048606a44ae821904da093411e85b9199e095c11942439a0e00c46cf84fd1b3e06240d482491821027e17b824305ee027c77c829d048e0d8a14ec2171df236b414e83ad06fd0d8e76d8bfc853b0a7449642f79b3e0bda0ebc1d71f050c1612e8c3e80d70d4403542f7860a027c68382f6866707dc0af430f8a3e14141cf84ed0472171a17bc03102360bdc1878ec902bd0bde08d82f7199a23f470f8e14861f271c47f41db8a0a076a182c305061d0c6e42d845904d2245c0188f3512190c3e499815b126a341c7954305813e046c683803101de062476485d11369043623c810c85ef13cc22482c8854711d4681421d84ee2c5a0bbcc890e7d057e644895e813f027c6cf815f072621420afc1770062085c10e8e2700620e7c0af825511f60e3c4394177842e05dc121421793620a8c495417782ee24bc12a88fb193218dc2f98ccf010e21ca0bbce27048e053408083fb1cf20bdc1828523191224e464c8d0b04aa18d431b885f0be630ec10b888102ee2c5478a43059932159c31b42f7848e257410c82df89ea0cca16ecec900610b5e282847305bd0a9627884731ccd057e67f8ca31a19027e04f815f048723b408e836282bf027c2b5815b1a0e15fc17d82430062057c257839d049230347018ea084871ff44058243100902f6124856b1a0e13f405e8c1082bf057c465421d925e25742ab89b083ef14146c641db874a11cc16b41d39ec63d7a0c4c4f309e226d20b6c4f30bed027e04f818502da256c47d8255075a25620b6c18503ee322449583f10a1233fc31a8c9518ee13ac12a885f03a618dc2f98e4f03121cc4706816d063624420c4c005120e36dc2204185936624bc4ae8219049a062427789b0813f027c0c281db1052027c0c281db191220620edc25503b620ac644881a83b70e5468382f6830b215c416881d07e2093408e818509de215204fc1db043a0a944af88fd075e056c1f88c990c6a18e464a85dd18ee3834326894308b20cfc15a873d1276027c4a642a5843a076c644893104aa056c1f8851f198e18d431c8c950bba14e41d784971226216c19f82b50e66242404f891c843b076c0ad8505054a087447f825519fe14bc31a8031192a1164706872911ea05b4479421d8a0a087467f82550c6a313c16e8d0d00610b760ad845909660c3439f820b1ec6344a152c2a504aa0b7466986390c1e0c14018839f071e21da182c4b902b611642598735061a0e4443b42dd872a13b41e342a58a0a10020edc15f12c224044b1830f0c5a17a468683c682bf076c49a89330a4204741f881010a0e057c0188da5073e171c23a887882bf0fc41d7815b07e611642598e790e6e0c3416e8917092e057c03d8305124204c419c82a483b7101c4da83f1074e00c4279811d03b50e9e290824d19c616d41d344078a0e10066c683c79a0e00c21d6c4ef072b0fc46464393904e322440b438f8a0a287442e8d2e87030d6c018437f83ee256a1bdc01901560b4a1b1c8c5051a22da18dccc1120d0c661c0847c862f0cbc28d430f87e233da183c3eb07de00ea108c31904210b7619f82b51cd22434183892083cf0e7c27681e6815f126405782f28297052c25f42c587da0b120a9c36306f5033e13880ce804f0b7401340238046054a07ac3ab01e907f64fe81fc860b0fb46e2416587d216ba083c165020d0bce1f884da811b11d4247406b80d602320ebcea703ad0a960748456854732244ac409f897a027a0c4c3f103110a46275862681eb03d4148429d91f63334497429b83e62eb2136c19d11d9098e63885f11981096e0b38eb484af25740bd88aa8487147c79242378a1230ba117c3fd197d08b623b85ba83ef322449641e79c620d820e2c29d1455070e0778d3e837f0a6c1878d4a83070c642ed4143952a2f345c940ff95ba2bfc0c88a0e80e3131c74a807081e32d7c5e881871711003e00780ff054903b60ce82f2818f0f4c0a040b3957632e45e340af99f214d2056c0ef0bf5007605680af0039027e04f831a810f05ec6878d2e8063021c3ea80b30ece00c401d80c70fae367c06687d30fb20f84193865c818f021c0598767006200ec1f685210f5e141c07687d3018e0e8c19387d913d618c2076c087006200ec24b83ed01661d9c6ce87d913d614cc277879e8167021c0598d9f0fa600c401d832707c21f541d184150bfa315420040b3810e1f543eb87af1d161e7a050c5531b6d021e04380310076028411b80b301da367c151822e81db03346cf807b023a0fbc4d38d2d00a502ce018803b014208dc04380b301da36744d689ab114a348c49440ed823a157419589a5092e38344d1862b0c1e3bd444f40a181da0284018803b01e23264353863b0746060a078cd9f045d03b605080b3806200ec2aa822d12aa322449340a1806200ec0508d9f010e03344d389ab07463abc30085f3060a255a050c087029a00c401d80a1075a36740428973135a14044cc88a5064a1a02050c087006200ec07680a104c226b40e189aa81430c9c080814d07de) (q (ReplayFast.packedGroup 6 0x1f8404987e28083367c6838041014615fc018812704d202141348031008603d43e44041814615fc0aa86330062049c1348041010b1f2c3f28f350f7d010605181550c6600c4093808504d215fc02080f50215049e38380410e0903162a28be8812715cc0624043806213b41cf804318ee188c3168c9f0bd20d7412f80928147341c208807d014614c4093815b00621e8c27e845482532aa42528b2a8147049c2bf8129060e00c46cf89b5131a01ec49880ef12be04740518d30825701ec155811b0c36267c19c89788253367c3f041279b3e13f4018837701a2056c0188d9f09fa3a3a085c03b0f921f0428f80430252366207ac7bd1e361e92068c41100f90306282834880870fa4021406f87da032c2d085e5077a18a429c4063941e2bfc0cb8ac880ab100c78b404786fa244a021c3ed007501061f484ed073e335200fc21d17a2010400f8c09008604cc0af404397a22a6c0988bd1153601040f28042803f0104634801e808711a45d640418082010c00f85bf0311010e0208b8917a2007c0f187ed175901065c4812b1536007c0e3829a805314b4093401f843a2f44014801f08d2303c0f781848053303400f802917a213444ed8c088057011c08581151d3500a600f89e30259009e4ea89e30606050a011c00309bd00861d084ba803f076c00f8c09181a13445e8401f83b62e245e88c0d003e28c401084d30996300c0378c0e8043007c5188c0d17a206e40c6871516be0784010802b180500860dc8063054e0ae40148bfe803f2f440c68c0d0042134c60181ed181e053c15382b717fe008c53b80c1003e15e40134023837206340b68714804330345e881b9031a1c545af81d900420f3c153859f05de07b4607845f18c211345ff8023180603d4068402180862f446068b5f03b200841e7859f0aee07b402a8041181e030c54d845f01ea300a0c6c187031a2d7c518844f0bda3bdc5608c1109020ae415f8bff06d60e02031c06301a105b60e4816c837306a40dd81b914ee2a945af401f8086007a0edc277055106260c48b8882ff05fc0be8425000605d200fc01f00a9069e0dc8c0483132eb458b826f03e22ff20c2c9d5153501be15e814e805730345e8802b1712132c607816d00de0342015c047005505b60f18bac82bf133460740d183d62a6a015c02b01a2275a014c2d9005104b658b8c0f175a09bc096414f88be11fa098c1ef181d04b60fa8bfc8253322c7884103873a0aba07ac301186d024e3b28763050a1d9a039c48b00e6024c0d340f38fba1f6c3d88e8b0f4103967058e0c818b0b143e740bf87d633d42f585e50b2618a409883c11e2102be66988c71d3e1ffa04fc18d166d02460d481f9049101f603e8091013e166c10b40a58756316c29b409d81d20da203ec091013e367c057811b035201f404e8d0700620c1c0528269095e3a8405f8931122a242c03f8513064a36cc48f833d14fa0a4c60d40bf8a3e0c3c79d8912814b056c0d48ea1095e053c0d4808f09fa1cac178807f1505027603e815b075e216c19f82b5013a242c48f82d71261027628f82b30c4618b464f859105e61ccc6c8872c80fb056c08d809d1a0e00c418380ef00fa09a405281f7131a25e403f895f064a0a14065825d0a121562052c0ef1efe380c0f3862d073a164475c896680fb00c407781a9011e0c1c27e814f05e22a1c03f807d03ce1d1a04ec15b075e0ad419f885b017e02743aa874905ae1d0a04ec15b075e0fd420e830d056a029404e894e817f056c19f885b07e2147c24c82b30d0e18b42c882f30a3e1cf40ed8738815f367c68380af017e00c427e81a9095e3a841248c0b084e387a05fc0af1a0e02fc1998030817f06a4257803109e612640d484fd0492302a057cd0702b60ebc0d483f510b60cfc15a841d061a02fc062851f0566188c0578c9f02b604046d48464817f056c1d783f5083a0c3415a833f00620394077815b067e0fac0af80bf0a0a0a92072c0ef1c0605b42f1839d0c4620cc4b581011b51031613a89311216084448f40af815e1c2a05fcc89127902be28f82b30c56183c0968df1096e2104239882e814b046c3f383050b120ed47984091813e040c057892f136202440188d0d189e18642ca895c8123027c49789b1030a02fc062875303520eac1fd85610252262c1f7807f012203d4030895d1df203945a28219039a06ac5ab40919316126c49781a901e600b40c48091014a267418982cd1e7a0b920c4ca4d02d622aa094c1a90756158449786e900da03d64d8897708e622ac2408f6081e726c44bb847311560326240816b16b1031608d80bb00f23b2401883ab07f6031427585e706d20a0c07481290b1e174c06489771982262c195849b05c50326094858d07560c5a062c3fb0352274c58b8a47165614fc71b40bf813e06a40ab82730ea601e4264809f023626c44978ec900620eac0c281570ea601e410780f309d6179c1b48cc1050603a44bb8129074a0cbc239858d0b1e027406485cb0b02183c4ce82ad018a0b3c14c80be81e7027c0ab89b1023624bc764803101ea09cc0c480f318e106263a98079136209cc0d48977065e11cc04e899d059e29dc6088c091b9a30d46e5830a829f06a405d80791d5902be6cf8d07029e24d4499831b1b4a02bc39b414f9b3e341c27e803102b6046c0778189029e08cc2178eb9136a) (ReplayFast.packedGroup 6 0x3c0e18818812b148c00783e5105214241288693106600141c4880880e330c464385fd038631546d5890080bb14446238d2680b710cc21c84c104fd014e19186c680a331fc2ff8052801f0534080805b001d011606780e0807f052c018401d8d5a074a007c00f00a200741358044803b076c007840f02920f4c01580510039003e007814d007e09ac1dc403f807e003c02e814d0202051c038832114222bec56f80c316320f6c58d4071801e01740a483d3029a04042078071012a081c07f409589020ec41ea4071829a3c7202ec14d020d01164e1801d803a003a01fc14d055100760a6810100a60cc410586091bfa025456e810903e601c4572400f807e003c00e8037042900fe007803f029a0824583403f8e2e1c646448720801f003c00e8037848e007a007c14d006e01846f68111022a02dc0078265007d00de0ed814d0202169400e8037008a099422d86470202103c104805d022600e41438481069638142308463053e0f141cb83550a99017669e848100c501160a681010b4a05240828107079a0f4c022821f00ba0a1c38a88791742221a02ec101081e120469e83b100b900de0a681010b4a00dc1328eb504621c5446383a3054500de0a681010b4a00742078149020a051c08383cd07a602ac2628045006e044c02e828706421c5425c8bd7176206ac5b1405d89020d2c23183190a1e3afc15d80da806f34f42408287006d01161ec83cd1a3100de1c48714803b103c02e803702220454072801d0bda161c1b5803105e228245628c11005603bc13280c707190076080840f006e0454329805d01ca04540a6810100720074132826b01e10076080814d022a00e40a48105028e01141c683cd018e025c04c80ad003a029e73c8030806f01740a68101003e029c01b80e4818f095439b4039881e2754063804a806f0404089814d04ca09c40a483cd07a6041401c8147081e041c14384810696118c18c850f1ad200da01cc3bb0b0e00e476540e58e2e1c6438e818b0e3d029e08b83ab076200c417884fd09022b1461280ef04721cca02ec14d02023294053805900ba01840888115016e099400785a7007d003e080840f0246039c0a08221015610c4272800e807f01640be814d0202087c042803f054102de02e837b029a04042078149028e0b2c1e980ab086a10fc28782d0814f02dc00f80050902084c080814d194a09940828147020e029c05584c501ca044c0758321050e3bdc0b785a681d707f40e681ed183103960a68101028e02ac26280a7020a087c0a483d907ae041c002848104260dec65281171b7205141c283ab08de13f427480e502c607442d3816f09250396240828706422c7205bc249003d02663258c890c85025e0bb875880af0cb423985d88003082c0e080b70132025c0008056811303ac04440b7865202da013c5c1004d038610e8bd080830f8c020402980ce00a2044c1210111003e1ab800e81bf13ec59740cb96d60804294813a80f7334c6c3807a816b08042958b6a812706c4221850c8113086c06f4085994a0dec674407b9052321c3d9406f95722f6c1ad8be680ab0e842f7404787da0f0a021c313059a16da020cf6f1e5900ee6cf8055008611640188269008215fc01d807b0ae605641868047126225e44cf822d1159011e0218159061a01042b9807b0afe015401d845900620c1c1348d9d092e011c40c883301de01ba023c497008e02240778085011b325c49d4089921221d448e847707cd01ee03d804304d2010424085730afe015401d845909fa00c40ae8d9d011a02241098c2502a613c47b68f011216141c07e8102811315fc25785b30936308a03dc04308b213f422c803102ba39b201dc45900620c1c1348d9d0076244c4c6883b12ce0df4077839d06c217842b985d7030625f201dc45909fa00c4134848109c200ec48a8315128900ee01d8c24808701042bf840900860fdc292824704e60f2c065841f016a0e0c2468494808701046ce80550afe341c1d7815b060e108c04980e100861c3c3aa8733192e1cf2021cd9d006201ec24b804280f7214c0958930808701ec6ce811d061a00c41a6808902a6010c42c83391065022603d811d061a022409740e18126341c27e815b00aa00c42bf8307049203841788b2a81c301046ce805500f603840728f851035039608d851d025e37cc47f40e189da125c54381d5184d024e0208d9d0afe024c489898d1076325c4a140938082056c02a8d07006236742bf84fd012620f430e8914812700ec595404390a6010c42040898b1e160473d4047823e0d3427983c3123900ee01d84ed008d0156020857f0102024c0ae845900aa0fdc12380b5056215bc2a48e8d098610947234055812601042bf8459006209a46ce80890ae60f74051805501ca03842788f3508e60f9c3e840e58f7a1eec3d484f3073e34e202ac7650f561f1c3dc87c10a0e03f402a40a38f461e743d28f350f35024e02080930146032c6ce80e18f461f843b58c970f65028e04980411b3a032c05187050df61bd474586fc819714c412385b2814701046ce857f0196141c0518f070eda18341e340a38afe01046ce80cb01461d7c07287a48197028c3da87991a461dca051c79d0f921d9474587aa812706a46cf8248810b032c2d085e5077a14ea021c5210b890106068857f0146010438180e10f8e)))) (q (q (ReplayFast.packedGroup 6 0xdc0138003008201f2001c027008201ac00188a901ae098443980710d1a1a2c4408557007d012e1268253104d000e013804100961b9c372808100d6256c03d884f04c205440018ea500c501ee020892d12b600144d789750142219a031c06b04260984048404b804e0104035804b000a23ec4ac893909de0432025c027008201ac109811d0a42012c087892a8097093420685070c1a00c41a883ab009628cc132801e804f01ac109800500c6009c3d887990f6602543da4027812e02b404387e10fb61e8c03d817b04ca009a043c0870fba1e8404d87de810f0e8c04387e51eb21ef2043c3a30a42062c3d383bf0f35018e056806b02ae018c080868504c2051c091846b00be087c04484d90f66112c3da4063815a01ac0028063010e1e643d987b50f5213bc1f18f36810f018c05680870fc21e8c3b58521023e043a043c06b000a141c04387bd1e861db2043c50707c6062c02b879a80d702dc043806b013e04744418d0705ba21a204fc06b1b3e02dc03580d100d6367405b811d0076021c0ad8d070afe0aa413c8031049602e42ab88ad013e1fda05cc71710ee1fa4202886c816f021c3b9808700d602ce6cf87710efe1e04745875b1b3a026c3c140b183161c0a03bc041015901ae04380b10166091c0358881001e1fac64383631d3a221a035c087016202cc03588a7048e003c03b87f680d702c404380b701721104439855f006201f400a826b00d502e600783a3017217bc3f440b99cfa047472f855d0fde129c3fd40b78e361c5c0078e5f0e1102ce37b87710efa1dcc198877f0746141c2f7875b019a1e0c1288e1d0a4618c42ef84eb09e20f843ba803119821dda058c087015a010445388a910e6110444084ef0a4204741268240815b1dfc3c087710efa062c3b940ab801e01f2039c3a30bdd01ae2538525081a091c1a883fb075601ac768807303ad027e6ad813d0591026e128863d06ea35b204bc24d04aa1eda043c1db010d01ee03d87b3012b39d4774407b831608643f1807b051a04640a44027804e2e22048c24d1465021e0438209019d02263d884d90f41021e1048bd080c703cc3b4405d80c60174505819915a5013e0448087009e027a03dc76b00f61eca046c4f31bba27dc5e78c070222012c0c78199144d02260438a1f030e28a2043ca2d009e2d4203dc0fd04ba218466c407784b20d8a038c8a7001e1dfa02ec063032a064c50a405588ea08245f0405381620b4a028c23910ea11dc4844041804a01440078041107a214c1d18eaf0c0217cc0554041823a009402880210bea01042fe8c551b5625142ae873e808301440128157004217d42fe85ff18aa31fc6d58945070e15ac002807b1a29008608e802500a226344af824f1b5603f4010859712f231fc1c38d290ad600143aa40258a420094028800f00a6397402084971021014e0128051001e0b6c41d402580a200041ac800f00a63cb472e8ecd03960092029c521023600041ac8055192e250c79d855d118e1cf4002825300e2009402940558a42046c48988fd1e76157412780fd11721ccc010800500e1014600083ab00ba022404383e500ee015463880e900a232da02ac0bb00aa17d472f8601127a03742f985cb08e602547ae4077824a24c202ec0890002098c1d5805d074601da044c00f011a021c00083f907ca0eac42985f50bfe31fc65b80e918e20d9c662828309d60222046c0010756003c131805d07460e84419405592f201544af408990a620d4048833108e6370c30040878002021c1d583a3011a37a402e85fd18aa36ac39f83a31bd217f462a8dab0c02172c2f985ff18fe00041d5805d07ca022449e8473065a32dc04ac0e91b8d02360008087001e0f9404687110cee01b441a83ab07f20244196851b0c01023600083ab010e0e8c02e408999823c3403640878002022404387550dda01b44af81ff12f1021e00083ab010d0226007811d10a614844148819021e1fda043c26300ba01de1d08071811a242202eccab0522105a000c09900e200c404a8015049600041cd83e51ab217f462a809a800300c41cd83e500e235642ff8c4f012e343404c8015049618242c186010be631fc2fe85ab001e19b43358ea9101a047434e820b010e01dc3fe8247094e0174408800101f6022204bc09900620e6c1f280711ab217f462a8097023a02ca04ac03100e20e6c1f28d590bfe313c2fe8c9f18aa003c04a8d0d1b9202b204ac39b07ca35642fe809703860252059c3110029026e04d80b8815b326440e40998062070c04c40ab9056214c69787f8813301c4018839b001e0f946ac85fd18aa02646e4881a813300c41cd83e500e235642fe8c551b9200c41cd83e51ab217fc64a800f02a6162a04acb4b12650246209883480e300c40388c310bfa070c62a8dab04a61ca40ab80e3041221a2038c071012a00c40078037012202641e5801e813303bc04c85570432202410280b281331ffc0ce8205033d024600787fd0122007a04ac031001e054c04a8853103603bc67587f8812b0e6c00783e50d5a162c385862d0c0a17a420a841306be0c3418e880f05060714409407b9ec6257a038c03100e2003c04a807b103a155c416407b812a0264007807b03ee1c2a03dc00f000a095403d8635189e34341c487fc8133025400783e51f1e07dc4074095801e1c3c04a8854812f) (ReplayFast.packedGroup 6 0x136402f4005802e104409a80190df6001400d8705019a007200cc14d0202000c010820f033a169410a8b9c802f10443d9879907461dcc23a844b0f6a033468180268023005c28280030042006400d80810021006e001802104a2334c10c8635033a3e4a00cc01707461e6400c879b076a09442ef40198f321e6c2918251008d005e0808017003239d43df805707ba0f7c053401982021a141e68e79006209840a38003019a0924003821f00be13f4278803f01d203e466b86411849005e00180210822005c73a80270f7e1e9c10c8cdf00ae185c1db83b50489005e08080030042033413086850492051c08283cd00be087c00b80a5015a19040644017800603dc27e817101f100467c687a880170064205801100160fec1a980170036193c1d5867e8037005c0058d9f0cc6196400883fb06a619a4712801a802f004400583fb06a6006c13e801707460eac254836709d603a401b8de9004a18047a486c4806f004400583fb04fa12a4275801707ca003c1a9801b0cf614141618e2b0cde0c341604025802e006c1d180030042002c00c827d1b9e380403a807900fe191411786b8802f006c008800b07f60d4c6cf86eb0a0a000c21680208017002c01b8003004210e421584b10946005c37386630d9e127403f8a84802f004413e803b047e01ca005c0030022006413e800b0872005c21583f9004a022c2558450806f006c1d180030082196401b80250cb63abc30085f31a5e1942012c011087210ac01240378022197c251402587f2023200dc01b0dde199401b80250dc500de001801b002209f40058439002e10ac01d8459047e022c043809a8037006c6cf86e2803700441fd8665001e0f941a986c10cea1bc47be8237061a12d413f40118022000c00d8439085612ac2e78699006d006e0018021003612640018439085600442558037887a10ac00884f905fa309a00dc01b0022199a00dc0030042004404c86e70dc60d1c018843d085613e4005801b01ee1abc0ba8d0d01de179455780bf0c5206f429a401180f600dc008804b00060084000805300b6006421c843308560cdc19d86cf095a128c23d81fb093601fc53f407b806e004402586690cca193c3318e250cb100de025860300a600460258031002200dc1bd80ab0006002c00b808b0cc6196431f807b1d4608d203dc27d05020c34194828b0cb5004600180210032002c21c801b002e10ac00883f702aa10844f48335095a1922025c3d1002a092c066804b0016006c00b80110cae196432786110cc5012e21c842b000600841a9809f002a03340d08001095a128c1fb804b012a081403d40a18006032c010409f87fa0d4a04dc4b100e502560018021001610ac0ba83448123000c124408d89560bd2039c439002e068c0394089890e07740104087803209f4140845280e7077c303802180e602f4010808700e6231445b88e91d1615aa039c087004201cc29885b311d222dc0448015049623142ab82191d122d1401881e5039a0b7a044c02100fa01ca043c02100e601f404387ff004236744624087804201cc03e8087011a23a2043c08700e6008403e80890aae0f1c4038261029a0414124821f1959022645b8d9d0ff9021e01080730a6216cc0448806804301cc00780010042021c3ff87fd01220254644880a812b1ff43ff80150432099416f409180e6003c3ff818b0ad5021e01080730122010400083a31bd218042f985ff18fe17f464f8c5502360f9400780af196e232c074801506d2092c043409180e60be4010c073001e20240108073118e22e400788090002158c048836304e62bac11540918496097400a88f0811b36744044073811a01cc3c980910f2216cc17d83c71e6a39943c540918f2602443ae878707463d1438a40918f0e08c4039408d82ae01ce3c98787011a1e441d186f900e617bc3ae4073829a02443cb80730eba1e1c1308c9c80e71be4046879100e61e1a048c787011a1e441d18cd30c6e17cc6978714811b1e4c04685b3078e056c17d8f350b621e2a046c08d0b661e4c3c38cfb078d02363c686f90f2202343ae825306e102363c986f90f1a053404687910f0e141c12680910f2e03342b5818b0f09024618f852308ba0b1a046c2fb1b3a03043cb4089819a01f2043cd93027102061db858480f709bc071407182d62b32035c20316922ce40f88b2c80c711142e480691b1d0156278834e807f16b401f8d60808f31ac3cc403f865a1ea201bc66900021baa013c95d001e1eda00ec713001e1c1a002c7010dfa02c437d400380d6000c22c8031000a00743bf8d9f023a0d340ae803b04262be40138895115a00ec24b8b1301522c4426a8047161e0cf444d402780760d0c19f8481161e1354588401d800a01ac0018d9f004e09a422c803102ba399401b839f007e155c00e403f90ee3cd4435403790f6155c436402781661dca002c06b000611640188411042600146cf885b09fa009c08e803700fa11646cf84fd0902216c1d7815d007610246ce857304f2092c01f80ef011a25e44c6899f08ee06fa01fc81911fa244c244891c806f104403e84591b3e13f4240885b075e057401d84091b3a15cc13c824b006e00fc7b68054807f04742ab89151036122448f4037890213b40468051180d009e240803b0146009c3f087bb09e611dc6034027807619042788c068007)) (q (ReplayFast.packedGroup 5 0x335c240806100da0024510804e8037055c001801d0902018400d803f176a0d0406d401b8006006c00e8cd700421a0c0348efd0345007600d80031376002c00d80250006008401e8069003a2764020806119d20d5c015804700a205ac28b8b2e808f2d640d38bc88083055c02e403d8036055c001802103d200f414385c301a900f6030807100a100760d2801b8006008400e81570035009e0058025000601640158a7906ae020c147401d8006008400e8e49004e00f401fcc6d176a120414f82ed05d628aa01ec003003a008406f851709cd006e4e1801a807300f401c4037800600da01ec0030042066c049816100620ffc0d58b6f16ce0d6c5584039977e2adc1ad8bb6806f0c2401040138026152c01b835b0aa1004e0d781b5094100360098003137609cc0018021007a003201acbc514de06b45d1400d84e60034593402d8a862ad2009c00d0026000c010827104e61722009c01904e20284006c0030836000c01082711d82024c001828f18da3b041328271095e1a240168273004a00ec0478013001a060401a856d020202143094035800629ec010402d800612bc0168031006a05e462d82730a8a04a201ac003083600fc01680350006398411084af004207e43388265002a025c561402d800612bc2a285470a820d441b48295005a0d942458485007209ec6c0827100c900e600184af0a8e15142a0829506ca122c01c803f800600841388092806b000c2578545000202740018035064e008403f8288807305e42b84035806a000c257803b0072250413985470a82000c0108001001e20841a88c87128e10341d48ed48073000c2578e610442000c01081f9043209cc58640358006008425781f91cc208843d58219006a000c01081f90f56086413383cb09221f2a01ac0030042106c1028034806f2e5c52d4035833a2e42013c1d905c20082012c02504ca09c40138003004207e40b3816314f600d401b8b51173a089c0d980c517d500de0b3816304762ef201ac16702c605a45ab8ba503562f1a013c091004b000c12d8020803b3b040b880350111006e0be866102fe012400682e105d6036200cc003139d005e001802103f2007a008c011125a23fc43b89310f4a141c00781371035004643b89310006008401d885b08b209a448a84af124e0144240890b09360a1433c8c1f183a034c62d868e800b005c0a68003004200143bf87a31da6006c3f180cd04c209243f081050932087c5f78ec11f01001600b814d0202000c1d180110762001469e8cb91e9a00e400c8097003a148c69d801b08ea1dc200ec00300421e9c3c186731f0100660a681010822033413080ad028e) (q (ReplayFast.packedGroup 4 0x87c0028009001615140b082ed001d002e21b8b3b01da0894005401180060004011400f807200c2003c271000600840fc800f18b63b040b981711e9a3b7c4dd836d0852001c0188223002601bc01a802d0b5208a40d6854a801f09cc0078003004213fc222400f84e600da005c17d00d60c82004c0331b1e3734033838a800b002c04140018012004400d801700021dcc3bf80051cbe1d6a000c1570012006c0088001002a00746f183a3001e17d402285fd0bfe180464f8c7f0be6145428c84eb099a0da40748dc11a2236243fd401d87ca003c44187f7115e08dc02284cf1ef9006e0088411001201da008c01b003a116427e80310006216c2578269090200ec0048021004e0044435886d19c221d2013c0550d2a302a00ec01b004a0024001802111021df443988a71152126428384ef07e205946ae8e85006218b43148399074a17542f9888d06e601840368471112635c403f80431131006e00481571b3e1df403e8015802a092c29e4009803e09c40018021003600740fc816b001a00ac24f85470a823b040ab800916a227745b489df031e06641bc8b37143e009c049402b8006008401580b502ae006c001800d001200840178ded02e6109462f820d145a2df40c88be28057006c0ab80030042073c4e785c8803b024400d4009804a) (ReplayFast.packedGroup 3 0x3e02441398271000e0004138800504e6000c010800f0012272c4e48acb001611142818308801709cc4e489cb000600840fc800d0052002c1b78a9f027e151429f82e70b91003e001802105fe087c2968308801309c41398003004207e40078af7044e08945828aa30a8a0022007c003004207e4138800504e606dc02682730006008400485410a8e002c18489c1137e0ea2005c273001215040018021001a00a431081a5139a0ba2004c00300c60082003c00300423b0476c89bb052d00161388003000e00341b7827300323b640668025004207e40088265020a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20185 : (runProg 6 (evenMask 217) (s20185,get4 s20185 0) p20185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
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
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h29 h30 h32 h56 h64 h76 h78 h87 h92 h93 h96 h120 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u96 (R u92 (R u76 Z1445 76) 92) 96)
  have u90 := (R u96 (R u92 (R u76 Z1451 76) 92) 96)
  have u84 := (R u96 (R u92 (R u76 Z1456 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1458 76) 92) 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s20185 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5213,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1201,(R (R Z6685 u64 64) u128 128),Z1201,Z1201⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7782 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3760⟩,⟨⟨Z276,(R (R Z5358 u84 84) u91 91),Z276,Z276⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7031,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z4266 u84 84) u91 91)⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R Z5597 u90 90) u91 91),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z2032,(R Z7339 u16 16),Z2032,Z2032⟩,(R (R Z2998 u90 90) u124 124),(R Z4763 u78 78)⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z5825 u124 124),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u43 Z2225 43),Z7514,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3395,(R (R Z5086 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5250 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1302 u90 90) u91 91) u93 93),Z6794,(R (R (R Z1302 u90 90) u91 91) u93 93),(R (R (R Z1302 u90 90) u91 91) u93 93)⟩,⟨(R Z2485 u128 128),(R (R Z7842 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3868⟩,⟨⟨(R u23 Z320 23),(R (R Z5405 u84 84) u124 124),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u107 Z1819 107),(R Z7175 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2769,Z4368⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5637 u90 90),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u56 Z2059 56),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u45 (R u29 Z3115 29) 45),(R Z4798 u84 84)⟩,⟨⟨(R (R Z1090 u87 87) u93 93),(R Z5851 u124 124),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u43 Z2247 43),Z7580,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3496,(R (R Z5122 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5295 u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u29 Z1489 29) u30 30),(R Z6920 u16 16),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,(R u113 Z2521 113),(R Z3998 u90 90)⟩,⟨⟨Z365,(R Z5446 u91 91),Z365,Z365⟩,⟨Z1884,(R (R (R Z7264 u30 30) u64 64) u128 128),Z1884,Z1884⟩,(R (R Z2835 u87 87) u120 120),(R (R Z4504 u91 91) u124 124)⟩,⟨⟨Z772,(R Z5682 u91 91),Z772,Z772⟩,⟨Z2088,Z7419,Z2088,Z2088⟩,Z3193,(R Z4873 u124 124)⟩,⟨⟨Z1122,(R Z6040 u16 16),Z1122,Z1122⟩,⟨(R u45 Z2311 45),(R Z7634 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3620,(R Z5165 u78 78)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5322 u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u96 Z1608 96),(R (R Z6970 u64 64) u128 128),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u113 Z2603 113),(R Z4168 u78 78)⟩,⟨⟨(R u65 Z437 65),Z5492,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1965,(R Z7317 u16 16),Z1965,Z1965⟩,(R u113 Z2924 113),Z4688⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5706 u91 91) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2178,Z7464,Z2178,Z2178⟩,Z3250,(R (R Z5061 u78 78) u91 91)⟩,⟨⟨Z1147,Z6352,Z1147,Z1147⟩,⟨(R u45 Z2331 45),Z7680,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3707,(R (R Z5190 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5219 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u56 (R u23 Z1208 23) 56),(R (R Z6710 u64 64) u128 128),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3764⟩,⟨⟨Z289,(R Z5382 u84 84),Z289,Z289⟩,⟨Z1768,(R Z7054 u16 16),Z1768,Z1768⟩,(R u113 Z2713 113),(R Z4288 u84 84)⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R (R Z5622 u90 90) u124 124),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨Z2047,(R (R Z7344 u16 16) u30 30),Z2047,Z2047⟩,(R u43 Z3018 43),(R Z4768 u84 84)⟩,⟨⟨Z992,Z5830,Z992,Z992⟩,⟨(R u107 Z2230 107),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3451,(R Z5093 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5255 u91 91) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1317,(R (R Z6805 u64 64) u128 128),Z1317,Z1317⟩,⟨(R u113 Z2508 113),(R (R Z7852 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3876⟩,⟨⟨Z333,(R Z5410 u84 84),Z333,Z333⟩,⟨Z1850,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1850,Z1850⟩,(R Z2781 u120 120),(R Z4444 u90 90)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5642 u90 90),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z2064,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2064,Z2064⟩,(R u109 Z3139 109),(R (R Z4826 u90 90) u91 91)⟩,⟨⟨Z1095,(R Z5860 u124 124),Z1095,Z1095⟩,⟨(R u107 Z2270 107),(R Z7601 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3570,(R (R Z5129 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5301,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1570 u78 78) u90 90) u93 93),Z6933,(R (R (R Z1570 u78 78) u90 90) u93 93),(R (R (R Z1570 u78 78) u90 90) u93 93)⟩,(R u113 Z2549 113),Z4044⟩,⟨⟨(R Z379 u16 16),(R Z5452 u91 91),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1888,(R Z7295 u16 16),Z1888,Z1888⟩,(R u56 Z2841 56),Z4616⟩,⟨⟨Z776,(R Z5687 u91 91),Z776,Z776⟩,⟨(R Z2099 u120 120),Z7426,(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R Z3205 u128 128),Z4887⟩,⟨⟨Z1127,(R Z6234 u16 16),Z1127,Z1127⟩,⟨(R u109 Z2315 109),(R Z7655 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3653,(R Z5170 u78 78)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z5340 u84 84) u90 90) u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u96 Z1654 96),Z6979,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u113 Z2614 113),(R Z4188 u78 78)⟩,⟨⟨Z459,(R Z5500 u124 124),Z459,Z459⟩,⟨Z1979,(R (R Z7323 u16 16) u30 30),Z1979,Z1979⟩,Z2942,Z4706⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5796,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2204,(R (R Z7482 u64 64) u128 128),Z2204,Z2204⟩,(R Z3261 u128 128),(R Z5068 u78 78)⟩,⟨⟨(R u23 Z1153 23),(R Z6460 u30 30),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u45 Z2335 45),(R (R Z7684 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3713,(R (R Z5195 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5239 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u56 Z1220 56),(R Z6771 u16 16),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2435,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2435,Z2435⟩,Z3830⟩,⟨⟨(R Z298 u78 78),(R Z5391 u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1775,Z7070,Z1775,Z1775⟩,(R u113 Z2726 113),(R Z4306 u84 84)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R Z5627 u90 90),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨Z2051,(R (R Z7365 u16 16) u30 30),Z2051,Z2051⟩,(R Z3073 u64 64),Z4782⟩,⟨⟨Z999,Z5837,Z999,Z999⟩,⟨(R u107 Z2238 107),Z7567,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3456,(R Z5097 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5279,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1371,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1371,Z1371⟩,(R u113 Z2512 113),Z3880⟩,⟨⟨(R Z347 u87 87),(R Z5434 u90 90),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1862,(R (R Z7201 u64 64) u128 128),Z1862,Z1862⟩,Z2785,(R (R Z4458 u90 90) u124 124)⟩,⟨⟨(R Z696 u30 30),(R (R Z5650 u90 90) u124 124),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u56 Z2069 56),Z7405,(R u56 Z2069 56),(R u56 Z2069 56)⟩,Z3158,(R Z4833 u90 90)⟩,⟨⟨Z1101,(R Z5867 u124 124),Z1101,Z1101⟩,⟨(R u107 (R u76 Z2277 76) 107),Z7609,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,Z3578,(R (R Z5133 u78 78) u91 91)⟩⟩,⟨⟨⟨Z141,Z5306,Z141,Z141⟩,⟨(R u29 Z1585 29),(R (R Z6945 u64 64) u128 128),(R u29 Z1585 29),(R u29 Z1585 29)⟩,(R u113 Z2553 113),(R (R Z4128 u78 78) u84 84)⟩,⟨⟨Z392,Z5475,Z392,Z392⟩,⟨(R u109 Z1925 109),(R Z7301 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u56 Z2853 56),(R Z4640 u124 124)⟩,⟨⟨(R u96 Z811 96),(R Z5693 u91 91),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7433 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3209,Z4893⟩,⟨⟨Z1139,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1139,Z1139⟩,⟨(R u109 Z2323 109),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3672,(R Z5176 u78 78)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5346 u84 84) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u96 (R u92 Z1662 92) 96),(R Z7004 u30 30),(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,Z2628,Z4236⟩,⟨⟨(R Z483 u12 12),(R Z5507 u124 124),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1990,(R Z7328 u16 16),Z1990,Z1990⟩,Z2962,(R Z4728 u124 124)⟩,⟨⟨(R (R Z930 u84 84) u90 90),Z5805,(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨(R u43 Z2212 43),(R Z7492 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3326,(R (R (R Z5075 u78 78) u84 84) u90 90)⟩,⟨⟨(R u23 Z1159 23),(R (R Z6492 u64 64) u128 128),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u45 Z2339 45),(R Z7702 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3721,(R Z5201 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5244 u90 90) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1255 29),Z6779,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7816 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3859⟩,⟨⟨(R u23 Z306 23),(R Z5398 u84 84),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1784,(R Z7119 u30 30),Z1784,Z1784⟩,(R u56 Z2749 56),Z4340⟩,⟨⟨Z618,(R Z5632 u90 90),Z618,Z618⟩,⟨(R u56 Z2055 56),(R Z7371 u16 16),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R (R Z3077 u28 28) u64 64),(R (R Z4787 u84 84) u91 91)⟩,⟨⟨Z1008,Z5842,Z1008,Z1008⟩,⟨Z2242,Z7574,Z2242,Z2242⟩,Z3463,(R (R (R Z5115 u78 78) u90 90) u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5287,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1385 u28 28),Z6905,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u113 Z2516 113),Z3884⟩,⟨⟨(R Z352 u87 87),(R (R Z5440 u90 90) u124 124),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1879,Z7234,Z1879,Z1879⟩,(R u56 (R u23 Z2796 23) 56),(R Z4484 u91 91)⟩,⟨⟨(R Z747 u16 16),(R Z5675 u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2080,Z7411,Z2080,Z2080⟩,(R (R Z3182 u30 30) u64 64),(R Z4840 u91 91)⟩,⟨⟨Z1108,Z5976,Z1108,Z1108⟩,⟨(R u45 Z2306 45),Z7624,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3593,(R Z5157 u78 78)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z5315 u84 84) u91 91),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u23 Z1589 23),(R Z6962 u30 30),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u113 Z2557 113),(R (R Z4144 u78 78) u91 91)⟩,⟨⟨Z404,Z5481,Z404,Z404⟩,⟨Z1955,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1955,Z1955⟩,(R (R u56 Z2864 56) u64 64),(R Z4664 u124 124)⟩,⟨⟨(R u76 Z821 76),(R (R Z5699 u91 91) u124 124),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z2155,(R Z7456 u30 30),Z2155,Z2155⟩,(R Z3234 u64 64),Z4903⟩,⟨⟨Z1143,(R Z6316 u30 30),Z1143,Z1143⟩,⟨(R u109 Z2327 109),(R (R Z7666 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3682,(R Z5182 u78 78)⟩⟩,⟨⟨⟨Z261,(R (R Z5351 u84 84) u90 90),Z261,Z261⟩,⟨(R (R u96 Z1675 96) u128 128),Z7011,(R (R u96 Z1675 96) u128 128),(R (R u96 Z1675 96) u128 128)⟩,Z2648,Z4248⟩,⟨⟨Z512,(R (R Z5592 u90 90) u91 91),Z512,Z512⟩,⟨Z2017,(R (R Z7334 u16 16) u30 30),Z2017,Z2017⟩,(R Z2993 u124 124),(R Z4753 u78 78)⟩,⟨⟨(R Z934 u90 90),(R Z5814 u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u43 Z2218 43),Z7508,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3359,(R (R Z5081 u78 78) u84 84)⟩,⟨⟨(R u23 Z1167 23),Z6620,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u109 Z2360 109),(R (R Z7729 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3739,(R Z5206 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5214,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u23 Z1202 23),(R (R Z6697 u64 64) u128 128),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3761⟩,⟨⟨Z277,(R (R (R Z5360 u84 84) u91 91) u124 124),Z277,Z277⟩,⟨Z1731,Z7032,Z1731,Z1731⟩,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z4268 u84 84) u91 91)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z5617 u90 90),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z2043,(R Z7340 u16 16),Z2043,Z2043⟩,Z2999,(R (R Z4765 u78 78) u124 124)⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z5826,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R u107 Z2226 107),Z7517,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3399,(R (R Z5087 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5251 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1304 u90 90) u91 91),Z6800,(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R Z2486 u128 128),(R (R Z7845 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3873⟩,⟨⟨Z328,(R Z5406 u84 84),Z328,Z328⟩,⟨(R u107 Z1828 107),(R Z7176 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2777,(R (R Z4422 u90 90) u91 91)⟩,⟨⟨(R u109 Z657 109),(R Z5638 u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z2060,(R Z7390 u16 16),Z2060,Z2060⟩,(R u45 (R u29 Z3121 29) 45),Z4804⟩,⟨⟨(R Z1091 u87 87),(R Z5854 u124 124),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u43 Z2248 43),Z7584,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3534,(R (R (R Z5124 u78 78) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5296,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u29 Z1490 29) u30 30),(R Z6928 u16 16),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,(R u49 Z2528 49),(R Z4002 u91 91)⟩,⟨⟨Z372,(R Z5448 u91 91),Z372,Z372⟩,⟨Z1885,(R (R Z7271 u64 64) u128 128),Z1885,Z1885⟩,(R (R Z2836 u87 87) u120 120),(R Z4508 u91 91)⟩,⟨⟨Z773,(R (R Z5684 u91 91) u124 124),Z773,Z773⟩,⟨Z2090,(R (R Z7422 u64 64) u128 128),Z2090,Z2090⟩,Z3201,Z4874⟩,⟨⟨Z1123,Z6120,Z1123,Z1123⟩,⟨(R u45 Z2312 45),Z7635,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3639,(R Z5166 u78 78)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5324 u84 84) u124 124),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R (R Z1624 u87 87) u91 91) u93 93),(R Z6973 u30 30),(R (R (R Z1624 u87 87) u91 91) u93 93),(R (R (R Z1624 u87 87) u91 91) u93 93)⟩,(R u113 Z2604 113),(R Z4172 u78 78)⟩,⟨⟨(R u65 Z440 65),Z5494,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1966,(R (R (R Z7319 u16 16) u64 64) u128 128),Z1966,Z1966⟩,(R u113 Z2928 113),(R Z4700 u124 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5707 u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2201,Z7465,Z2201,Z2201⟩,Z3252,(R Z5064 u78 78)⟩,⟨⟨(R u23 Z1149 23),Z6356,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u45 Z2332 45),(R (R Z7681 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3708,(R (R Z5191 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5221,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u56 (R u23 Z1211 23) 56),(R Z6764 u16 16),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7792 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3826⟩,⟨⟨(R Z294 u78 78),(R Z5384 u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1771,(R Z7056 u16 16),Z1771,Z1771⟩,(R u113 Z2714 113),(R Z4294 u84 84)⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R Z5623 u90 90),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨Z2048,(R Z7351 u16 16),Z2048,Z2048⟩,(R u107 Z3037 107),(R Z4771 u90 90)⟩,⟨⟨Z993,Z5831,Z993,Z993⟩,⟨(R u107 Z2232 107),Z7543,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3452,(R Z5094 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5256 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1327,Z6824,Z1327,Z1327⟩,(R u113 Z2509 113),Z3877⟩,⟨⟨Z335,(R Z5411 u84 84),Z335,Z335⟩,⟨Z1853,Z7189,Z1853,Z1853⟩,(R Z2782 u120 120),(R Z4448 u90 90)⟩,⟨⟨(R Z693 u16 16),(R (R Z5644 u90 90) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u56 Z2065 56),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u109 Z3143 109),(R Z4830 u90 90)⟩,⟨⟨Z1096,(R Z5861 u124 124),Z1096,Z1096⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z7602 u30 30),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3572,(R (R Z5130 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5302,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1572,Z6934,Z1572,Z1572⟩,(R u113 Z2550 113),Z4046⟩,⟨⟨Z380,(R Z5453 u91 91),Z380,Z380⟩,⟨Z1889,(R Z7296 u16 16),Z1889,Z1889⟩,(R u56 Z2844 56),Z4620⟩,⟨⟨(R u76 Z808 76),(R Z5688 u91 91),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨(R Z2100 u120 120),Z7429,(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R Z3206 u128 128),Z4889⟩,⟨⟨Z1130,(R Z6236 u16 16),Z1130,Z1130⟩,⟨(R u109 Z2316 109),(R Z7656 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3654,(R Z5171 u78 78)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5343 u84 84) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 (R u92 Z1656 92) 96),Z6980,(R u96 (R u92 Z1656 92) 96),(R u96 (R u92 Z1656 92) 96)⟩,(R u113 Z2616 113),(R Z4201 u90 90)⟩,⟨⟨Z466,Z5501,Z466,Z466⟩,⟨Z1985,(R Z7324 u16 16),Z1985,Z1985⟩,Z2946,Z4708⟩,⟨⟨Z894,(R Z5799 u124 124),Z894,Z894⟩,⟨Z2205,(R (R Z7485 u64 64) u128 128),Z2205,Z2205⟩,(R Z3262 u128 128),(R (R Z5070 u78 78) u124 124)⟩,⟨⟨(R u23 Z1154 23),Z6476,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u45 Z2336 45),(R (R Z7687 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3715,(R (R Z5196 u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5240 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1241 96),(R Z6773 u16 16),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2456 u64 64),(R (R Z7807 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3831⟩,⟨⟨(R Z299 u78 78),(R Z5392 u84 84),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1779,(R Z7098 u30 30),Z1779,Z1779⟩,Z2731,(R Z4318 u90 90)⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R (R Z5629 u90 90) u124 124),(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨(R u56 Z2052 56),(R (R Z7366 u16 16) u30 30),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R (R Z3074 u28 28) u64 64),Z4783⟩,⟨⟨Z1001,Z5838,Z1001,Z1001⟩,⟨(R u107 Z2239 107),(R Z7569 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3458,(R (R Z5099 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5282 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1381 u28 28),(R (R Z6862 u64 64) u128 128),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u113 Z2513 113),Z3881⟩,⟨⟨(R Z349 u87 87),(R Z5435 u90 90),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1864,Z7215,Z1864,Z1864⟩,(R Z2786 u120 120),(R (R Z4460 u90 90) u124 124)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z5651 u90 90) u124 124),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z2076,Z7406,Z2076,Z2076⟩,(R Z3179 u64 64),(R (R Z4835 u90 90) u124 124)⟩,⟨⟨Z1102,Z5868,Z1102,Z1102⟩,⟨(R u45 Z2299 45),(R (R Z7611 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3579,(R (R (R Z5135 u78 78) u91 91) u124 124)⟩⟩,⟨⟨⟨Z160,(R Z5310 u124 124),Z160,Z160⟩,⟨(R u29 (R u23 Z1586 23) 29),Z6947,(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,(R u113 Z2554 113),(R (R Z4138 u78 78) u90 90)⟩,⟨⟨Z395,(R Z5478 u124 124),Z395,Z395⟩,⟨(R u109 Z1931 109),(R Z7302 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u56 Z2856 56),Z4644⟩,⟨⟨Z812,(R (R Z5695 u91 91) u124 124),Z812,Z812⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7435 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z3210 u128 128),Z4897⟩,⟨⟨Z1140,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1140,Z1140⟩,⟨(R u109 Z2324 109),Z7662,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3675,(R Z5178 u78 78)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5347 u84 84) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 (R u92 Z1663 92) 96),(R Z7005 u30 30),(R u96 (R u92 Z1663 92) 96),(R u96 (R u92 Z1663 92) 96)⟩,(R u56 Z2645 56),(R Z4242 u124 124)⟩,⟨⟨(R u76 Z489 76),(R (R Z5589 u90 90) u91 91),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1991,(R Z7330 u16 16),Z1991,Z1991⟩,Z2965,Z4732⟩,⟨⟨(R (R Z931 u84 84) u90 90),Z5806,(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨(R u43 Z2213 43),(R Z7503 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3337,(R (R (R Z5076 u78 78) u84 84) u91 91)⟩,⟨⟨(R u23 Z1160 23),(R Z6498 u30 30),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u109 Z2356 109),(R Z7703 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3722,(R Z5202 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5245 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1266 29),Z6781,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7819,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3860⟩,⟨⟨(R u23 Z308 23),(R (R Z5400 u84 84) u124 124),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u43 Z1789 43),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u56 Z2750 56),Z4348⟩,⟨⟨(R u45 Z622 45),(R Z5633 u90 90),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z2056,(R Z7374 u16 16),Z2056,Z2056⟩,(R (R Z3078 u28 28) u64 64),(R Z4794 u84 84)⟩,⟨⟨Z1042,Z5845,Z1042,Z1042⟩,⟨(R u43 Z2243 43),Z7576,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3464,(R (R Z5118 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5289 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1477 29),Z6913,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2517 113),Z3885⟩,⟨⟨Z353,(R Z5441 u90 90),Z353,Z353⟩,⟨Z1880,(R (R Z7237 u64 64) u128 128),Z1880,Z1880⟩,(R u56 (R u23 Z2797 23) 56),(R Z4488 u91 91)⟩,⟨⟨(R Z748 u16 16),(R (R Z5677 u91 91) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2082,Z7412,Z2082,Z2082⟩,(R Z3183 u30 30),(R Z4843 u91 91)⟩,⟨⟨Z1111,Z5984,Z1111,Z1111⟩,⟨(R u45 Z2307 45),Z7628,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3595,(R (R Z5162 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z5318 u84 84),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u23 Z1590 23),Z6964,(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u113 Z2558 113),(R Z4160 u78 78)⟩,⟨⟨Z405,Z5482,Z405,Z405⟩,⟨Z1959,(R Z7307 u16 16),Z1959,Z1959⟩,(R (R u56 Z2865 56) u64 64),Z4668⟩,⟨⟨(R u96 (R u76 Z822 76) 96),(R Z5700 u91 91),(R u96 (R u76 Z822 76) 96),(R u96 (R u76 Z822 76) 96)⟩,⟨Z2175,(R Z7457 u30 30),Z2175,Z2175⟩,(R Z3235 u64 64),(R (R Z5057 u78 78) u84 84)⟩,⟨⟨Z1144,Z6332,Z1144,Z1144⟩,⟨(R u109 Z2328 109),Z7669,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3683,(R (R Z5184 u78 78) u124 124)⟩⟩,⟨⟨⟨Z262,(R (R Z5355 u84 84) u91 91),Z262,Z262⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7015 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R (R Z2675 u120 120) u124 124),Z4252⟩,⟨⟨(R u43 Z528 43),(R (R Z5593 u90 90) u91 91),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z2018,(R Z7335 u16 16),Z2018,Z2018⟩,(R (R Z2994 u90 90) u124 124),(R (R Z4755 u78 78) u90 90)⟩,⟨⟨(R u23 Z941 23),Z5817,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u43 Z2222 43),Z7510,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3392,(R (R Z5082 u78 78) u84 84)⟩,⟨⟨(R u23 Z1170 23),(R (R Z6626 u64 64) u128 128),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨(R u109 Z2361 109),(R (R Z7731 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3756,(R Z5207 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5216,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u56 (R u23 Z1205 23) 56),(R (R Z6700 u64 64) u128 128),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7787 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3762⟩,⟨⟨Z285,(R (R Z5361 u84 84) u91 91),Z285,Z285⟩,⟨Z1742,(R (R Z7033 u64 64) u128 128),Z1742,Z1742⟩,(R u113 Z2708 113),(R Z4282 u84 84)⟩,⟨⟨(R u107 Z551 107),(R Z5619 u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z2044,(R Z7341 u16 16),Z2044,Z2044⟩,(R u43 Z3005 43),(R Z4766 u78 78)⟩,⟨⟨(R (R Z988 u87 87) u91 91),Z5827,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u107 Z2228 107),Z7520,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3405,(R (R Z5089 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5252 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1315,Z6801,Z1315,Z1315⟩,⟨(R u113 Z2506 113),(R (R Z7848 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3874⟩,⟨⟨Z330,(R Z5407 u84 84),Z330,Z330⟩,⟨Z1833,(R (R Z7179 u16 16) u30 30),Z1833,Z1833⟩,Z2778,(R (R Z4424 u90 90) u91 91)⟩,⟨⟨(R u109 Z659 109),(R (R Z5640 u90 90) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u56 Z2061 56),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u109 Z3134 109),Z4805⟩,⟨⟨(R Z1093 u93 93),Z5855,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u43 Z2250 43),(R (R Z7587 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3540,(R (R Z5125 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5298,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u29 Z1491 29) u30 30),(R Z6930 u16 16),(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,(R u49 Z2529 49),(R Z4004 u91 91)⟩,⟨⟨(R Z377 u16 16),(R Z5449 u91 91),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1886,(R (R Z7292 u64 64) u128 128),Z1886,Z1886⟩,(R (R Z2837 u87 87) u120 120),(R Z4512 u91 91)⟩,⟨⟨Z774,(R Z5685 u91 91),Z774,Z774⟩,⟨Z2093,Z7423,Z2093,Z2093⟩,Z3202,(R Z4880 u124 124)⟩,⟨⟨Z1124,Z6124,Z1124,Z1124⟩,⟨(R u109 Z2313 109),Z7639,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3641,(R Z5167 u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5325 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 (R u92 Z1652 92) 96),Z6975,(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,(R u113 Z2605 113),(R (R Z4180 u78 78) u124 124)⟩,⟨⟨(R u65 Z446 65),(R Z5496 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1967,(R Z7320 u16 16),Z1967,Z1967⟩,(R u113 Z2934 113),Z4702⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5790,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2202,(R (R Z7467 u64 64) u128 128),Z2202,Z2202⟩,(R Z3258 u128 128),(R Z5065 u78 78)⟩,⟨⟨(R u23 Z1151 23),Z6404,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u45 Z2333 45),Z7682,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3710,(R Z5192 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5235 u90 90) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u56 Z1214 56),(R Z6766 u16 16),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3828⟩,⟨⟨(R Z295 u78 78),(R Z5385 u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1772,(R Z7065 u16 16),Z1772,Z1772⟩,(R u113 Z2720 113),(R Z4296 u84 84)⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R Z5624 u90 90),(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨Z2049,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2049,Z2049⟩,(R u107 Z3042 107),Z4778⟩,⟨⟨Z995,(R Z5835 u124 124),Z995,Z995⟩,⟨(R u107 Z2233 107),(R (R Z7545 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3454,(R Z5095 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5257 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1330 u28 28) u30 30),(R (R Z6828 u64 64) u128 128),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,(R u113 Z2510 113),Z3878⟩,⟨⟨Z341,(R (R Z5415 u84 84) u124 124),Z341,Z341⟩,⟨Z1858,(R Z7193 u30 30),Z1858,Z1858⟩,(R Z2783 u120 120),(R Z4450 u90 90)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5645 u90 90),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u56 Z2066 56),Z7399,(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u109 Z3145 109),(R Z4831 u90 90)⟩,⟨⟨Z1098,Z5862,Z1098,Z1098⟩,⟨(R u107 Z2273 107),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3574,(R (R Z5131 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5304 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 (R u23 Z1583 23) 29),(R Z6937 u30 30),(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,(R u113 Z2551 113),Z4048⟩,⟨⟨Z383,Z5473,Z383,Z383⟩,⟨(R u45 Z1892 45),(R (R Z7298 u16 16) u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u56 Z2847 56),Z4628⟩,⟨⟨(R u96 (R u76 Z809 76) 96),(R (R Z5690 u91 91) u124 124),(R u96 (R u76 Z809 76) 96),(R u96 (R u76 Z809 76) 96)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7430,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z3207 u128 128),(R Z4891 u124 124)⟩,⟨⟨Z1131,(R Z6244 u16 16),Z1131,Z1131⟩,⟨(R u109 Z2317 109),(R Z7657 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3656,(R Z5173 u78 78)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z5344 u84 84) u90 90),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 (R u92 Z1657 92) 96),(R (R Z6981 u64 64) u128 128),(R u96 (R u92 Z1657 92) 96),(R u96 (R u92 Z1657 92) 96)⟩,(R u113 Z2617 113),(R Z4203 u90 90)⟩,⟨⟨Z477,Z5502,Z477,Z477⟩,⟨Z1988,(R Z7325 u16 16),Z1988,Z1988⟩,Z2958,(R Z4722 u124 124)⟩,⟨⟨Z906,Z5802,Z906,Z906⟩,⟨Z2206,(R (R Z7487 u64 64) u128 128),Z2206,Z2206⟩,Z3263,(R Z5071 u78 78)⟩,⟨⟨(R u23 Z1155 23),Z6484,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u45 Z2337 45),(R Z7697 u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3716,(R Z5199 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5241 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R Z6774 u16 16),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨(R Z2457 u16 16),(R (R Z7811 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3832⟩,⟨⟨Z300,(R (R Z5394 u84 84) u124 124),Z300,Z300⟩,⟨Z1780,(R Z7109 u30 30),Z1780,Z1780⟩,Z2734,(R Z4320 u90 90)⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R Z5630 u90 90),(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨Z2053,(R (R Z7368 u16 16) u30 30),Z2053,Z2053⟩,(R (R Z3075 u28 28) u64 64),(R Z4784 u84 84)⟩,⟨⟨Z1002,(R Z5840 u124 124),Z1002,Z1002⟩,⟨(R u107 Z2240 107),Z7570,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3460,(R Z5100 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5283,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1382 u28 28),Z6889,(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u113 Z2514 113),Z3882⟩,⟨⟨(R Z350 u87 87),(R Z5437 u90 90),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1869,Z7223,Z1869,Z1869⟩,Z2787,(R Z4464 u90 90)⟩,⟨⟨Z724,(R Z5652 u90 90),Z724,Z724⟩,⟨Z2077,Z7409,Z2077,Z2077⟩,(R (R Z3180 u30 30) u64 64),(R Z4836 u90 90)⟩,⟨⟨Z1105,(R Z5872 u124 124),Z1105,Z1105⟩,⟨(R u45 Z2300 45),Z7614,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3589,(R (R Z5136 u78 78) u91 91)⟩⟩,⟨⟨⟨Z164,(R Z5311 u124 124),Z164,Z164⟩,⟨(R u29 (R u23 Z1587 23) 29),Z6955,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,(R u113 Z2555 113),(R (R Z4140 u78 78) u90 90)⟩,⟨⟨Z400,Z5479,Z400,Z400⟩,⟨Z1939,(R Z7303 u16 16),Z1939,Z1939⟩,(R u56 Z2859 56),Z4652⟩,⟨⟨(R u96 Z813 96),(R Z5696 u91 91),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7440,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3211,(R Z4901 u124 124)⟩,⟨⟨Z1141,Z6296,Z1141,Z1141⟩,⟨(R u109 Z2325 109),Z7663,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3677,(R (R Z5180 u78 78) u124 124)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5349 u84 84) u90 90) u124 124),Z247,Z247⟩,⟨(R u96 Z1665 96),(R Z7007 u30 30),(R u96 Z1665 96),(R u96 Z1665 96)⟩,(R u56 Z2646 56),(R Z4244 u124 124)⟩,⟨⟨(R u76 Z500 76),(R (R Z5590 u90 90) u91 91),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1994,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1994,Z1994⟩,Z2978,(R Z4751 u78 78)⟩,⟨⟨(R Z932 u84 84),Z5809,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u43 Z2214 43),Z7506,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3352,(R (R Z5079 u78 78) u84 84)⟩,⟨⟨(R u23 Z1163 23),(R Z6588 u30 30),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u109 Z2357 109),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3733,(R Z5203 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5246 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1278,Z6788,Z1278,Z1278⟩,⟨Z2483,Z7823,Z2483,Z2483⟩,Z3861⟩,⟨⟨Z309,(R Z5402 u84 84),Z309,Z309⟩,⟨(R u107 Z1815 107),(R (R Z7171 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2754,(R Z4360 u124 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5635 u90 90) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u56 Z2057 56),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z3105,(R (R Z4796 u84 84) u124 124)⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),Z5846,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨(R u43 Z2244 43),(R (R Z7577 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3465,(R (R Z5119 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5290,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u29 Z1487 29) u30 30),(R Z6917 u16 16),(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,(R u113 Z2518 113),Z3886⟩,⟨⟨Z359,(R Z5442 u90 90),Z359,Z359⟩,⟨Z1882,(R Z7239 u30 30),Z1882,Z1882⟩,(R u23 Z2807 23),(R Z4496 u91 91)⟩,⟨⟨(R Z749 u16 16),(R Z5678 u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z2084,(R Z7414 u30 30),Z2084,Z2084⟩,(R (R Z3184 u30 30) u64 64),(R (R Z4846 u91 91) u124 124)⟩,⟨⟨Z1114,Z6012,Z1114,Z1114⟩,⟨(R u45 Z2309 45),(R (R Z7629 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3596,(R Z5163 u78 78)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5319 u84 84),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1591,Z6967,Z1591,Z1591⟩,Z2574,(R Z4164 u78 78)⟩,⟨⟨(R u1 Z414 1),Z5486,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1962,(R Z7308 u16 16),Z1962,Z1962⟩,(R (R u56 Z2866 56) u64 64),Z4676⟩,⟨⟨(R u96 Z823 96),(R Z5701 u91 91),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨Z2176,(R Z7459 u30 30),Z2176,Z2176⟩,(R Z3236 u64 64),(R Z5058 u78 78)⟩,⟨⟨Z1145,(R (R Z6346 u64 64) u128 128),Z1145,Z1145⟩,⟨Z2329,(R (R Z7672 u64 64) u128 128),Z2329,Z2329⟩,Z3684,(R Z5185 u78 78)⟩⟩,⟨⟨⟨Z263,(R (R Z5356 u84 84) u91 91),Z263,Z263⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7023,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z4262 u84 84) u90 90)⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5595 u90 90) u91 91) u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z2020,(R Z7337 u16 16),Z2020,Z2020⟩,(R (R Z2995 u90 90) u124 124),(R (R Z4756 u78 78) u91 91)⟩,⟨⟨(R (R (R Z983 u84 84) u87 87) u91 91),(R Z5820 u124 124),(R (R (R Z983 u84 84) u87 87) u91 91),(R (R (R Z983 u84 84) u87 87) u91 91)⟩,⟨(R u43 Z2223 43),(R (R Z7511 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3393,(R (R Z5083 u78 78) u84 84)⟩,⟨⟨(R u23 Z1172 23),(R (R Z6628 u64 64) u128 128),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u109 Z2363 109),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3758,(R Z5209 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5217,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 Z1207 23),(R (R Z6708 u64 64) u128 128),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7789 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3763⟩,⟨⟨Z286,(R (R Z5362 u84 84) u91 91),Z286,Z286⟩,⟨Z1754,(R (R Z7036 u64 64) u128 128),Z1754,Z1754⟩,(R u113 Z2712 113),(R Z4286 u84 84)⟩,⟨⟨(R u107 Z556 107),(R Z5620 u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z2046,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2046,Z2046⟩,(R u43 Z3009 43),(R Z4767 u78 78)⟩,⟨⟨Z990,(R Z5829 u124 124),Z990,Z990⟩,⟨(R u107 Z2229 107),(R (R Z7521 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3418,(R (R Z5090 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5253 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1316,Z6804,Z1316,Z1316⟩,⟨(R u113 Z2507 113),(R (R Z7851 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3875⟩,⟨⟨Z331,(R (R Z5409 u84 84) u124 124),Z331,Z331⟩,⟨Z1837,(R Z7186 u16 16),Z1837,Z1837⟩,Z2780,(R Z4438 u90 90)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z5641 u90 90),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u56 Z2063 56),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u109 Z3137 109),Z4811⟩,⟨⟨(R (R Z1094 u87 87) u93 93),Z5856,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u107 Z2269 107),(R Z7600 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3560,(R (R Z5126 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5300 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u96 Z1560 96),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u49 Z2532 49),Z4020⟩,⟨⟨(R Z378 u16 16),(R (R Z5451 u91 91) u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1887,(R Z7294 u16 16),Z1887,Z1887⟩,(R (R Z2838 u87 87) u120 120),Z4604⟩,⟨⟨Z775,(R Z5686 u91 91),Z775,Z775⟩,⟨(R Z2096 u120 120),(R Z7425 u30 30),(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z3204,Z4881⟩,⟨⟨Z1125,Z6160,Z1125,Z1125⟩,⟨(R u109 Z2314 109),(R (R Z7642 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3652,(R (R Z5169 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5326 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1653 96),Z6978,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u113 Z2613 113),(R Z4184 u78 78)⟩,⟨⟨Z455,Z5497,Z455,Z455⟩,⟨Z1969,(R Z7321 u16 16),Z1969,Z1969⟩,(R u113 Z2937 113),Z4704⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5793 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2203,(R (R Z7473 u64 64) u128 128),Z2203,Z2203⟩,(R Z3260 u128 128),(R Z5067 u78 78)⟩,⟨⟨(R u23 Z1152 23),Z6440,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u45 Z2334 45),Z7683,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3712,(R Z5193 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5238 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u56 Z1217 56),(R Z6767 u16 16),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3829⟩,⟨⟨(R Z297 u78 78),(R Z5388 u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1774,(R (R (R Z7067 u16 16) u64 64) u128 128),Z1774,Z1774⟩,(R u113 Z2725 113),(R (R Z4302 u84 84) u124 124)⟩,⟨⟨(R u76 Z604 76),(R Z5626 u90 90),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z2050,(R (R Z7364 u16 16) u30 30),Z2050,Z2050⟩,(R (R Z3047 u91 91) u124 124),(R Z4781 u124 124)⟩,⟨⟨Z996,(R Z5836 u124 124),Z996,Z996⟩,⟨(R u107 Z2235 107),(R (R Z7560 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3455,(R Z5096 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5278,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1333 u28 28) u30 30),(R (R Z6838 u64 64) u128 128),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,(R u113 Z2511 113),Z3879⟩,⟨⟨Z344,(R (R Z5416 u84 84) u124 124),Z344,Z344⟩,⟨Z1859,Z7200,Z1859,Z1859⟩,(R Z2784 u120 120),(R Z4452 u90 90)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5646 u90 90),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u56 Z2068 56),(R Z7402 u30 30),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R Z3153 u93 93),(R Z4832 u90 90)⟩,⟨⟨Z1099,(R Z5866 u124 124),Z1099,Z1099⟩,⟨(R u107 (R u76 Z2275 76) 107),Z7608,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3575,(R (R Z5132 u78 78) u91 91)⟩⟩,⟨⟨⟨Z139,Z5305,Z139,Z139⟩,⟨(R u29 Z1584 29),Z6942,(R u29 Z1584 29),(R u29 Z1584 29)⟩,(R u113 Z2552 113),(R Z4124 u78 78)⟩,⟨⟨Z386,Z5474,Z386,Z386⟩,⟨(R u109 Z1918 109),(R Z7299 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u56 Z2850 56),Z4632⟩,⟨⟨(R u76 Z810 76),(R Z5691 u91 91),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7431,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R Z3208 u128 128),Z4892⟩,⟨⟨Z1138,(R Z6248 u16 16),Z1138,Z1138⟩,⟨(R u109 Z2320 109),(R Z7658 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3671,(R (R Z5175 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5345 u84 84) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 Z1659 96),Z6988,(R u96 Z1659 96),(R u96 Z1659 96)⟩,Z2626,Z4220⟩,⟨⟨Z478,(R Z5506 u124 124),Z478,Z478⟩,⟨Z1989,(R Z7327 u16 16),Z1989,Z1989⟩,Z2959,(R Z4724 u124 124)⟩,⟨⟨Z928,(R Z5804 u124 124),Z928,Z928⟩,⟨(R u43 Z2210 43),(R (R Z7488 u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3319,(R (R Z5073 u78 78) u84 84)⟩,⟨⟨(R u23 Z1158 23),(R (R Z6489 u64 64) u128 128),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u45 Z2338 45),(R Z7701 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3718,(R Z5200 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5242 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1254,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1254,Z1254⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7814 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3858⟩,⟨⟨(R u23 Z303 23),(R Z5395 u84 84),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1782,Z7114,Z1782,Z1782⟩,(R u56 Z2748 56),(R Z4322 u91 91)⟩,⟨⟨(R u76 Z613 76),(R Z5631 u90 90),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z2054,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2054,Z2054⟩,(R Z3076 u28 28),(R (R Z4786 u84 84) u90 90)⟩,⟨⟨Z1005,Z5841,Z1005,Z1005⟩,⟨(R u107 Z2241 107),Z7571,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3462,(R Z5101 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5286,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1383 u28 28),Z6904,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u113 Z2515 113),Z3883⟩,⟨⟨(R Z351 u87 87),(R Z5438 u90 90),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1875,(R (R Z7226 u64 64) u128 128),Z1875,Z1875⟩,(R u56 Z2795 56),(R Z4482 u91 91)⟩,⟨⟨(R Z746 u16 16),(R Z5674 u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2079,(R (R Z7410 u64 64) u128 128),Z2079,Z2079⟩,(R (R Z3181 u30 30) u64 64),(R Z4837 u90 90)⟩,⟨⟨Z1107,Z5972,Z1107,Z1107⟩,⟨(R u45 Z2301 45),(R (R Z7617 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3591,(R (R Z5137 u78 78) u91 91)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5312,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u29 Z1588 29),Z6959,(R u29 Z1588 29),(R u29 Z1588 29)⟩,(R u113 Z2556 113),(R (R Z4142 u78 78) u91 91)⟩,⟨⟨Z401,Z5480,Z401,Z401⟩,⟨Z1943,(R Z7305 u16 16),Z1943,Z1943⟩,(R (R u56 Z2861 56) u64 64),Z4656⟩,⟨⟨(R u96 (R u76 Z820 76) 96),(R Z5697 u91 91),(R u96 (R u76 Z820 76) 96),(R u96 (R u76 Z820 76) 96)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7443 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z3232 u64 64),(R Z4902 u124 124)⟩,⟨⟨Z1142,Z6304,Z1142,Z1142⟩,⟨(R u109 Z2326 109),Z7664,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3680,(R Z5181 u78 78)⟩⟩,⟨⟨⟨Z258,(R (R Z5350 u84 84) u90 90),Z258,Z258⟩,⟨(R u96 (R u92 Z1668 92) 96),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u96 (R u92 Z1668 92) 96),(R u96 (R u92 Z1668 92) 96)⟩,(R u56 Z2647 56),Z4246⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5591 u90 90) u91 91),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z2015,(R Z7332 u16 16),Z2015,Z2015⟩,Z2989,(R (R Z4752 u78 78) u84 84)⟩,⟨⟨(R (R Z933 u84 84) u90 90),Z5810,(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨(R u43 Z2216 43),Z7507,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3357,(R (R Z5080 u78 78) u84 84)⟩,⟨⟨(R u23 Z1164 23),(R Z6594 u30 30),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u109 Z2358 109),(R (R Z7711 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3735,(R (R Z5205 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5249 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1301 u90 90) u91 91) u93 93),(R (R Z6792 u64 64) u128 128),(R (R (R Z1301 u90 90) u91 91) u93 93),(R (R (R Z1301 u90 90) u91 91) u93 93)⟩,⟨(R Z2484 u128 128),Z7833,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3863⟩,⟨⟨(R u23 Z310 23),(R Z5403 u84 84),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u107 Z1818 107),(R Z7173 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2768,Z4364⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5636 u90 90),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z2058,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2058,Z2058⟩,(R u45 Z3108 45),(R Z4797 u84 84)⟩,⟨⟨(R (R Z1089 u87 87) u93 93),(R Z5850 u124 124),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u43 Z2245 43),(R Z7579 u30 30),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3495,(R (R Z5121 u78 78) u90 90)⟩⟩,⟨⟨⟨Z87,Z5292,Z87,Z87⟩,⟨(R (R u29 Z1488 29) u30 30),(R Z6919 u16 16),(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,(R u113 Z2519 113),(R Z3980 u78 78)⟩,⟨⟨Z360,(R Z5445 u91 91),Z360,Z360⟩,⟨Z1883,(R Z7263 u30 30),Z1883,Z1883⟩,(R Z2834 u120 120),(R (R Z4502 u91 91) u124 124)⟩,⟨⟨Z750,(R Z5681 u91 91),Z750,Z750⟩,⟨Z2086,Z7415,Z2086,Z2086⟩,Z3191,(R Z4847 u91 91)⟩,⟨⟨(R Z1119 u30 30),(R Z6038 u16 16),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u45 Z2310 45),(R (R Z7632 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3613,(R Z5164 u78 78)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5321 u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u23 Z1592 23),Z6969,(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u113 Z2602 113),(R Z4166 u78 78)⟩,⟨⟨Z429,Z5487,Z429,Z429⟩,⟨Z1964,(R Z7312 u16 16),Z1964,Z1964⟩,(R u49 Z2902 49),(R Z4684 u124 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5705 u91 91) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2177,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2177,Z2177⟩,Z3237,(R (R Z5060 u78 78) u90 90)⟩,⟨⟨Z1146,(R (R Z6348 u64 64) u128 128),Z1146,Z1146⟩,⟨(R u45 Z2330 45),Z7678,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3686,(R Z5186 u78 78)⟩⟩,⟨⟨⟨Z267,(R (R Z5357 u84 84) u91 91),Z267,Z267⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7027,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R (R Z2677 u84 84) u120 120),(R (R Z4264 u84 84) u90 90)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z5596 u90 90) u91 91),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z2021,(R Z7338 u16 16),Z2021,Z2021⟩,(R (R Z2996 u90 90) u124 124),(R Z4762 u78 78)⟩,⟨⟨(R (R (R Z984 u84 84) u87 87) u91 91),Z5823,(R (R (R Z984 u84 84) u87 87) u91 91),(R (R (R Z984 u84 84) u87 87) u91 91)⟩,⟨(R u43 Z2224 43),(R Z7513 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3394,(R (R (R Z5085 u78 78) u84 84) u124 124)⟩,⟨⟨(R u23 Z1173 23),(R (R Z6649 u64 64) u128 128),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R Z2381 u78 78),(R (R (R Z7781 u30 30) u64 64) u128 128),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3759,(R Z5210 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20185 ok20185)
