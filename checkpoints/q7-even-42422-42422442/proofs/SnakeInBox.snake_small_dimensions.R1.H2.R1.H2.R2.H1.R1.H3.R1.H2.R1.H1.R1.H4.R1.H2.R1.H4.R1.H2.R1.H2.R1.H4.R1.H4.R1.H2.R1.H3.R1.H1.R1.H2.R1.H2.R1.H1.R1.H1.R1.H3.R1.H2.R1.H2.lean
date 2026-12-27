import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s33533 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 57349) (lf 57349)) (node (lf 90067113590792198824411146) (lf 86869472280606) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490512007) (lf 9372026969911710318676) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 15973417070) (lf 1908841) (lf 1908841))) (node (node (lf 756688309476966532) (lf 92369915854888) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7583703087) (lf 819749693805674540) (lf 7583703087) (lf 7583703087)) (node (lf 131405532684431) (lf 127557510299752) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773485263) (lf 8781496945983028166692) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12282175639) (lf 14228676692) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651925158) (lf 13825065006) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827033) (lf 8560226073697495678984) (lf 1827033) (lf 1827033)) (node (lf 1693419988264583256) (lf 9002866888664269963312) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1351717) (lf 9371846792941266337816) (lf 1351717) (lf 1351717)) (node (lf 69823216705591) (lf 12483231802) (lf 69823216705591) (lf 69823216705591)) (node (lf 778319) (lf 7231970434992514236436) (lf 778319) (lf 778319)) (lf 3326245))) (node (node (node (lf 1335443) (lf 3162479) (lf 1335443) (lf 1335443)) (node (lf 59927477723179) (lf 900812289283047464) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912455614661) (lf 1044951121154342920) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080992019110461640) (lf 127556503011396) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11543855236) (lf 1080971124496269356) (lf 11543855236) (lf 11543855236)) (node (lf 1080969475564863656) (lf 11543347244) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 53331750395977) (lf 90169080578056) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695729) (lf 7674692302657953431590) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 101715094462601) (lf 6198817661073102192664) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638710399027) (lf 7600896327959819272246) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973385289) (lf 6272631653468280750094) (lf 5973385289) (lf 5973385289)) (node (lf 115457101795695841518534718) (lf 8560145031993947045938) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 100616656707719) (lf 10201530392) (lf 100616656707719) (lf 100616656707719)) (node (lf 140200551866551) (lf 1144019866924712000) (lf 140200551866551) (lf 140200551866551)) (node (lf 1892581) (lf 129753378816036) (lf 1892581) (lf 1892581)) (lf 3506485))) (node (node (node (lf 11074183301) (lf 3473785) (lf 11074183301) (lf 11074183301)) (node (lf 12685025453) (lf 102265856147496) (lf 12685025453) (lf 12685025453)) (node (lf 8560226109437932765320) (lf 1728696) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15772246187) (lf 8560036937906308562980) (lf 15772246187) (lf 15772246187))) (node (node (lf 5435940873) (lf 1008913531129298998) (lf 5435940873) (lf 5435940873)) (node (lf 4094058533) (lf 100060658843694) (lf 4094058533) (lf 4094058533)) (node (lf 131956429430990) (lf 6493992579054663139336) (lf 131956429430990) (lf 131956429430990)) (node (lf 16175145137) (lf 7231970447087142141994) (lf 16175145137) (lf 16175145137))) (node (node (lf 1532059) (lf 756688308335345688) (lf 1532059) (lf 1532059)) (node (lf 105015911211163) (lf 1144014369366573110) (lf 105015911211163) (lf 105015911211163)) (node (lf 761931) (lf 9003074035555431710734) (lf 761931) (lf 761931)) (node (lf 16107962560) (lf 8560145037491505184828) (lf 16107962560) (lf 16107962560))) (node (node (lf 26940786647049) (lf 837756396002197534) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691421881) (lf 13422395464) (lf 106115691421881) (lf 106115691421881)) (node (lf 7315726437) (lf 97867943788586) (lf 7315726437) (lf 7315726437)) (lf 3547567))) (node (node (node (lf 11208417415) (lf 1080971123154092056) (lf 11208417415) (lf 11208417415)) (node (lf 61026049810471) (lf 1080956277062467624) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249124504285802504260) (lf 1004400584444756004) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 69826572574823) (lf 8707655926492527198244) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1677893637) (lf 927851487487967304) (lf 1677893637) (lf 1677893637)) (node (lf 11437512784544503578646) (lf 954868679756480558) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 134704738771093) (lf 7231916385199915925512) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443539668) (lf 936849889374634032) (lf 16443539668) (lf 16443539668))) (node (node (lf 10551960982613777367054) (lf 819738703118647320) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12685107373) (lf 105565599039546) (lf 12685107373) (lf 12685107373)) (node (lf 1826971) (lf 828752501322055700) (lf 1826971) (lf 1826971)) (node (lf 3391763) (lf 8560172060188781084734) (lf 3391763) (lf 3391763))) (node (node (lf 128104984289445) (lf 9371783745845017919518) (lf 128104984289445) (lf 128104984289445)) (node (lf 46734412161093) (lf 1144037459110920268) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 129754184122416) (lf 16443547845) (lf 16443547845)) (lf 3457359)))) (node (node (node (node (lf 1106053) (lf 3539297) (lf 1106053) (lf 1106053)) (node (lf 129205167038635) (lf 9371873817837565493278) (lf 129205167038635) (lf 129205167038635)) (node (lf 1646665) (lf 131956428636256) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 114361826410556) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 900812294652502148) (lf 864783498371137576) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 4362477613) (lf 94566053429292) (lf 4362477613) (lf 4362477613)) (node (lf 8781650092566125265038) (lf 950367286131720252) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080995317913796814) (lf 8707908128071660404772) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12282224791) (lf 15033172003) (lf 12282224791) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 14227767342) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728711) (lf 93468018163726) (lf 1728711) (lf 1728711)) (node (lf 8523833403) (lf 8707908134668730171440) (lf 8523833403) (lf 8523833403))) (node (node (lf 125905692598437) (lf 10201169944) (lf 125905692598437) (lf 125905692598437)) (node (lf 34638307647519) (lf 7822320312737077985344) (lf 34638307647519) (lf 34638307647519)) (node (lf 1827023) (lf 9003056024455457079316) (lf 1827023) (lf 1827023)) (lf 3326247))) (node (node (node (lf 2483101701) (lf 3309935) (lf 2483101701) (lf 2483101701)) (node (lf 59927477723173) (lf 1008898681950552104) (lf 59927477723173) (lf 59927477723173)) (node (lf 119311039013061) (lf 950349691261059092) (lf 119311039013061) (lf 119311039013061)) (node (lf 1080992018976014504) (lf 129756331606096) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 3154370575) (lf 1144021519279570988) (lf 3154370575) (lf 3154370575)) (node (lf 1080969475564863656) (lf 113261241024556) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6510223437) (lf 97865662087176) (lf 6510223437) (lf 6510223437)) (node (lf 13577312605488242360368) (lf 828759099868315690) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 119309428007049) (lf 7379409281792660979736) (lf 119309428007049) (lf 119309428007049)) (node (lf 94902964506261946789871642) (lf 102266795671606) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8120967257) (lf 6936741461720796839950) (lf 8120967257) (lf 8120967257)) (node (lf 17114783983) (lf 1062952878501363772) (lf 17114783983) (lf 17114783983))) (node (node (lf 819747502366670982) (lf 6862945487022662680606) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1144019871287689398) (lf 9371873836529263165504) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1876131) (lf 96768163708966) (lf 1876131) (lf 1876131)) (lf 3506487))) (node (node (node (lf 1006706695) (lf 3219847) (lf 1006706695) (lf 1006706695)) (node (lf 15906349229) (lf 7822284270745919422504) (lf 15906349229) (lf 15906349229)) (node (lf 1663051) (lf 14966833214) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144620) (lf 6936741473815424745508) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 149538950201352) (lf 102265521111098) (lf 149538950201352) (lf 149538950201352)) (node (lf 7852154917) (lf 12214255662) (lf 7852154917) (lf 7852154917)) (node (lf 679955) (lf 8707601867903835865096) (lf 679955) (lf 679955)) (node (lf 16846332147) (lf 8781496949281563050026) (lf 16846332147) (lf 16846332147))) (node (node (lf 12550627467) (lf 94568200896536) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 8855392018564662329398) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 680011) (lf 96766955749396) (lf 680011) (lf 680011)) (node (lf 3350935) (lf 8560172059089269456956) (lf 3350935) (lf 3350935))) (node (node (lf 10920940892388331913224) (lf 1008893184392413214) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12953575601) (lf 123158724870216) (lf 12953575601) (lf 12953575601)) (node (lf 7852630117) (lf 107763548586026) (lf 7852630117) (lf 7852630117)) (lf 3293509))) (node (node (node (lf 1677795335) (lf 1144003925751349272) (lf 1677795335) (lf 1677795335)) (node (lf 34637770711055) (lf 8265069178910537269288) (lf 34637770711055) (lf 34637770711055)) (node (lf 100948774286038799349235726) (lf 1044957720103157796) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438291535) (lf 8707664933691781955620) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10268876933) (lf 123156241842252) (lf 10268876933) (lf 10268876933)) (node (lf 101717107957911) (lf 1144019866924613678) (lf 101717107957911) (lf 101717107957911)) (node (lf 8117540287063797563540) (lf 1044936277747367944) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8121147495) (lf 1098979475960266800) (lf 8121147495) (lf 8121147495))) (node (node (lf 999886538786652302) (lf 102264782405656) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738356244535) (lf 900822188109135930) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056395) (lf 6494019607249497178132) (lf 2056395) (lf 2056395)) (node (lf 3473689) (lf 9003074061943710777406) (lf 3473689) (lf 3473689))) (node (node (lf 101716705222793) (lf 7822284265248361283614) (lf 101716705222793) (lf 101716705222793)) (node (lf 125908377215173) (lf 116562057658446) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944167) (lf 103366038880306) (lf 7449944167) (lf 7449944167)) (lf 3391829)))) (node (node (node (node (lf 1597573) (lf 3211625) (lf 1597573) (lf 1597573)) (node (lf 8633913990596238000266) (lf 123155906297886) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729796874309) (lf 16107110512) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751456828358694338600) (lf 134153036005436) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1400971) (lf 1080956280485314600) (lf 1400971) (lf 1400971)) (node (lf 7583703081) (lf 837764093791649836) (lf 7583703081) (lf 7583703081)) (node (lf 53331750412365) (lf 6272532570977943535624) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974385) (lf 828759099599880230) (lf 1974385) (lf 1974385))) (node (node (lf 1261021641035644936) (lf 1144037463741677664) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106115288604825) (lf 131949449314350) (lf 106115288604825) (lf 106115288604825)) (node (lf 2023647) (lf 103363622961166) (lf 2023647) (lf 2023647)) (node (lf 16846315707) (lf 9003074054247129382960) (lf 16846315707) (lf 16846315707))) (node (node (lf 1026913085091496068) (lf 8265096191712208519192) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 96114251527134608856891438) (lf 109964048269376) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 12986944728738600517712) (lf 96768029491236) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244331))) (node (node (node (lf 4630814725) (lf 3457393) (lf 4630814725) (lf 4630814725)) (node (lf 103915460059301) (lf 1144006672784932904) (lf 103915460059301) (lf 103915460059301)) (node (lf 119310502109321) (lf 14161313828) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040960235) (lf 130857453863016) (lf 16040960235) (lf 16040960235))) (node (node (lf 113810124955787) (lf 131954482479150) (lf 113810124955787) (lf 113810124955787)) (node (lf 102816619585683) (lf 1080958476622889004) (lf 102816619585683) (lf 102816619585683)) (node (lf 7583965257) (lf 107761266884616) (lf 7583965257) (lf 7583965257)) (node (lf 16175194345) (lf 8560081977201117233194) (lf 16175194345) (lf 16175194345))) (node (node (lf 7969822186296669536392) (lf 711652312061558808) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105016045559979) (lf 8855301946572114755638) (lf 105016045559979) (lf 105016045559979)) (node (lf 8120901657) (lf 8781442890692871716878) (lf 8120901657) (lf 8120901657)) (node (lf 17114734817) (lf 1098982775032021054) (lf 17114734817) (lf 17114734817))) (node (node (lf 1035927981061849222) (lf 8264898036627138740254) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1144019321196298398) (lf 1008911877701107776) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1892515) (lf 104464745218086) (lf 1892515) (lf 1892515)) (lf 3277119))) (node (node (node (lf 2617434119) (lf 3408255) (lf 2617434119) (lf 2617434119)) (node (lf 26941189349391) (lf 900812289551695912) (lf 26941189349391) (lf 26941189349391)) (node (lf 15772278987) (lf 15839518828) (lf 15772278987) (lf 15772278987)) (node (lf 131957302051044) (lf 8707628904894762926116) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 82814444134824463330082835) (lf 900825489529700416) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7852236821) (lf 1008908577555300398) (lf 7852236821) (lf 7852236821)) (node (lf 1728659) (lf 8560036922513145774088) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 8707908131370195288106) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1548437) (lf 83567984361496) (lf 1548437) (lf 1548437)) (node (lf 9224227823600260169882) (lf 123157516910646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007643) (lf 104463537258516) (lf 1007643) (lf 1007643)) (node (lf 3293449) (lf 8707800054874742849596) (lf 3293449) (lf 3293449))) (node (node (lf 101716705222823) (lf 6863008537417445982238) (lf 101716705222823) (lf 101716705222823)) (node (lf 12953526449) (lf 139651399532616) (lf 12953526449) (lf 12953526449)) (node (lf 6778560549) (lf 134151828045866) (lf 6778560549) (lf 6778560549)) (lf 3408201))) (node (node (node (lf 40134926082057) (lf 1008913529518686238) (lf 40134926082057) (lf 40134926082057)) (node (lf 1450033) (lf 116559507521576) (lf 1450033) (lf 1450033)) (node (lf 114912858300615) (lf 1044957720237375526) (lf 114912858300615) (lf 114912858300615)) (node (lf 110620845065368920025317422) (lf 1062950678135930916) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 954846693886673028) (lf 1597516) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135802505339063) (lf 1144024264971190318) (lf 135802505339063) (lf 135802505339063)) (node (lf 974937) (lf 7674692286165279014920) (lf 974937) (lf 974937)) (node (lf 17114783987) (lf 8560136023695180660784) (lf 17114783987) (lf 17114783987))) (node (node (lf 8191210140077751713934) (lf 8265006119719660945432) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356211759) (lf 113262180548666) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810525) (lf 8707655917696434176020) (lf 1810525) (lf 1810525)) (node (lf 3440927) (lf 8781713142954398154832) (lf 3440927) (lf 3440927))) (node (node (lf 6789194545579406164104) (lf 105563719991326) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 954873085387358340) (lf 131955220676686) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577798375) (lf 129754318340146) (lf 16577798375) (lf 16577798375)) (lf 3359063)))) (node (node (node (node (lf 1597575) (lf 3178861) (lf 1597575) (lf 1597575)) (node (lf 33538393350187) (lf 94569274638376) (lf 33538393350187) (lf 33538393350187)) (node (lf 99135754527527676485877828) (lf 1004392885984198664) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789388489) (lf 129755123646526) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476885643) (lf 107213927055404) (lf 11476885643) (lf 11476885643)) (node (lf 132503030833321) (lf 109962706092076) (lf 132503030833321) (lf 132503030833321)) (node (lf 5436465225) (lf 8559928836122088685576) (lf 5436465225) (lf 5436465225)) (node (lf 62129856913489) (lf 846777896155971622) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1261056275853262856) (lf 1335416) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 101717040758936) (lf 139646433427502) (lf 101717040758936) (lf 101717040758936)) (node (lf 2023575) (lf 127552879132686) (lf 2023575) (lf 2023575)) (node (lf 14093884496544902529118) (lf 1071957878330212402) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88859811120685952419553314) (lf 8855446045267516456984) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 106115691372703) (lf 1008911876090331200) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457315920) (lf 104464611000356) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211569))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (node (lf 15906218155) (lf 7379535391378320605224) (lf 15906218155) (lf 15906218155)) (node (lf 128107132035209) (lf 14161412144) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846282987) (lf 134156391448686) (lf 16846282987) (lf 16846282987))) (node (node (lf 113259295359110) (lf 139648916504622) (lf 113259295359110) (lf 113259295359110)) (node (lf 1089973376620322978) (lf 1144008871808794668) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 132506252353743) (lf 130851011411976) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175177961) (lf 846777896424407082) (lf 16175177961) (lf 16175177961))) (node (node (lf 3959676955) (lf 7084306412609045069848) (lf 3959676955) (lf 3959676955)) (node (lf 103916399583387) (lf 8855337975369133785142) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101272265) (lf 8560136005003482988558) (lf 15101272265) (lf 15101272265)) (node (lf 17047617760) (lf 1062977067757174888) (lf 17047617760) (lf 17047617760))) (node (node (lf 57727112241189) (lf 8855211861385427648542) (lf 57727112241189) (lf 57727112241189)) (node (lf 175926223028284) (lf 12885884992) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990851) (lf 129753513033766) (lf 1990851) (lf 1990851)) (lf 3440961))) (node (node (node (lf 13355786375) (lf 3539327) (lf 13355786375) (lf 13355786375)) (node (lf 61026184060967) (lf 109962437656616) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162629) (lf 1004393987374891044) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307833233580) (lf 828759099465662500) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7748434236364146507923) (lf 105564055994432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 1144016568389681198) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 8707628889501600137224) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443654372) (lf 8707664940288851722288) (lf 16443654372) (lf 16443654372))) (node (node (lf 1302559) (lf 1143997876691910680) (lf 1302559) (lf 1302559)) (node (lf 4362575917) (lf 139650191573046) (lf 4362575917) (lf 4362575917)) (node (lf 2056413) (lf 134150351650836) (lf 2056413) (lf 2056413)) (node (lf 3440913) (lf 8781713131959281877052) (lf 3440913) (lf 3440913))) (node (node (lf 128105521160359) (lf 9371765731446508404766) (lf 128105521160359) (lf 128105521160359)) (node (lf 1614019) (lf 14227767372) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 104465416306736) (lf 15638241445) (lf 15638241445)) (lf 3457357))) (node (node (node (lf 110512261111943) (lf 10603749406) (lf 110512261111943) (lf 110512261111943)) (node (lf 3288719401) (lf 131952670539816) (lf 3288719401) (lf 3288719401)) (node (lf 131405666967695) (lf 1071972721602969648) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192090831) (lf 7231970443788607258660) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3691241495) (lf 1008922877850550356) (lf 3691241495) (lf 3691241495)) (node (lf 105015642841239) (lf 622638) (lf 105015642841239) (lf 105015642841239)) (node (lf 581655) (lf 7231979435594699227144) (lf 581655) (lf 581655)) (node (lf 16577781943) (lf 7674701315354766327856) (lf 16577781943) (lf 16577781943))) (node (node (lf 1351843) (lf 900803493458673688) (lf 1351843) (lf 1351843)) (node (lf 69823350956079) (lf 1008908579166224442) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101305045) (lf 9002812830075578630164) (lf 15101305045) (lf 15101305045)) (lf 3178789)) (node (node (lf 8560118009301034123400) (lf 109961766567966) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5302198343) (lf 1008922872817385556) (lf 5302198343) (lf 5302198343)) (node (lf 16040911015) (lf 13154844740) (lf 16040911015) (lf 16040911015)) (lf 3539287))))) (node (node (node (node (node (lf 90117) (lf 3473761) (lf 90117) (lf 90117)) (node (lf 90068884532267570048622626) (lf 10603823134) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 15503843527) (lf 14228062292) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642341) (lf 16376070260) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 900803497552822404) (lf 819747502097350696) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 35737416605737) (lf 837764092583591980) (lf 35737416605737) (lf 35737416605737)) (node (lf 8781650092566125297862) (lf 129756533555308) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773452495) (lf 9002857874867945439268) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10671546515) (lf 1144030864524427348) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361651925142) (lf 1008922871206674478) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777863) (lf 9003074032256896827400) (lf 1777863) (lf 1777863)) (node (lf 1693419988264484952) (lf 8560226095687728234544) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 3020234789) (lf 927825091357147160) (lf 3020234789) (lf 3020234789)) (node (lf 34638576082975) (lf 1144016568390189114) (lf 34638576082975) (lf 34638576082975)) (node (lf 1040479) (lf 8781496937186935144468) (lf 1040479) (lf 1040479)) (lf 3162407))) (node (node (node (lf 1597587) (lf 3211631) (lf 1597587) (lf 1597587)) (node (lf 33538393350181) (lf 92364077383720) (lf 33538393350181) (lf 33538393350181)) (node (lf 110514274869385) (lf 1044957718224109576) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080992019110461608) (lf 129755526299716) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1171471) (lf 11544059948) (lf 1171471) (lf 1171471)) (node (lf 131953275011240) (lf 1144008871808434220) (lf 131953275011240) (lf 131953275011240)) (node (lf 62127843418185) (lf 91268592222216) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722499121) (lf 8560136018197622521894) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 101715094446217) (lf 711652307095502872) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638710399019) (lf 7822257256844736544822) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901717) (lf 6936714440123032567822) (lf 8120901717) (lf 8120901717)) (node (lf 17114816759) (lf 8707718984583891894322) (lf 17114816759) (lf 17114816759))) (node (node (lf 127005875314855) (lf 1143997876692516888) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200551866527) (lf 8265069192104676802624) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925349) (lf 130852890460196) (lf 1925349) (lf 1925349)) (lf 3359031))) (node (node (node (lf 13221666949) (lf 3506553) (lf 13221666949) (lf 13221666949)) (node (lf 15906250925) (lf 9371783751342576058408) (lf 15906250925) (lf 15906250925)) (node (lf 8560262138234951729288) (lf 1827000) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9224444023324234301610) (lf 6494019616045590200356) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5436219407) (lf 100066497855542) (lf 5436219407) (lf 5436219407)) (node (lf 4094058517) (lf 954863182198259758) (lf 4094058517) (lf 4094058517)) (node (lf 131956429430984) (lf 828752500516749320) (lf 131956429430984) (lf 131956429430984)) (node (lf 16174948529) (lf 7674692304856976687146) (lf 16174948529) (lf 16174948529))) (node (node (lf 10671579275) (lf 92369177608216) (lf 10671579275) (lf 10671579275)) (node (lf 138001528610987) (lf 8265069186607118663734) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007709) (lf 90169885884436) (lf 1007709) (lf 1007709)) (node (lf 3162371) (lf 8707718990081450033212) (lf 3162371) (lf 3162371))) (node (node (lf 57727649128485) (lf 864777994169073694) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691421873) (lf 8265096218100487585864) (lf 106115691421873) (lf 106115691421873)) (node (lf 7852597349) (lf 12349423658) (lf 7852597349) (lf 7852597349)) (lf 3178821))) (node (node (node (lf 13356032135) (lf 89620399194136) (lf 13356032135) (lf 13356032135)) (node (lf 34637770743823) (lf 92367030419496) (lf 34637770743823) (lf 34637770743823)) (node (lf 1695823) (lf 122607895871524) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 9002803831672416895012) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5704458261) (lf 13423108168) (lf 5704458261) (lf 5704458261)) (node (lf 11437512784544503480342) (lf 1008911876090232878) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 134705007206549) (lf 7674638242969750470664) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023543) (lf 1044936280431722544) (lf 2023543) (lf 2023543))) (node (node (lf 86441664369572064459407374) (lf 100065759117336) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559213) (lf 9371810782835944980538) (lf 12953559213) (lf 12953559213)) (node (lf 1728715) (lf 6936714443421567451156) (lf 1728715) (lf 1728715)) (node (lf 3375385) (lf 8560226103384309628990) (lf 3375385) (lf 3375385))) (node (node (lf 101716168319113) (lf 7379562407478526738462) (lf 101716168319113) (lf 101716168319113)) (node (lf 97926681079912863791333380) (lf 16107044940) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 130853695766576) (lf 16443547813) (lf 16443547813)) (lf 3490127)))) (node (node (node (node (lf 1138821) (lf 3162467) (lf 1138821) (lf 1138821)) (node (lf 837764100167843978) (lf 954849990474891294) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57729259987013) (lf 15033368672) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500509225) (lf 127555966140476) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 2885804043) (lf 92369916100648) (lf 2885804043) (lf 2885804043)) (node (lf 7583703085) (lf 11543101484) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092016033906830) (lf 1071972722408276028) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144046262788374734) (lf 8781713118765142343716) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 12282159239) (lf 15033720928) (lf 12282159239) (lf 12282159239)) (node (lf 106115288719529) (lf 1080987063388209198) (lf 106115288719529) (lf 106115288719529)) (node (lf 2023635) (lf 96766553096206) (lf 2023635) (lf 2023635)) (node (lf 17114816755) (lf 8781695110963702595632) (lf 17114816755) (lf 17114816755))) (node (node (lf 774711505958748292) (lf 1143997876692156440) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 69823216672815) (lf 8265042170506912530496) (lf 69823216672815) (lf 69823216672815)) (node (lf 2089183) (lf 9003074038853966594068) (lf 2089183) (lf 2089183)) (lf 3457321))) (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 1080956277062221864) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035269) (lf 1004392886789505044) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 130855843250256) (lf 7449976939) (lf 7449976939))) (node (node (lf 5301854223) (lf 100066497314862) (lf 5301854223) (lf 5301854223)) (node (lf 1466419) (lf 9371873825534146887724) (lf 1466419) (lf 1466419)) (node (lf 7583965261) (lf 12349145096) (lf 7583965261) (lf 7583965261)) (node (lf 132507192107241) (lf 6936768498711723900970) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 828746454143238280) (lf 711652309108768792) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 94905178124558541550665770) (lf 9371783759039157452854) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510288921) (lf 8707628892800135020558) (lf 6510288921) (lf 6510288921)) (node (lf 17114783935) (lf 1071960077756121148) (lf 17114783935) (lf 17114783935))) (node (node (lf 1035927981128999074) (lf 7084306415907579953182) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 9371810785588751548574) (lf 8855392024062220468288) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1925351) (lf 97867675353126) (lf 1925351) (lf 1925351)) (lf 3359035))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (node (lf 8707709976289488486564) (lf 8265006128515753967656) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302231115) (lf 14161674320) (lf 5302231115) (lf 5302231115)) (node (lf 110016382146554406048989228) (lf 7010528450110397169700) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 149538950479886) (lf 12483584058) (lf 149538950479886) (lf 149538950479886)) (node (lf 7852154901) (lf 1144014369366392878) (lf 7852154901) (lf 7852154901)) (node (lf 1745107) (lf 6494001586253917896712) (lf 1745107) (lf 1745107)) (node (lf 16443662515) (lf 9002857878166480322602) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269909) (lf 9371720692151699734552) (lf 1269909) (lf 1269909)) (node (lf 9224227824150620029082) (lf 116560447045686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1007699) (lf 97866467393556) (lf 1007699) (lf 1007699)) (node (lf 3482023) (lf 8781532987974186729532) (lf 3482023) (lf 3482023))) (node (node (lf 97318121824421) (lf 86869472034846) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115557171377) (lf 131954818023496) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315693637) (lf 114360618450986) (lf 7315693637) (lf 7315693637)) (lf 3342661))) (node (node (node (lf 2751668233) (lf 107212987285534) (lf 2751668233) (lf 2751668233)) (node (lf 61027123585063) (lf 113260972589096) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644900102929465358) (lf 1098994318561935396) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438094895) (lf 9002812838871671652388) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14295441557) (lf 123158389325900) (lf 14295441557) (lf 14295441557)) (node (lf 135802102669491) (lf 1008916274136809518) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406036) (lf 1098979473275912200) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147447) (lf 7010609521500759752752) (lf 8121147447) (lf 8121147447))) (node (node (lf 999903581552459926) (lf 9371783742546483036184) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738356244527) (lf 109963645616186) (lf 35738356244527) (lf 35738356244527)) (node (lf 1663131) (lf 8707628896098669903892) (lf 1663131) (lf 1663131)) (node (lf 3490073) (lf 9003074065242245660740) (lf 3490073) (lf 3490073))) (node (node (lf 128105521225897) (lf 8265006123018195828766) (lf 128105521225897) (lf 128105521225897)) (node (lf 117111478853765) (lf 8855446074954330406990) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 104465550524466) (lf 7047274535) (lf 7047274535)) (lf 3473749)))) (node (node (node (node (lf 1138823) (lf 3228009) (lf 1138823) (lf 1138823)) (node (lf 1053944578863022218) (lf 131951999451166) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535120437257) (lf 139654083887216) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404873) (lf 107764890763326) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1663115) (lf 11275624488) (lf 1663115) (lf 1663115)) (node (lf 7583834161) (lf 837764096744439852) (lf 7583834161) (lf 7583834161)) (node (lf 62127843434573) (lf 6936615357632695353352) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946281) (lf 6936768496512700645414) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330573011789929414664) (lf 16107462768) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 864792845495894168) (lf 16107044910) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1826967) (lf 104463134605326) (lf 1826967) (lf 1826967)) (node (lf 16846250171) (lf 846777896961278002) (lf 16846250171) (lf 16846250171))) (node (node (lf 1026915284114751620) (lf 8855392002071987912728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115691405495) (lf 9371846814931498893376) (lf 106115691405495) (lf 106115691405495)) (node (lf 12986944728738600517712) (lf 97867541135396) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260715))) (node (node (node (lf 1122437) (lf 3482023) (lf 1122437) (lf 1122437)) (node (lf 11611234469) (lf 6863008542915004121128) (lf 11611234469) (lf 11611234469)) (node (lf 128106595131529) (lf 14966620196) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846266603) (lf 134155988795496) (lf 16846266603) (lf 16846266603))) (node (node (lf 113810124955783) (lf 10939727918) (lf 113810124955783) (lf 113810124955783)) (node (lf 133603213631667) (lf 131952938975276) (lf 133603213631667) (lf 133603213631667)) (node (lf 7584096337) (lf 114358336749576) (lf 7584096337) (lf 7584096337)) (node (lf 16175194321) (lf 8707655929791062081578) (lf 16175194321) (lf 16175194321))) (node (node (lf 972878684850667656) (lf 86871619387416) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 138001528627387) (lf 864791192066850870) (lf 138001528627387) (lf 138001528627387)) (node (lf 15101272277) (lf 1098979473678565390) (lf 15101272277) (lf 15101272277)) (node (lf 17114734785) (lf 1044949475108126800) (lf 17114734785) (lf 17114734785))) (node (node (lf 1384489) (lf 92369580261406) (lf 1384489) (lf 1384489)) (node (lf 1581121) (lf 123158187999296) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 107763280150566) (lf 1990891) (lf 1990891)) (lf 3350935))) (node (node (node (lf 9597689991) (lf 3441023) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060971) (lf 7822320299542938452008) (lf 61026184060971) (lf 61026184060971)) (node (lf 13893197963) (lf 15973638254) (lf 13893197963) (lf 13893197963)) (node (lf 1080994218402152620) (lf 8781415881189735350308) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10134659219) (lf 105564055633984) (lf 10134659219) (lf 10134659219)) (node (lf 7852040213) (lf 1080966172666970158) (lf 7852040213) (lf 7852040213)) (node (lf 1744981) (lf 6494019600652427411464) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 8781713122063677227050) (lf 2007157) (lf 2007157))) (node (node (lf 1810581) (lf 927825091356901400) (lf 1810581) (lf 1810581)) (node (lf 1548349) (lf 131953610063926) (lf 1548349) (lf 1548349)) (node (lf 1827037) (lf 114359142055956) (lf 1827037) (lf 1827037)) (node (lf 3326217) (lf 8781587031169715273788) (lf 3326217) (lf 3326217))) (node (node (lf 97318121824393) (lf 7084369466302363254814) (lf 97318121824393) (lf 97318121824393)) (node (lf 869299194305118384) (lf 1008919572671742028) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906709733) (lf 97868346441776) (lf 15906709733) (lf 15906709733)) (lf 3424585))) (node (node (node (lf 79791760605869319544422404) (lf 1080971123556745246) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 35737416622125) (lf 8855446054063609479208) (lf 35737416622125) (lf 35737416622125)) (node (lf 131405666967755) (lf 1044951123838697520) (lf 131405666967755) (lf 131405666967755)) (node (lf 110621361578709332567638062) (lf 1071957877390688292) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1237015) (lf 139651063988300) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 113254932774958) (lf 101717107859607) (lf 101717107859607)) (node (lf 729111) (lf 8560136001704948105224) (lf 729111) (lf 729111)) (node (lf 16577880247) (lf 8707709976285125509168) (lf 16577880247) (lf 16577880247))) (node (node (lf 303139) (lf 864774699392434200) (lf 303139) (lf 303139)) (node (lf 35738356211743) (lf 8265096210403906191418) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321749) (lf 9002803822876323872788) (lf 6510321749) (lf 6510321749)) (node (lf 3473695) (lf 8781713156148537688168) (lf 3473695) (lf 3473695))) (node (node (lf 8560118009301034123428) (lf 9371810767442782191646) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1026930679425286276) (lf 13825409102) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257863) (lf 134152364916786) (lf 15638257863) (lf 15638257863)) (lf 3424599)))) (node (node (node (node (lf 1204363) (lf 3195245) (lf 1204363) (lf 1204363)) (node (lf 59926672416811) (lf 819747494782418984) (lf 59926672416811) (lf 59926672416811)) (node (lf 99135164195684672269221896) (lf 950356287525617672) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789388457) (lf 130854635290686) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624500363) (lf 927836092177694764) (lf 13624500363) (lf 13624500363)) (node (lf 132504104607917) (lf 927836086473424940) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192783) (lf 8781289765007005958152) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913457) (lf 855785095410728998) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1261056275853246472) (lf 1597560) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 864792845495894168) (lf 17046683694) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9076798002143725928598) (lf 129751902421006) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 14093884496544902398014) (lf 1098979476094484530) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88859811084653856798556166) (lf 1008889887468552216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200686117047) (lf 1080969471202000960) (lf 140200686117047) (lf 140200686117047)) (node (lf 1013431976714764496) (lf 107763145932836) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3244337))) (node (node (node (lf 1220741) (lf 3408249) (lf 1220741) (lf 1220741)) (node (lf 103915728511141) (lf 8264979106917989695528) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107668906121) (lf 14966718512) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943819) (lf 6494001601647080685604) (lf 16040943819) (lf 16040943819))) (node (node (lf 113260302033034) (lf 139651063988270) (lf 113260302033034) (lf 113260302033034)) (node (lf 1089971177395601554) (lf 139649520484396) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132506252353737) (lf 134149546344456) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175177937) (lf 1044936280029069354) (lf 16175177937) (lf 16175177937))) (node (node (lf 1302683) (lf 7379454317788934766616) (lf 1302683) (lf 1302683)) (node (lf 138001394393259) (lf 109963377180726) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101272217) (lf 8707709957593427836942) (lf 15101272217) (lf 15101272217)) (node (lf 17047617728) (lf 1099005864776204392) (lf 17047617728) (lf 17047617728))) (node (node (lf 26940786663433) (lf 94568603549726) (lf 26940786663433) (lf 26940786663433)) (node (lf 1441187619047702576) (lf 1144019866925072448) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990819) (lf 130853024677926) (lf 1990819) (lf 1990819)) (lf 3473729))) (node (node (node (lf 10134610055) (lf 878288798956634136) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060943) (lf 9371846801737359360040) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249052440094493458500) (lf 950356289404665892) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 131957302001836) (lf 6936768495413189017636) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 1220629) (lf 12886237248) (lf 1220629) (lf 1220629)) (node (lf 34638307680295) (lf 900825483422728238) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762089264516544363790356) (lf 8781415865796572561416) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443654356) (lf 9002812845468741419056) (lf 16443654356) (lf 16443654356))) (node (node (lf 10551960965571011592206) (lf 7084369463003828371480) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1423172670715281452) (lf 864793388137316410) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1810587) (lf 6272631656766815633428) (lf 1810587) (lf 1810587)) (node (lf 3457297) (lf 9003074060844199149628) (lf 3457297) (lf 3457297))) (node (node (lf 128104447402121) (lf 7084387480700872769566) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630403) (lf 1080987063388209228) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 107763951239216) (lf 16443613413) (lf 16443613413)) (lf 3359055))) (node (node (node (lf 92919001325701) (lf 13087522846) (lf 92919001325701) (lf 92919001325701)) (node (lf 62125695688745) (lf 9372026945722454507560) (lf 62125695688745) (lf 62125695688745)) (node (lf 131405532717255) (lf 1098994319367241776) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203907735783) (lf 7674692301558441803812) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10268893331) (lf 1080980469741125716) (lf 10268893331) (lf 10268893331)) (node (lf 135802505322675) (lf 139646433067054) (lf 135802505322675) (lf 135802505322675)) (node (lf 974871) (lf 7674701293364533772296) (lf 974871) (lf 974871)) (node (lf 1144050111280365750) (lf 8560145030894435418160) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1368227) (lf 7822320290746845429784) (lf 1368227) (lf 1368227)) (node (lf 69823350956063) (lf 123157785346106) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843421) (lf 846777894948012052) (lf 1843421) (lf 1843421)) (lf 3195173)) (node (node (lf 8560118009301034107016) (lf 9371846796239801221150) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 98531217785703672605851654) (lf 123159530176596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 13960151120) (lf 16577781927) (lf 16577781927)) (lf 3318163))))) (node (node (node (node (node (lf 90119) (lf 3490145) (lf 90119) (lf 90119)) (node (lf 90068884478223274941366282) (lf 927828392710619166) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893165191) (lf 1144030862041350228) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642313) (lf 104466221613116) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 900812293645844612) (lf 878301994170105896) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3288703017) (lf 927836086473179180) (lf 3288703017) (lf 3288703017)) (node (lf 8191291231262545068174) (lf 134154580066420) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762366017742) (lf 8707718976887310499876) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12282159251) (lf 1144030866671910996) (lf 12282159251) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 1080980466318344238) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023641) (lf 90169483231246) (lf 2023641) (lf 2023641)) (node (lf 1693419988130267224) (lf 8707800048277673082928) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 88255274378863047984037892) (lf 1008889885857775640) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705583) (lf 139650460008506) (lf 69823216705583) (lf 69823216705583)) (node (lf 778271) (lf 9002857866071852417044) (lf 778271) (lf 778271)) (lf 3211559))) (node (node (node (lf 7158066364012550996100) (lf 3244399) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416805) (lf 927833887449923624) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035271) (lf 14161182740) (lf 128107132035271) (lf 128107132035271)) (node (lf 1049465172316979368) (lf 134153572876356) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5301723147) (lf 13087637548) (lf 5301723147) (lf 5301723147)) (node (lf 131954281685164) (lf 8855364991469339918380) (lf 131954281685164) (lf 131954281685164)) (node (lf 5436448841) (lf 93467615510536) (lf 5436448841) (lf 5436448841)) (node (lf 62129454063665) (lf 8781496947082539794470) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 119307280490633) (lf 6715326495137909162008) (lf 119307280490633) (lf 119307280490633)) (node (lf 33539064487979) (lf 8855274924974350483510) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973385241) (lf 8707601871202370748430) (lf 5973385241) (lf 5973385241)) (node (lf 17114816751) (lf 855787295641944124) (lf 17114816751) (lf 17114816751))) (node (node (lf 127004935774343) (lf 139648178307096) (lf 127004935774343) (lf 127004935774343)) (node (lf 140200551833759) (lf 927847084408291392) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990885) (lf 134151425392676) (lf 1990885) (lf 1990885)) (lf 3408183))) (node (node (node (lf 13221798021) (lf 3539321) (lf 13221798021) (lf 13221798021)) (node (lf 12684992677) (lf 7379562412976084877352) (lf 12684992677) (lf 12684992677)) (node (lf 8560262142083443769480) (lf 14161510460) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 6567806592340562624548) (lf 1941613) (lf 1941613))) (node (node (lf 5436219401) (lf 12215148598) (lf 5436219401) (lf 5436219401)) (node (lf 7852236851) (lf 1008906378532012078) (lf 7852236851) (lf 7852236851)) (node (lf 696403) (lf 6936714436824497684488) (lf 696403) (lf 696403)) (node (lf 8892402629997261095088) (lf 8560136020396645777450) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12550660251) (lf 9371702677753190219800) (lf 12550660251) (lf 12550660251)) (node (lf 138001260109995) (lf 113261912113206) (lf 138001260109995) (lf 138001260109995)) (node (lf 761883) (lf 91269397528596) (lf 761883) (lf 761883)) (node (lf 3252619) (lf 9002866895261339729980) (lf 3252619) (lf 3252619))) (node (node (lf 57727112224777) (lf 900806791724908574) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575613) (lf 8855392028460266979400) (lf 12953575613) (lf 12953575613)) (node (lf 7047258181) (lf 103365502009386) (lf 7047258181) (lf 7047258181)) (lf 3195205))) (node (node (node (lf 7305658333200028598407) (lf 10939990040) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61027123585067) (lf 11274911784) (lf 61027123585067) (lf 61027123585067)) (node (lf 61028331806735) (lf 950362886474530852) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826572574767) (lf 828760198977306660) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10268876947) (lf 13423370312) (lf 10268876947) (lf 10268876947)) (node (lf 105015777091763) (lf 105561169854510) (lf 105015777091763) (lf 105015777091763)) (node (lf 134704470204565) (lf 8560081958509419560968) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147507) (lf 1062950678941237296) (lf 8121147507) (lf 8121147507))) (node (node (lf 105014032031887) (lf 9371765728147973521432) (lf 105014032031887) (lf 105014032031887)) (node (lf 105565801365676) (lf 8265042167208377647162) (lf 105565801365676) (lf 105565801365676)) (node (lf 2056403) (lf 8707601874500905631764) (lf 2056403) (lf 2056403)) (node (lf 3408153) (lf 9002947961154144174142) (lf 3408153) (lf 3408153))) (node (node (lf 128105521160357) (lf 864777994974527518) (lf 128105521160357) (lf 128105521160357)) (node (lf 97926681115941660810297348) (lf 983116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 134152230699056) (lf 15369543845) (lf 15369543845)) (lf 3539279)))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 1204357) (lf 1204357)) (node (lf 1053944578930204834) (lf 116558836432926) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57729796874311) (lf 1144037459111116896) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751488355205487820840) (lf 129754989428796) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1171595) (lf 1008898686447255592) (lf 1171595) (lf 1171595)) (node (lf 4362477609) (lf 819749695282135084) (lf 4362477609) (lf 4362477609)) (node (lf 1712209) (lf 1099008065611399276) (lf 1712209) (lf 1712209)) (node (lf 1144046262788341966) (lf 9003074047650059616292) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 6715326495144419672198) (lf 15033172035) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288719513) (lf 123153356161070) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728663) (lf 97866064740366) (lf 1728663) (lf 1728663)) (node (lf 17114816747) (lf 9003056039848619868208) (lf 17114816747) (lf 17114816747))) (node (node (lf 1026915284316102818) (lf 927825094175735832) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 69823216672799) (lf 8855337980866691924032) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826975) (lf 91270471270436) (lf 1826975) (lf 1826975)) (lf 3162411))) (node (node (node (lf 2483200005) (lf 3375473) (lf 2483200005) (lf 2483200005)) (node (lf 11879686315) (lf 92367030173736) (lf 11879686315) (lf 11879686315)) (node (lf 114912455598217) (lf 122607895740436) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742763) (lf 134154378182736) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301985295) (lf 105564055535662) (lf 5301985295) (lf 5301985295)) (node (lf 3959873587) (lf 116559775957036) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192777) (lf 103363220307976) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194349) (lf 7010555475006696325162) (lf 16175194349) (lf 16175194349))) (node (node (lf 972861642219094152) (lf 7600770210677578252312) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 94905178124558541550665754) (lf 864791189114060854) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901705) (lf 6936768483318561112078) (lf 8120901705) (lf 8120901705)) (node (lf 17114718399) (lf 1098981675520393276) (lf 17114718399) (lf 17114718399))) (node (node (lf 1035920284480454790) (lf 7379454321087469649950) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1144019871287689374) (lf 116561118134336) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1990887) (lf 12349390886) (lf 1990887) (lf 1990887)) (lf 3391803))) (node (node (node (lf 4764803079) (lf 3359103) (lf 4764803079) (lf 4764803079)) (node (lf 26941189349415) (lf 8855301938875533361192) (lf 26941189349415) (lf 26941189349415)) (node (lf 7181279307) (lf 14966980688) (lf 7181279307) (lf 7181279307)) (node (lf 132507057873069) (lf 7674611236765148987428) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1225023082331226120) (lf 13087752250) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 4093943829) (lf 864793387331960878) (lf 4093943829) (lf 4093943829)) (node (lf 1728707) (lf 828753600028393480) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 8707718980185845383210) (lf 16577880243) (lf 16577880243))) (node (node (lf 12684845205) (lf 864774695634190360) (lf 12684845205) (lf 12684845205)) (node (lf 9224227824150619963546) (lf 8855446061760190873654) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1007691) (lf 12349243412) (lf 1007691) (lf 1007691)) (node (lf 3514795) (lf 9002893916859104002108) (lf 3514795) (lf 3514795))) (node (node (lf 101716168335525) (lf 10603577374) (lf 101716168335525) (lf 101716168335525)) (node (lf 12953559225) (lf 9372026963314640552008) (lf 12953559225) (lf 12953559225)) (node (lf 7315693605) (lf 127554758180906) (lf 7315693605) (lf 7315693605)) (lf 3293511))) (node (node (node (lf 4899151881) (lf 819744752982736926) (lf 4899151881) (lf 4899151881)) (node (lf 61026049777679) (lf 8265096200508301541416) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929432590) (lf 1099000915631702052) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110621361578709332567834702) (lf 846777896021753892) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 117108257235077) (lf 131954482479180) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015777091751) (lf 109959216431150) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002017000365523092) (lf 7010609499510527197192) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986896951) (lf 7231970450385677025328) (lf 7986896951) (lf 7986896951))) (node (node (lf 999903581552459918) (lf 7379562404179991855128) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35738356244511) (lf 12482871354) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056347) (lf 6567833605142233874452) (lf 2056347) (lf 2056347)) (node (lf 3522841) (lf 8707908152260916215888) (lf 3522841) (lf 3522841))) (node (node (lf 128104984289417) (lf 8855301933377975222302) (lf 128104984289417) (lf 128104984289417)) (node (lf 125907571875973) (lf 1008919574282502222) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927719) (lf 114361155321906) (lf 7449927719) (lf 7449927719)) (lf 3490133)))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 10604183582) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 17046683768) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404841) (lf 114361960628286) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476787339) (lf 13087604776) (lf 11476787339) (lf 11476787339)) (node (lf 91882494649641645491191848) (lf 102266124582956) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 5436465229) (lf 7010402333927667777544) (lf 5436465229) (lf 5436465229)) (node (lf 62129856946257) (lf 8560081975002093977638) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1261056275853262868) (lf 16107724912) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 105565532897448) (lf 1144046255204073518) (lf 105565532897448) (lf 105565532897448)) (node (lf 2023623) (lf 107761669537806) (lf 2023623) (lf 2023623)) (node (lf 1144052310303654074) (lf 855785096216035378) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 30239724216359) (lf 954846691940007960) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691405471) (lf 927847081589702720) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457348696) (lf 12349374500) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3326251))) (node (node (node (lf 10000343173) (lf 3506545) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125925) (lf 100066832859176) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668971721) (lf 14161362986) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726091) (lf 130857722298476) (lf 15906726091) (lf 15906726091))) (node (node (lf 86871016292486) (lf 1335342) (lf 86871016292486) (lf 86871016292486)) (node (lf 133602945163411) (lf 9372026947921477763116) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709085573321) (lf 127552476479496) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175194289) (lf 9002803834970951778346) (lf 16175194289) (lf 16175194289))) (node (node (lf 972878684850651272) (lf 9371657641756916432920) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 103916399648939) (lf 105565330604086) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564368585) (lf 7231970431693979353102) (lf 14564368585) (lf 14564368585)) (node (lf 17114603713) (lf 1062963873617641552) (lf 17114603713) (lf 17114603713))) (node (node (lf 26940786663461) (lf 9371702681051725103134) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738356260913) (lf 131954281152576) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925315) (lf 114360350015526) (lf 1925315) (lf 1925315)) (lf 3375425))) (node (node (node (lf 10134560903) (lf 3473791) (lf 10134560903) (lf 10134560903)) (node (lf 34637904994343) (lf 8265042157312772997160) (lf 34637904994343) (lf 34637904994343)) (node (lf 1053955576127045770) (lf 16376291444) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1080994218402152620) (lf 9002776810074652622884) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12013707411) (lf 954868685058244672) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460931465236) (lf 102262634922030) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 64327672045589) (lf 6936741458422261956616) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121131093) (lf 9003074050948594499626) (lf 8121131093) (lf 8121131093))) (node (node (lf 1810621) (lf 83570937151512) (lf 1810621) (lf 1810621)) (node (lf 4362575931) (lf 9372026953419035902006) (lf 4362575931) (lf 4362575931)) (node (lf 1810643) (lf 127553281785876) (lf 1810643) (lf 1810643)) (node (lf 3375377) (lf 8707908141265799938108) (lf 3375377) (lf 3375377))) (node (node (lf 128104984289447) (lf 819741998700740638) (lf 128104984289447) (lf 128104984289447)) (node (lf 565315) (lf 1080977167783411788) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 12349472816) (lf 16443580645) (lf 16443580645)) (lf 3457353))) (node (node (node (lf 92919001325703) (lf 10603487262) (lf 92919001325703) (lf 92919001325703)) (node (lf 3288719405) (lf 1008898683561574440) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300559) (lf 1044957720908464176) (lf 114912858300559) (lf 114912858300559)) (node (lf 110621361578709332299202606) (lf 1098979475154960420) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 2080579607) (lf 13825761358) (lf 2080579607) (lf 2080579607)) (node (lf 135802102669479) (lf 123151745384494) (lf 135802102669479) (lf 135802102669479)) (node (lf 778263) (lf 8707709954294892953608) (lf 778263) (lf 778263)) (node (lf 17114783975) (lf 8781496952580097933360) (lf 17114783975) (lf 17114783975))) (node (node (lf 319523) (lf 105563317338136) (lf 319523) (lf 319523)) (node (lf 69823350956087) (lf 954865383637680186) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321741) (lf 828760197903564820) (lf 6510321741) (lf 6510321741)) (node (lf 3490079) (lf 9003083092232709718120) (lf 3490079) (lf 3490079))) (node (node (lf 8560081976655523119240) (lf 900806791993557022) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1026937276495052932) (lf 1144027563506466894) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257831) (lf 12617973820) (lf 15638257831) (lf 15638257831)) (lf 3473751)))) (node (node (node (node (lf 1335435) (lf 3244397) (lf 1335435) (lf 1335435)) (node (lf 33538124898341) (lf 837761893560336424) (lf 33538124898341) (lf 33538124898341)) (node (lf 99135754527527676485877768) (lf 1004399483054063624) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108474212521) (lf 134153170223166) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1417355) (lf 927848737165393964) (lf 1417355) (lf 1417355)) (node (lf 132504104607913) (lf 1080958476085723180) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510223439) (lf 9002650693891923230728) (lf 6510223439) (lf 6510223439)) (node (lf 62129856716849) (lf 1044936279760633894) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84122774184073) (lf 17046986878) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565532782744) (lf 7084387493895012302902) (lf 105565532782744) (lf 105565532782744)) (node (lf 1777753) (lf 130851414065166) (lf 1777753) (lf 1777753)) (node (lf 14093884496544365527102) (lf 8707709977384637136946) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88859811120682653817520134) (lf 123155503644696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200686117023) (lf 105561169952832) (lf 140200686117023) (lf 140200686117023)) (node (lf 876647) (lf 114360215797796) (lf 876647) (lf 876647)) (lf 3375413))) (node (node (node (lf 1351813) (lf 3424633) (lf 1351813) (lf 1351813)) (node (lf 11879686309) (lf 8855274917277769089064) (lf 11879686309) (lf 11879686309)) (node (lf 8560262142083443769540) (lf 14161428530) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943787) (lf 828753601907441700) (lf 16040943787) (lf 16040943787))) (node (node (lf 113260302033030) (lf 837769597188259894) (lf 113260302033030) (lf 113260302033030)) (node (lf 1089973376418857106) (lf 837769590141796398) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123159329751240) (lf 6125057697579801018376) (lf 123159329751240) (lf 123159329751240)) (node (lf 16175177905) (lf 1062950678538584106) (lf 16175177905) (lf 16175177905))) (node (node (lf 1269907) (lf 756688305382555672) (lf 1269907) (lf 1269907)) (node (lf 105015911276715) (lf 1008906378532192310) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564270233) (lf 8781496933888400261134) (lf 14564270233) (lf 14564270233)) (node (lf 17047486656) (lf 1071986466035187820) (lf 17047486656) (lf 17047486656))) (node (node (lf 57727649128487) (lf 9371720695450234617886) (lf 57727649128487) (lf 57727649128487)) (node (lf 175926223028272) (lf 139650862661696) (lf 175926223028272) (lf 175926223028272)) (node (lf 8929278100447367282850) (lf 134151559610406) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506497))) (node (node (node (lf 11208351879) (lf 107212584878104) (lf 11208351879) (lf 11208351879)) (node (lf 34637770743847) (lf 927833887450169384) (lf 34637770743847) (lf 34637770743847)) (node (lf 12249124497688531386436) (lf 1004399484933111844) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1957999) (lf 7674638258362913259556) (lf 1957999) (lf 1957999))) (node (node (lf 1677893651) (lf 13087801408) (lf 1677893651) (lf 1677893651)) (node (lf 11437260579116744491030) (lf 105558217064494) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 102762974726248130400632852) (lf 828759097586614280) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134706416615636) (lf 846777896827060272) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10551960982613777399830) (lf 819738700165857304) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115557187757) (lf 8265006138411358617658) (lf 106115557187757) (lf 106115557187757)) (node (lf 1827019) (lf 6493992585651732906004) (lf 1827019) (lf 1827019)) (node (lf 3522833) (lf 9003083068043453907004) (lf 3522833) (lf 3522833))) (node (node (lf 101716705222821) (lf 837756400163045406) (lf 101716705222821) (lf 101716705222821)) (node (lf 1663171) (lf 123153356161100) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 114361021104176) (lf 15906676933) (lf 15906676933)) (lf 3408207))) (node (node (node (lf 110511187370117) (lf 1144003926154002462) (lf 110511187370117) (lf 110511187370117)) (node (lf 4362477615) (lf 11275272232) (lf 4362477615) (lf 4362477615)) (node (lf 113813078204559) (lf 1062965522482430002) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192058063) (lf 8560136017098110894116) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671562903) (lf 1080980471888609364) (lf 10671562903) (lf 10671562903)) (node (lf 135801968418983) (lf 1008919572671741998) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038938879508502) (lf 8560145008904202862600) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13872496543863466164312) (lf 8707718983484380266544) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1400995) (lf 900803496411463704) (lf 1400995) (lf 1400995)) (node (lf 34638576148527) (lf 1080966173204283450) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810645) (lf 855785094202769428) (lf 1810645) (lf 1810645)) (lf 3227941)) (node (node (lf 1400875) (lf 927828389892030494) (lf 1400875) (lf 1400875)) (node (lf 13893181639) (lf 9371954912317672259668) (lf 13893181639) (lf 13893181639)) (node (lf 15503777959) (lf 15570763880) (lf 15503777959) (lf 15503777959)) (lf 3375457))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102815948431499) (lf 113260301500446) (lf 102815948431499) (lf 102815948431499)) (node (lf 8486430125394151096454) (lf 139652204838996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642281) (lf 107764756545596) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 900812294652502150) (lf 837761900606865448) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 62125695672361) (lf 1008900880973807660) (lf 62125695672361) (lf 62125695672361)) (node (lf 8781650092566125297806) (lf 134155385372788) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144046262788374758) (lf 8707800041680603316260) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10671546503) (lf 1080987068958376032) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361651826838) (lf 116556286296110) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777815) (lf 91268994875406) (lf 1777815) (lf 1777815)) (node (lf 2056315) (lf 8781587024572645507120) (lf 2056315) (lf 2056315))) (node (node (lf 95119098552453) (lf 83570937397272) (lf 95119098552453) (lf 95119098552453)) (node (lf 69823216705567) (lf 900825483691229248) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843423) (lf 8560145015501272629268) (lf 1843423) (lf 1843423)) (lf 3227943))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 59927477755949) (lf 954855485616799784) (lf 59927477755949) (lf 59927477755949)) (node (lf 114912455614601) (lf 14966489108) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080992019110232232) (lf 127557308317776) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 2080497671) (lf 1144008874291871788) (lf 2080497671) (lf 2080497671)) (node (lf 131954281685160) (lf 927836089292013612) (lf 131954281685160) (lf 131954281685160)) (node (lf 62128917192781) (lf 96766150443016) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 6567833617236861780010) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 119309428007061) (lf 7084261376612771282968) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638576115755) (lf 837769594302578742) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288969) (lf 6936723447322287325198) (lf 6510288969) (lf 6510288969)) (node (lf 17114816703) (lf 1044938479991849020) (lf 17114816703) (lf 17114816703))) (node (node (lf 127005875298439) (lf 756691601904173086) (lf 127005875298439) (lf 127005875298439)) (node (lf 864796144299327646) (lf 113262583201856) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1876163) (lf 93469628776486) (lf 1876163) (lf 1876163)) (lf 3424567))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 15906218149) (lf 864783492532666408) (lf 15906218149) (lf 15906218149)) (node (lf 8560262142083443753096) (lf 14966816828) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129722466349) (lf 828755800930730020) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 149536802717704) (lf 13087719478) (lf 149536802717704) (lf 149536802717704)) (node (lf 3422855189) (lf 1080963973643681838) (lf 3422855189) (lf 3422855189)) (node (lf 942163) (lf 8560027915313891016712) (lf 942163) (lf 942163)) (node (lf 16577896691) (lf 8707709972986590625834) (lf 16577896691) (lf 16577896691))) (node (node (lf 12550627475) (lf 774702703892070424) (lf 12550627475) (lf 12550627475)) (node (lf 7010609527555859234970) (lf 8265096208204882935862) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778267) (lf 93468420816916) (lf 778267) (lf 778267)) (node (lf 3293443) (lf 7674728343549600366652) (lf 3293443) (lf 3293443))) (node (node (lf 57727649128457) (lf 954849988058660894) (lf 57727649128457) (lf 57727649128457)) (node (lf 12953575609) (lf 116561655005256) (lf 12953575609) (lf 12953575609)) (node (lf 7047258149) (lf 104465013653546) (lf 7047258149) (lf 7047258149)) (lf 3227973))) (node (node (node (lf 1122313) (lf 13087473688) (lf 1122313) (lf 1122313)) (node (lf 61026049810447) (lf 1144006672785178664) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929465414) (lf 1044951123033391140) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856700463) (lf 6936777502612443775012) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14295408787) (lf 113262784528460) (lf 14295408787) (lf 14295408787)) (node (lf 101717107957927) (lf 12885426222) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406084) (lf 882806691161735176) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523817079) (lf 1071957878195994672) (lf 8523817079) (lf 8523817079))) (node (node (lf 105014031999119) (lf 837753101628162072) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564735) (lf 8855337977568157040698) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 9002749779680795328532) (lf 1728667) (lf 1728667)) (node (lf 3424537) (lf 9003056047545201262654) (lf 3424537) (lf 3424537))) (node (node (lf 128104447385737) (lf 7600923336363444011038) (lf 128104447385737) (lf 128104447385737)) (node (lf 97926681115943859833552900) (lf 17046683724) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9003074085041038983332) (lf 12349489202) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375445)))) (node (node (node (node (lf 1335429) (lf 3178857) (lf 1335429) (lf 1335429)) (node (lf 1053936882281627786) (lf 9371900839435329765406) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 57729259986953) (lf 139653010145376) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807456308923179341512744) (lf 130854501072956) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1269899) (lf 1008913530189774888) (lf 1269899) (lf 1269899)) (node (lf 62126769446953) (lf 100067101294636) (lf 62126769446953) (lf 62126769446953)) (node (lf 44535523156041) (lf 78074452492296) (lf 44535523156041) (lf 44535523156041)) (node (lf 1144045712696983758) (lf 8707628905994274553894) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1253401) (lf 15033983072) (lf 1253401) (lf 1253401)) (node (lf 101717107875993) (lf 15033172014) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827015) (lf 12349194254) (lf 1827015) (lf 1827015)) (node (lf 17114816699) (lf 8781713125362212110384) (lf 17114816699) (lf 17114816699))) (node (node (lf 8412490009117514285188) (lf 113259898847256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823216607263) (lf 900825486644019264) (lf 69823216607263) (lf 69823216607263)) (node (lf 1843297) (lf 93469494558756) (lf 1843297) (lf 1843297)) (lf 3195179))) (node (node (node (lf 4630683653) (lf 3441009) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577771) (lf 11274666024) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668906181) (lf 1062965520469164052) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449960491) (lf 129757942218856) (lf 7449960491) (lf 7449960491))) (node (node (lf 25840603750411) (lf 123158389325870) (lf 25840603750411) (lf 25840603750411)) (node (lf 63225610002451) (lf 123156845821996) (lf 63225610002451) (lf 63225610002451)) (node (lf 6510223433) (lf 104462731952136) (lf 6510223433) (lf 6510223433)) (node (lf 132507192107217) (lf 7674638261661448142890) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 972878684850667668) (lf 8264852997332330070040) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105016045559987) (lf 7822284278442500816950) (lf 105016045559987) (lf 105016045559987)) (node (lf 5973286937) (lf 7674638246268285353998) (lf 5973286937) (lf 5973286937)) (node (lf 9408965512754617893054) (lf 1044939579503476798) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8486322021408760414342) (lf 756691603917439006) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1144019871287656606) (lf 8855446067257749012544) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1892547) (lf 103365233573926) (lf 1892547) (lf 1892547)) (lf 3277117))) (node (node (node (lf 2617368583) (lf 3383707) (lf 2617368583) (lf 2617368583)) (node (lf 34637904994347) (lf 105564391079976) (lf 34637904994347) (lf 34637904994347)) (node (lf 5167996939) (lf 15839420524) (lf 5167996939) (lf 5167996939)) (node (lf 132507057823917) (lf 8560054952304818077732) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 149538950479880) (lf 1144016570873266234) (lf 149538950479880) (lf 149538950479880)) (node (lf 7852236837) (lf 900822184887795758) (lf 7852236837) (lf 7852236837)) (node (lf 1990867) (lf 6936723444023752441864) (lf 1990867) (lf 1990867)) (node (lf 16846315699) (lf 8707800044979138199594) (lf 16846315699) (lf 16846315699))) (node (node (lf 1548443) (lf 900803493190025240) (lf 1548443) (lf 1548443)) (node (lf 9224218816401005428890) (lf 1008906380142968886) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 614427) (lf 103364025614356) (lf 614427) (lf 614427)) (node (lf 3547567) (lf 8560226102284798001212) (lf 3547567) (lf 3547567))) (node (node (lf 92919941079177) (lf 1144001175226794014) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953559217) (lf 13422755912) (lf 12953559217) (lf 12953559217)) (node (lf 7852564549) (lf 129753781469226) (lf 7852564549) (lf 7852564549)) (lf 3375433))) (node (node (node (lf 4899282953) (lf 878301993499017246) (lf 4899282953) (lf 4899282953)) (node (lf 61027123585039) (lf 8855392010868080934952) (lf 61027123585039) (lf 61027123585039)) (node (lf 100949364644899552838074382) (lf 1004399485067329574) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110621361578709332567834670) (lf 1044936279626416164) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14295408773) (lf 1335372) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091735) (lf 13422362670) (lf 105015777091735) (lf 105015777091735)) (node (lf 729159) (lf 7231970428395444469768) (lf 729159) (lf 729159)) (node (lf 8523800631) (lf 7674692308155511570480) (lf 8523800631) (lf 8523800631))) (node (node (lf 999903581552427150) (lf 864774696439644184) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823350956091) (lf 927843785873408058) (lf 69823350956091) (lf 69823350956091)) (node (lf 9224371956932425629850) (lf 6936768486617095995412) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3359007) (lf 8781695128555888640080) (lf 3359007) (lf 3359007))) (node (node (lf 128105521160329) (lf 864777997927317534) (lf 128105521160329) (lf 128105521160329)) (node (lf 1026937276696404162) (lf 123159127523406) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040927463) (lf 127555295051826) (lf 16040927463) (lf 16040927463)) (lf 3539285)))) (node (node (node (node (lf 1335431) (lf 3342697) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 139648580960286) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874249) (lf 950349690455752712) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608430249) (lf 127556100358206) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13624270987) (lf 94568939356204) (lf 13624270987) (lf 13624270987)) (node (lf 106114751766697) (lf 105564659515436) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750412361) (lf 7674485120582419595272) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946225) (lf 7010564480006927826982) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10330573011789929414664) (lf 1144046259834699888) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105565532897432) (lf 983086) (lf 105565532897432) (lf 105565532897432)) (node (lf 1630359) (lf 114358739402766) (lf 1630359) (lf 1630359)) (node (lf 2089087) (lf 1044936280565940274) (lf 2089087) (lf 2089087))) (node (node (lf 88858040197222780681601030) (lf 116558433779736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140200686117051) (lf 954868679756578880) (lf 140200686117051) (lf 140200686117051)) (node (lf 1585320401457348688) (lf 103365099356196) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178801))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 12684992683) (lf 9371765736944066543656) (lf 12684992683) (lf 12684992683)) (node (lf 119311039013001) (lf 14966669354) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726059) (lf 134156257230956) (lf 15906726059) (lf 15906726059))) (node (node (lf 927828394254614662) (lf 1597486) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 837769598262853778) (lf 11543707692) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 132505178595529) (lf 129751499767816) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507191877809) (lf 8707664936990316838954) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269787) (lf 756688303369289752) (lf 1269787) (lf 1269787)) (node (lf 138001394393267) (lf 9371810780636921724982) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564368537) (lf 7674692289463813898254) (lf 14564368537) (lf 14564368537)) (node (lf 16175079617) (lf 1098992670636671056) (lf 16175079617) (lf 16175079617))) (node (node (lf 22542605918217) (lf 7600833264370896437278) (lf 22542605918217) (lf 22542605918217)) (node (lf 1441187619047702576) (lf 9372026958916594040896) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925283) (lf 127554489745446) (lf 1925283) (lf 1925283)) (lf 3408193))) (node (node (node (lf 11208302727) (lf 3506559) (lf 11208302727) (lf 11208302727)) (node (lf 26941189316623) (lf 900812292504485928) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551710789) (lf 16376389748) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957302050988) (lf 6567833613938326896676) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 12013723795) (lf 1080969474624847936) (lf 12013723795) (lf 12013723795)) (node (lf 1387172460260261908) (lf 12482723886) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 64327135043605) (lf 7010528434717234380808) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706416615636) (lf 7010564485504485965872) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 120958896783508) (lf 10200924184) (lf 120958896783508) (lf 120958896783508)) (node (lf 4094124077) (lf 12214796342) (lf 4094124077) (lf 4094124077)) (node (lf 1810635) (lf 129752305074196) (lf 1810635) (lf 1810635)) (node (lf 3408145) (lf 8781695117560772362300) (lf 3408145) (lf 3408145))) (node (node (lf 101716168335497) (lf 100066161770526) (lf 101716168335497) (lf 101716168335497)) (node (lf 581699) (lf 13825065036) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 103365904662576) (lf 15638241477) (lf 15638241477)) (lf 3391821))) (node (node (node (lf 110511187370119) (lf 10940039198) (lf 110511187370119) (lf 110511187370119)) (node (lf 35737416622121) (lf 123156577386536) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912858267791) (lf 1062965522348212272) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735787) (lf 7010609514903689986084) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3691192343) (lf 13826023502) (lf 3691192343) (lf 3691192343)) (node (lf 105015642841255) (lf 8053686318) (lf 105015642841255) (lf 105015642841255)) (node (lf 974919) (lf 8781496930589865377800) (lf 974919) (lf 974919)) (node (lf 17114783927) (lf 9002857881465015205936) (lf 17114783927) (lf 17114783927))) (node (node (lf 352291) (lf 9371810764144247308312) (lf 352291) (lf 352291)) (node (lf 35738356146207) (lf 116560715481146) (lf 35738356146207) (lf 35738356146207)) (node (lf 6241820749) (lf 6936777493816350752788) (lf 6241820749) (lf 6241820749)) (lf 3522847)) (node (node (lf 8560118005452542083208) (lf 900806794946347038) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1630279) (lf 139651802185806) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 12752191550) (lf 16040911047) (lf 16040911047)) (lf 3490135)))) (node (node (node (node (lf 1597579) (lf 3342701) (lf 1597579) (lf 1597579)) (node (lf 59926403964965) (lf 864783491727212584) (lf 59926403964965) (lf 59926403964965)) (node (lf 99135754527527676485861384) (lf 950373879711924232) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789159081) (lf 114362363281476) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1417349) (lf 1080958479508570156) (lf 1417349) (lf 1417349)) (node (lf 105564995944616) (lf 94566053675052) (lf 105564995944616) (lf 105564995944616)) (node (lf 7583965263) (lf 6936642379230459625480) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695761) (lf 7231970444888118886438) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 101715094462613) (lf 17047249022) (lf 101715094462613) (lf 101715094462613)) (node (lf 1531963) (lf 837769591349788726) (lf 1531963) (lf 1531963)) (node (lf 6510288981) (lf 134149948997646) (lf 6510288981) (lf 6510288981)) (node (lf 14093884494345342271550) (lf 9002857882564526833714) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 88859811120685952352403462) (lf 131951596797976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 105015911309471) (lf 12885524544) (lf 105015911309471) (lf 105015911309471)) (node (lf 106994141370981130044981282) (lf 127554355527716) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391797))) (node (node (node (lf 1613957) (lf 3449251) (lf 1613957) (lf 1613957)) (node (lf 130304007577765) (lf 837761897721184296) (lf 130304007577765) (lf 130304007577765)) (node (lf 7969930299079227113608) (lf 14966734898) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846250155) (lf 6936723459416915230756) (lf 16846250155) (lf 16846250155))) (node (node (lf 3288457225) (lf 954870335600754742) (lf 3288457225) (lf 3288457225)) (node (lf 8929061901273685835922) (lf 864791188308672558) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131955422773448) (lf 6272631650169745866760) (lf 131955422773448) (lf 131955422773448)) (node (lf 16175145169) (lf 7010609518202224869418) (lf 16175145169) (lf 16175145169))) (node (node (lf 1269899) (lf 8264898033328603856920) (lf 1269899) (lf 1269899)) (node (lf 138001528610995) (lf 12214435894) (lf 138001528610995) (lf 138001528610995)) (node (lf 1008925627771322520) (lf 9002893891570336563214) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 139654084690112) (lf 1099008063799459948) (lf 139654084690112) (lf 139654084690112))) (node (node (lf 57727112241161) (lf 819741997224280094) (lf 57727112241161) (lf 57727112241161)) (node (lf 175926223011888) (lf 1080973869248512072) (lf 175926223011888) (lf 175926223011888)) (node (lf 1876069) (lf 96768432144426) (lf 1876069) (lf 1876069)) (lf 3522881))) (node (node (node (lf 13355835527) (lf 1008913529116033048) (lf 13355835527) (lf 13355835527)) (node (lf 25841409253391) (lf 1008898681950797864) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249124504285802504266) (lf 950357388916310052) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 62129856929871) (lf 8560081973902582349860) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 46730922074131) (lf 109964249628744) (lf 46730922074131) (lf 46730922074131)) (node (lf 11437512784544503578662) (lf 927847081589604398) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 102762974708232082422267924) (lf 6936768480020026228744) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 134706416615636) (lf 855785096081817648) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10551960982613777399822) (lf 8855256894083166552088) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559227) (lf 8855301948771138011194) (lf 12953559227) (lf 12953559227)) (node (lf 2056415) (lf 6567779561946705330196) (lf 2056415) (lf 2056415)) (node (lf 3358995) (lf 7674728344649111994430) (lf 3358995) (lf 3358995))) (node (node (lf 97318121808009) (lf 102265185058846) (lf 97318121808009) (lf 97318121808009)) (node (lf 1613893) (lf 15033172044) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 127555160834096) (lf 15906676901) (lf 15906676901)) (lf 3440975))) (node (node (node (lf 110512261243017) (lf 1144021518340046878) (lf 110512261243017) (lf 110512261243017)) (node (lf 62126769446959) (lf 139649252048936) (lf 62126769446959) (lf 62126769446959)) (node (lf 131405532717199) (lf 1098994319501459506) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735759) (lf 8707709969688055742500) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10268893319) (lf 14228414548) (lf 10268893319) (lf 10268893319)) (node (lf 7010591510958326464662) (lf 113257751363630) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777875) (lf 8781505937789120135176) (lf 1777875) (lf 1777875)) (node (lf 1693419988264583272) (lf 8781505959779352690736) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1466531) (lf 109961363914776) (lf 1466531) (lf 1466531)) (node (lf 34638576148511) (lf 131953878499386) (lf 34638576148511) (lf 34638576148511)) (node (lf 794719) (lf 1098979474081218580) (lf 794719) (lf 794719)) (lf 3260709)) (node (node (lf 25841543503883) (lf 1008893184392658974) (lf 25841543503883) (lf 25841543503883)) (node (lf 15503794375) (lf 131955623329876) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266164902) (lf 15839199340) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p33533 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x428e2c1838f2145438e1c9835f07a5438609d909ca1bf133c2b750dd80da32ca86dc08f004943660368ca6a1af13dc20e50d580da044a868c58d21a1434e288851921a30e547cd50a98f6a1ef442788070ede2014854815ca19f420407a880902ba1dde3e08776a19b1dc4865c2e10f4f20fc3d350c9822a431e40090c5907e1d9a861c57b09d541961dc870902721ed44279064a0b341640ae50c18f6a1ef442788070ede20140ae85450b2941f61ba907d2115415682a884ca17b03dc1bf90bca17f162c1ce8f8aa13f427c3b750bd8a5615fc09c90ad02b942ee23c8688a1731c3438585bca16f133c38586d08fd31dd43f483baa16b162c38783a30e5d13ae26584eaa1671ef482f815e89cf132c27350b1900e2012857c0d5056d42b67d38114811303d48384087810e002404450ab8e1e0d92854c4f30b29429e13f83bca14b19dc33d85bca147199438e50a1826602340299078a133160c84c509f909e1ff2832c58320c942762c68399213704240b550998b2a1ff442790658ede213483250978af6055a834c525098a41a284acf8d21270ee4848c8050fd3201c3de4765898a149407a80e3022a1d8c3b2884f10961dbc3f4815d0a8a1372847c7fd211b213c426508b8b061bbc1ba871aa113036c0ab508781d6055a842c5830dde0e3438d5083873e04247cd50818a56165283fc71b20fb2134427907b8f6a0ee283cc0e901ca009283bc1091f1541d61fe8444a0e73eec26e50718b0a0db409c815ca0df0ab416a506d883e1fa43e8c84b0fa141ae262851f09ba3eec7c6506989ba0454833c7e910961d92832c15d09f61c6a831c0fd025d418605580cca0bf201c3ba505d8e02416e4028807108541661dc90578ede415642787b4a0a7040437b83029fcb161c7f24143828605aa0c2c0310309414629a857d09d1413e29881189f5b114c7d645fd81223fa22fdc5fd0bf6146a826c63d0d0d412e421876b900e1daa824c5d30c45411e2ea86228cab174c32a504582fa024411b8210a087176c32c4099813215ba150c6c1054141062d98652903f05fc40f42678c5e099c045820483ab17d40ea9014a07f02d481ec05b0a351ebe41387aea077022c12f8204a073025410750378f1a1de281ac17f0d960aea819c17f0d9e0aea3e4c7fb0f9140c63c18778a05f08b4048820a833f0974191820304021674002819e8c931a4c324502d88020092815c3d509ae0f92814c17f002a0aea7bdc62f1ef519263158648a04f17548044fc98a6a146a41bc0431f91204e41b8812828f05240a38024a04b17648014791909e20e23a2c7910e8a3f8a3a1c743000d405e2f786b1202d059e0b380b4a0471a6c30650218c7e15ba2e7c3d50b9e135c1f34f7d82f23df280fc1190e9f1d3c3b6419182f217640c8501d8bbe406e0bc819087eb0f641fa501980c6146a80bc72d0d0d062e0bc803d048a062a80ac05d035906360bc818c9fcf05e47f3481f81aa3fd23a4c749103d1e0e4238782a02705e402285e503211e1e2f786228e8b1d143c350118ca2403e31986350add403614a8783108e1e5a0d3c5bd004a069c2de80250df2402e0858306a0131b2c36c478f8f0a21243c74ffd839605e4804818f0b42168c7fe50098012002c0d685ab041d401e31b820ea00b1af4329419382f2002c0c9500382f2064a800c3d9008a17941f94fff82f217640c6478d908e1e327fec1ad0026083a7fdc507060d3fe629a8ff78afa13aa3e3c8370f8d3fd636582bc9fe707747f8c17903153fbe0bc80450bca063a3bec8370ef93fb6320809b04213fae04a8fe98c7a083a7f3c2b7057200342d281929fcb15e4299859a8cb7092432bc6570b46196a7f1c177009e097c0cd4fe18eaa33fe427876e99b717bc3104cd78bae188205ec4fd0ee220fc3f940bb8176004c05e4c9b82fe04f40a082bc992b012c2f5819a9923026c2b7426f992a09bc64d826319b509be13782651921325666b8c9504ce33fa7efc7031fbb0ef43a6c83d107e1ee23a5c84110861d2c3a687d50ed6107427c81169fb720cc3ea46298d7e189e31485a10c4d3f6636182a69faf161c26585330a35331e0de81b5198d3f5609d81689f5f16247d74fd38c7e083a7e8cfd10d4a1a8c79c4fd19dc61a7c7724fcf8c721a127e6c34f1f971c4c38885bc888f050c0124441888e140c2204fc987b213942f083f49f8f05e42f281929f8b02a47e046398c7618e42b74fc388a215bc31c848a9f83248c056892c9f7f04f409f80249f7b14f40994fbb8ffe3ee642587e89f6f112c22d4fb588a6122a7d9cd9b03ba376a7d8c17902f607da391c58b0a361c8c2b747e38e9a1f8a27ac4fb09ea1c6a7d7c3fd09113eb61fe8587096a12127d5c70f0d9e0af2346c63d04251a2e34685ab0d153ea608c8fa78ede213c3b14fa58e363e8e3ba880710ad0d26105820f028218fc09ac6410add04ae09a850702550d1e1a4856d068d3e862f4862f0ce13e7e2ea86209f3b0d541dc4f9b828a05aa7ccc3691f2f0ab41704f9580fe110a7c9c2ad06aa0b527c8c5310e013e3e1b98f889f1b15fc28f85730b293e2e09d816a9f1303e40ae4f878aea12a422d4f858afe12cc29585989f0715d42bf84a90b2314ac2c8408f811e3e06049856e9eff16dc2d18f7d8082064a7bdc17704ca0c8c1014f7981aa0aea7bbc1730309) (ReplayFast.packedGroup 6 0x10f2427c035007213a2425c10b1093016428d4847820a009241fc58122d120f62bf90c0906715fc854419f82ea067a3a5c52f0e950d260be8348905704e48a448278dde448a3b2c5850ec920862c48fc2903700f47e3480585a220120c2c5d1030919262e08648902f05d481d480d8376331a403c1bf1929057e2c2815e832f05d40cb45998afe16620cdc175033506660ba8198840b05dc102420182ee0802101c17704050f8e1ea83e287cb0f541f243e787aa0f9a26fc4c509bd11a62c0846889bb131426e44d9898a13622cbc57f0b2d1c6e2c1871a82c716140b1415b8b0a056a0b0c58502c11c762c1871c8e33160c38c47218b061c82237c58108dd11b62c0846c88cf1604233446b8b0211aa3afc8070ebd1f1642487c48ef721243bd480b9092206a3ecc8330fb11d6e419875a8f1720cc3c547cd907e1f323fdc83f10791d8642587608faf212c3eb479f90961e7a068c84f01a11eae42787aa8f671ecc41547f98f66205a3e5c7b30f950fee3fd83fa8ea31fec3a847b1904e1ec22cfc8470b3d1d0e42387428fef211c410459f9016167a3fac80d0b3d13f63fa84fc8fe71fe427e47cd8fe613f23afc7f709f90fee3e683fa81a31d7c06847618ec203428c2c6e7223f1c2409c911e833b05d40ce51838baa1b628c0c0f902bb16140ae517f8a56164e2bf8592a2fb006c15e517b827645e607e816a8e3f160c38f51778dd63e427c7c5851f1d050e2c68142a15f05fc8575051899641422e7c02f0b9d099e0bb8266a07305f481c501582f640522fec17d0bf93f562c68fd49feb05fc7fa4fd382fa3f4a7dac5891f693eae0bf8faa8d1b05f434643ef87b20fba368c4cf0da1036626880d8831f05e40c741af82f606ba0d8c17b0361082e0be820a8b37161c2cd41ad82f606b20d5c17b035506a60bd81a889db132c27644e9899613a222ac3dd08a90fc61ec83f087e70f641f944858b121212203c3db080d084e0be8212841b05f4106421182fa0842107c17d041d121e2c484868907162424144898b121222245c58909151cbe2c5872e857b05fc15e42bf82fe0afa15dc17f05750ade0bf82b6857305fc15c4f7982fe3de20b7c58d02dd05a62c681689f3716347cd416b8b1a05aa0b6c58d02d944761cf911ca16f1bc485b41d582f607527f6c17d1fd93ff61158ffca2eb009483c80fb025945ce2bd85870a7212ec2cd5171810e189c67241718b1a05c2834c57320d13e2e2c68f8aa2df05040ab516d81c604528b5c3ff0a3545a60ad854f08d1459e00a80f08b2314ac2bf8119218e164280fd01f101145968808700a0ef162c1d29076a2c700cc0404553874a154a8a1c5ad0c4545060719142a10316241fe851a900b0b4c73647d185221aa23b3c3f91f6e106c3e887d680e315fc84088051002201c41f88430ece01c23eac83309ee1f5420e40718a6201c43059140a2c303f487345958afe16528afc6eb0e01457608c904b0e05456e41d86fca2b3161407a815ca2af1d341db5155a0aa0ef28a9c0db09d51dbe279876e8fa720fc3e95151a18e04428a0d1410231443e2c18709221d453e3818839109b213c2c1884d0e35453682d8702a2971c242c183810dde1c6a84cd09909e613c47d251498a521c241c39098a28f1bac381514584f206546d447cf8fb61f3a26dc4c509b544c689883bea2871b54834510d8b0a44323b7c585077a1ed43dc884f107e1dbc41e815d228313ec3814747907a20fc4174007800e1fec3a350cf8b0a433a7f4c17d1fd144fe07a8114a27b06d46ea513b80d604627c4c585071a3e2289cc12b025a040418a51379fb61da2895c7030cc644ac42047ed900e1fb23e0c0cf0ebb1f043ae5135822243143ac500780be02e23edc84f0fb520b62c186e71059046e0be90068223046c27981108edb1db42c0846b0f821f92891c38b224520b633286a90e3e423441651338f461ed2898c115225f43143dc512d8f7e0efa895c6a9106320cc4184feb8dee3fac85a512986f20ef2893c7b5077944963df83bca24706541714faf896e3eba82cc58520b144861b680f520af0ee482b9070a167161413e80a921660eea7f5c70f074205147f5911ca23f0e1c7d2c5831f4944662989118a237441c380507f8b0641fa3bac57f071e02a488d8161109e1dd43fe88070b2a215c2a1871aa23b1634084814502e143f687e8700a1e714a4879511b8ede21340ae85510e35446608a8301a0961c0217fc2ff0a320c0286bd0d70df93e967d2815ca22f03ac88ac1010a6e04ba889c5590ab60d2a841c58d210544463da8f9ca21f1b9c1b7907ea21b0574885d0570779442623c80baa13741541dd45538ab6154c84d51079f7220ea7fcc4cb1ff11eb6170832d0f4a212c3d65105806602823c8c79105c11e8e42787a29e2b0ab478a50a18af604ec2c680fd0a763e2c7ea83c5078e42840ab50878afa421a839c4c50ae63e3436a9072a2071c043c8c7910f45440684688388fe3213c3f884fca1ff1bc437a85bca1fb0b4408a50fba1220ef27fbc4cb1fed43e62a89084a1ef1b4c38050f585823652835c5730daa41aa3dfc7c10f7d42263da8763077204541a99088a1e73e344028807108643c636a8700a1df09f41de50ed90aa1f8641987e0a1d701b408c50e98dd63e5a7f5cfeb0699439e2c683a31f35439629686050e05)) (q (ReplayFast.packedGroup 6 0x85c11282231d8d4c4e10e821f1de50436069810ca2cf00248b3531180824c3e2f19002a61b4c341c7838513a14c364df838715794c269848381071a2702985c60510594c261c4837d07162782983c00b003603c25a3c6d5168d26462948990a60b03d48569158a607010c1fa49618dde2582980c5430b294bfe07c80f712612646291853113214bf62bb84dca5f710d4212851aa5f317cc2f8851aa0df0d5c83752f7932a14ac5fc52cb8aee117c8d484dca58f4b1c96552f581ee1b5483452c98ae612cc950d2a10b254b1e96382c525914bce2ef824720054bc62b99208a5df03dc87452d5878e4b52972d0c91f054b8e07b8114a5ab0f4436d92e525aa0c441af830b007603c406980d521a20d1c977823325c64bb436a92cb9c224b2c6f952ef8db60c2c97192ed0daa38446f98de5058236940e690031b7a177c16d8e37044e2a3a976cb4b141a0e3460352eb982a0e3450a52e3a5c638741628deaa5cb0c2c96a92eb142a30549728b56a5d70c440a0839502d64ba608192c0a5cf04548638594a5cb0d7c37780f9071a49a417092e3058a0f1c36d8e1ca5c70f1c70252e18a464b7e36a857724114b7629185770daa1bac90452db87c2136a96cc70125af416c2c949658dce1bac4b252d586220d7c1cb92a301aa4b02969c6cd1ef14b463658f78a59f0d2c7e98346a59b01b465d52cb85823692964c2cf1b254b1e6f482c91b2d046e11c811aa58b15142a18fa4a58708242de52c1807603c292ad2bb13411fb63f68b5924aa26923f6c5230dce482438085771072423459f914b16d91e863f687a0a57f1b544cb52bd92c626844d2896922cb1bac29186d522c94aee5ab8c1525732e0495bd14b0702432e07b82ad0dde432a95ac9971696301c6018b77256703dc958c6eb22960e0415690cba196214a957c5230dd645968b2914aa55b0ff425b8444a55712cc2cb52a986e603e4953c83d07714a9603f830f02023ef2951c14124b9497e92f859487d70fac0779050a5174a2c21e47498e92192a950c84d0ff94a7e0358110a4fb0e3c332927d22b14a760058082a537199438f5299812a009294bc38f15154a5638483850e354a4e048820ea52343e43fe528f85c24a363d18762a2c7015c8b1528b80720fd2944c3dd0add4a1e404875d01994a161c79270a50715cc2c952818cfe120a93fd09f1f1949f67d1871ea4f70a0493cc0a9019949de1f08f46a4eb01b430291cca3d30e148f45273871249c60548160a4df0dfc09c87fd19fe4602936c6410136083a935c38302bd49a63d487a720be3e264298f88a13304e41c387092131499e2ef9265807a400a931c6e70e01498630b861d0b79497e82d91768feb1fd43e483e2a4bb1c3c1a5525b80d648e4421876b02314866055921908d5496605580c8a4af02ac0ad52078272481a92ac6eb01ee476a341c7cb0f011a0634186810b79494e2ee83f2880f101c28d519781f2465a928c0ab2369493e2bb8fb72352136237ec4d9220e1bf2910d22102b53e7e2ea8f9f0b5a1b62926c7771089492e8588594a4931b2436c524781fe0212922c70f0e5d490e28a8444a4830404099523f859e365291ec3fd090548ee03a80ff025948e63038704a46f00fc1f852358a3204ba919c0ab02bd48c61fc903aa34b15cc28f84a107c2469286bc06f0c16435a917d09f0b2548b62f283f4a4571bac879522981fa3f52913ce271b6a06e46ce52258fc2200a911c0fd0265488627c8468a43f124481d521d86fe04e48c0521b81fe45d290cc54f02b5485e1bf90e8a42b015c0f9521387be1b4c2735211874a05aa907c4cb09d2483601f91dca4171f8442a871e8edb03d4055876d022941b61f0857720da136a904d11b09b9481e1c39158a40b03dc08b5203807e0fca900c6cf1ef1474e8e98854a38f43148e351ff811a02828fecfb909b947ee29c859aa3f30f7c06d84e8a3ef14bc36984ed07be470e8e1841a8347068c37c85fea3eb1bdc1d2872ea1ef43dc27551978272465a8f9c053010547c607a91ef815620fa8f6c7e10ee547ae29580e3231d47a6332871ca3cf04548f2c4fb0e01478e3008442a0cf419c08851e18a9a1c628efc5510e35477604780a0a1f333fc8468f89a1f23e228edc6d501c644628ecc5bd23af114433c8482a3ab202c40851d38fc211aa8e8c0a9071e05848e7cfa30e3547368db904b228d472e01a8082a39302547f451c78ee21f7c41f51c58e861de28e1c4f90231470627c841aa37f00cc0508013010546f638491bb8dce1c6a8a9c6d322a511fe31c847f08a946e60d881f2a36f03dc08c51b587f211a28d9c03907e146c62ed8652908f042c42351af99fe1ff42ca4fbb9f7613628d6d08f0b2946ae26d8fb90ffe16528d4c7d90fd5463e2b9918ea34f11b4876871ca34b136c7dc87ff0b2520d63f18834a347040c01251a182d205141d4519f8a5616628cec5071fa9466e2f083f28dc3441c26c46db8dc2169436d51998af6166a8cbc70906fe3e928cac44b08d1464e2a78468a323171c7bb518f8b261ffc8c6cfb91f8d462e2c98fbb09b946262fc81b0800f001c3fa51878bae0fca805c1a1201545268a486fca2d303d48b6512382324314891514989ee1062891c8010b31430667f90a98ffa166281dc44b08cd3f1e36a84dc9f87010c1f94cc78cca0e2c38f4c9587fa) (q (ReplayFast.packedGroup 6 0x1740d453a3a7464eda9ddc38f16c54ee6315864aa76f162c2c693b715b20dec4e053b78b1616341b6836f139d4ed601a8084a767015c0d64c7180ae06a2637c0570bea06b262ccc6f276631640e18c70a76706f40da8c6898df317463a81b918dd4ec633286631449465e3779196a75f0dec1ba836f13a14eb61c6838113b54eae2c5858d159a270c1c38ae8a727012c9c953a986fe2d8a9d3c5f903594e962c5858d07594e8e2c5858d06f20ddc1b589e0a743012c0ce539f8c5e08129cec69b273717a43075399809e09b49c9539785361ce29caca1d14620e1c4d353938bda066a9c8c08d016d4e3e359868aa71b025434652838a3e4a0a9c5c60f0ff21e229c4c053016d40de2fc901485bf40dc10242dd85be13ec16e53878386071466e5385823a043281cc0291eed08d62ef82350cb108be31b822f207142ee31885f90d5e42ea9c1c42d200135d69c18d75059a39929c1c2c3058235829c0c66b0e394dfe1fc849708d14df6333849b08d54dee29d812ea6f318c432853778cfa100c2415259892a49629bac5270b3147a638491e8a69301749a4537390aa215c3f090b108ce13bc2c94f358122084a219c0390bae10cc1f94ee19e6a3b843508f329c6338d46f186a11c614dc614d8686a6df03ac274536d852e0c629b5cce9036e3a7271dc8311005332e2048620997b332c0e181bd038e32f2665ce3b038a06e46654e3b9c763302758ceb11d8a39f410b8ef09d633ac410c82231c9d3ac672f821d1d614da605d8064a6cf14a425392d88d571aac824518b8a3e462a9b2c75d10114d8e01e8ff0a5af013418c4e559caa3a3410d8e629db34b5c3814ea7843e355a71dc1bf1c7539a60ef8ff09c8b39147538ed9042e39a2753c21b043e395a722ceb71d4e089472253619e3635d41698e64a6bf177c0c649658be21bea4b0c71712ca25829aec5290b294d6e2ba8592a6b315d42538592a6af02cc0588024a6ab028c0798168a6a714ac257806d0b32431c8db535190023e0a9a7c8150c1d4d360bd817903e94d2e2d18688a69306c437a85f90e5d4d1e2be84e6a58b03e43758529071a4b14948d2910b29454e3fd90c522a54d1629a92aca687036c89bc57d09bd107e298860500da046489b841ea68314c408a533f8a6249d28a9c53122a645da99ec54d08cd4cee1ef841ea2a7454c08a53398d964cde2ed86d8a66b1b642f084e8a66715642ad834ca1ef1bac298921d02721dc497487fb01b643da998c5fb03614cbe2298024a65b18d422a532b8a6a11126ddc2571b754ca601d803f09d148061a69201068d111e90b816f02da041c22353278afa3e2c90b813b0a0e041c0b684e9011a00fc01252f3807a4bca992c08d01714c8e1458de0a64314ac2ca531f8b4a0ae298dc7f90f014b9e38492a0a5ab05140b6527f8a0e145c22151c5a4fe4602057c5c71eee40c40cd404da5aa471418880af1322013497386d50ae6038c26e8fb910761fbc3a791e6a633267c2538988a5cf4714026857325aa1b5418880af13220c2c973859310021fec38086eb12c54b9e91584a912b94ad62d986dc809b0f1c026525585860b8216bd25505ae0b1c1618d96a4ab352c6f482cd1b2515c607c92b0809b0f341858311009a471496a80af132249544cb8b4b01ee1bac36d92e70ae228341c48b088ae323fc480813b1f16485c0b68157020e02342b8802507a21ccc04f92f51bae2ffc1458aaca4ab265c5a580f70dd623fc48086db256a0d7c0a084df25ce15642b892ed069a4bd47c5921724aa02446a78107004a0b4c01e8d96a5eb165440087fb218a43f296ad2d518054b9e6a88e0505a2387296ac311134247142b9851f0616038c5ab80f725cd471605791c518154af634183e28207040c86851c5a38a0c44057899ca4ab04ec1af839521a21b6c0b6810702063564708808d004a0b3401e8da4a38b02bc02691c517f5485e0818f8aa38b1b548e252058276055a8e2c0e30db635628d1cb7b20d22d4288dc963055a25a2839c49112f7112c235490d85760d2a3d0d0690f3e48723afc10723451616291852d12f5058e1b390e8815f0c2c188804d02c61d7c3d080af0af6137c36a82ad121a038c36d8d79056e04f42c2506fa2361362834c0f9242d24362bd84df0e6a4af2057c57b09be1b6c36a80af12d1242609e87a588aa15ba3d0c04d0af6137c188830b0e6a4ad23cfd05f0f511d7e6018311009a058c3af857b09be2684071852517024c6c50a4761827a055a0b1c30b16ae0c2c0b18b4a8ebf15ec09d8585879a055a26fc14106be055a16bcd4f0582350a0b1c6d5009a0c4418586db12c602be0718d58809b49541858311263201345a5899101b641cc5a8404d86224c644c887a125aa036c97a804d17f62ddc85e8996809b0c440d984c501f216143759069121226744868b7b0daa0ab409c837f21d21e943d4879f1f721d843b5905f0ebe2c3c83782d709be48140b180af030a00ac02691c4a0d315cc07c86d509ba1f9c3d19069242e25a297aca0d14224bd4499531d8daa4b3298dc13906fe4ba607c90ad23011fb6386872e8f430c4497487ec85ab13743d082d4a6331fb4188830b25aa036c5c08b571342495460590bd142a4ba697490bea4ab1cd43f6d2d506220c2c92a830b25aa0c4406d87ed25694c5e37586e716b11fb636a87eca62b) (ReplayFast.packedGroup 6 0x267ca3a830d222e2ffc0808c090a5215d42ca87ff1f721b5497e84d901b60f84097853d179551d62ba8b530dd614a42ca87fd19fe48745bf835f0282421c8798bfea8e330242948f830ffa200467f90c528a644fc5ff80db226e51c2a39d2490db20acc1a5547196fe31d41c18b12a8df4004276546d89524d6a59ccb390ae22d9aa35c537280151a6867871aa8cf431c99054658aea20aaa31c38f01524a84a30c55102bd517e075943128bb213c096545b86aa443aa2cc0f5223d4ebe36a940a96570dcc1b68b2a93b34ebc4ec89e0a8af02a4255827f06ee0ef43dd875b01955156333944f106a1a9aa29d2db09f64502a28c27f0dce19941bc93cea89f199c4bd544d8012002c05a50758a7212d483a544b81520ddc885d10b02c11dbe09c836d0ede5102a24c28d05122862a23c44b0156056c8f68468a2670ef489982e0a88b0d5489050fd81ea1b9c1bd90fd287b33fc846943ca8870d6414483bea0ff0dec82c855120fd421607b811525d21d8c2a8908d2109510609c836d221943f63da90fd077145062bb9140a87f039c0778024a1fb14c441c876321f92136373837b077a44343da8551109950f61bd943ba37615448ac515586de45549fb543986da03d463a8fa7209d4b0667f908d02be15448dd515d8a62457237ec52d0aee0f8436a86fc9e4705f404880249e3b185430d90b89d8f4b040ab4eb39cc24c347594d2b8daa2eb2692cd3b1a4a08746954eb79d6e3b3479183251e853ade78e8ec706423ada78ec32706463c72a1bc3db099a146a484c01b09a22422a1ac5a90b6218849a646e18a461b82a19cf211b0e0b2c7b35431a4ee14dc8cd9400a437141c90d4e559caa50c411282171da950c6788821f1d6950be07d80d8a85b13fc286812ea46b141491a542b8b5216c4981862324fd50a60bf817b06093d0628584cf057a0c126b7ceed1dee135c6b74ced9dd633b40e38f40a84f100403249d986da2762a12c445087e508e2eb83f4a84315f429b9402a83f014ca0ec0330109506e29e812d025e01fc18a5419827a05fc15f85b91f7d43c629190f0a82f14f493b80eb085a04b2a0ac59b09761ceaa09c97b106a1aa2895c6e722551bfe37f84f10e0923f6251860520d923ee07588fd11f641e2a08c6e70cc6503e38f90ed12f550365e5940916a5502e2bb85230c0a0f84370c6e10e09440e36a852316762dac600c6eb220641a25e6cbcd16aa3004a04c6eb20dd21be187813290db21b44378024a80f21dc43d8024a80b03fc03b812ca80749dca0085e126520fca837c52d0aee0f8436a906ea80303ac7fb52b58b464ad29ffc6f70de20aea9fec539096a166a96dc53101c64b7a7e8c57725b5034e08380d3004927661b4836f13b13b867e88ee0a75b14c489d51cd8a62473223fc55708fd41b6290906ca1670ddc85953ab86ea4eb25b1cb6327554c4e2ea8786998f1bbc663518b8ae6462a11ac63704694c3610b9312a5ef264497b527381f249ca984d30d0e2e4c22264c531228d0fee29891b681a3132406843d787ae0fea8b1c1d322c51aae2f786aaa70b01549c24e69806e39a22c2c5310b09484604a820a830b0424908417382e60612817c17d205d4fee67f9158a7f303f4868432b8a660caa9fbc70906de46ea9fac30d02024dea99ec663267a1c72997c489090e10149974fc98c4e130c713449789963f22233c49707f2119a23dc7290e623f5c2fb847b0d114fce265857d27e315bc23fc09708fd4fbe0a28168a6cf0f642dc85a70afa4d9a9bfc44b26fd4fb66fb83b51ba93ca679f8f29059e39c29f5c6d5120149761af8141072e4972779c28b1de549de2be9276a7d314cc2bc84e6a7cf0f642dc85a70a6e4d9e36c84e69edf1c542b74f6d9eda3c0c34b8f6ea31f14a48c752e78dce4b9a72fc38d1ecd390636a936105863cb2668c687091532f62ba9366901b32f472f880d1c82070466853e587b20f6c29e8442a6df0e1c0aec71b09f605722c8c06b0b210d061a0856e9d7b48cc75e82251d5148ce10b821f1dc93e5679a824a9e3314f41ec83db0c3e3e52760c58b099a0f6c473c6f71e3123861c3923284a33bb469a82511d81237e46f84910942238246fc8e7092e237a93bc53726dd3a5624792769cbf32f46728e5f036e3a529f1c1e11ffd3cae2be84e89e33040428d4d4b9a960b246a14e739e3239cc1608f2aa7c3400c14b901aa7bf1b9c8794c95896e32529eeccbd26d74dac737432b8af213a2194c32b0aa20ca2542c0ab01522a1287bc37f21ed43068608160a19f150c2a890cea7a74f4c55d53db8012004c05053d9a78a15829ebc03f27ab17741fa4b8b973212945c553d39552198c55953d1916a22dc2de4c1d815a281a60ccc4718a208a4619480782fe05f41a7411b8122046a0bac175100d158660c8c1c8abf15842af858b0b1a4f1c1a553cf877a415438f418f8b46063a9e5d3cb18654f36048820aa79730ec10b8c36a79330cc628822518754f1e17683aea78b17d40d55049a062065a63ac13922b131a62ec81e7006e063a611c7f7101d306660c8c23038231a260cc1c3183131762fa86b92091307662e8c1d038a31d29d4d3a913e54f0e1c38b1ca783015c0d74b638b1a4e8c5b1838f070a276a5b1c58b0b1a27cc1c18b62a2bb03d48ae4c19838e30629dfc66316014ef62fc81aaa76f)))) (q (q (ReplayFast.packedGroup 6 0x461e2159186a9cb14c407a925aa9c74ff422a54e182821c3c1a654df81520a0406554dd8176536e23a856ea9b3177431a8650a9af178c1199249069d46e698880a12986004c92485a10baa46e2a6ad2a328f205fc01254d38d22130c2558f36a9a316ac32854cf8c6e084aa66c42d1019532e0548d24a993084c12554c78d921c52a62c0f52231530e2bd858723b953062d185b30db152fe0558468a97b527499b54bb8dce4462a5cc6c90e2a168c92454b780a60202883d107247152d637586e7146d52263759488a96707e40d083b0847f08fc32b4f3d9e5a0b3473a4f398b5a06b2772cee51e721a6c79e547583e651d40fd54b18b463cd2a57d33309bd52b6116949aa9571784a54c03f07e9495e07a9256a94f1784a4e86d8a94b0bec17c851aa947090c32b54a18d9651f2a4fc5db0bba13b2a4ec5a50b661942128c3e104a12f0e291852d1785526622584910cd64dcc38f5493a58a26929adc49126b54f7e2ef9002814f058c053949329324f7aa4dc0910141526629480db1f062004862913ea92f081c1a65493933a058c3999493014d49c667f9270a927303c06d80f50a6204543b18cff250a2c3a414cb7b01ea14c45878383105142b62f1901a905342b463a40a7814e284441480a72926058aa4ad269104d51be2be8ff928dd524e4ce87330a6203e43758c0f071a42149348f8905c21fec16591769f131dc47c454918ee2523e86293aca8ef1e845bd4829814e20a450854738afa15ba414c0a7133a029c0b18b510e6651c460786e725b603d42988bfb10522f24252806d02321da43ad80c901522c3aa38cc0f16f64cd6373945894772d943058a3aa54316241fe8496a4bf15f47c3d3351fed20a67fc905107d251c2207c60b0aee0f8437040a7814e103c49986eb0a5215d407b8f8725b620a492f85930ffa1e8c4ef90e906fa273292fc4a113f13e1e29492a11ff21b4c7c3440f814e14a40b1840f24be51cc9ad84a112fd51ce37587fd10021e8c3fd906921e24d3e4b49137132d497e294857524be1b4c7fc92bea4bf165440087fb0aff1bac2948700881f03e437585290aea15fc7c192910ffa1ffc40087d70ff6431426483fb24be4d3c250840ea69f1ccc5e8525f9f0620043fd91770da63fe492f43d787ae4d3a92fc5290aea4a443998b4c9f0f15d492f4baf87620f4a415c96922962692053c0a702c620ac294857513f212842a485930ffa423439988291327285c4ef86e7175d20a689b8a0c814f058c41580a712fe15d425087330a523e1c4d247f1905207ea2a4c5290aea264a053c163105651cc3998f831002431407a8529023201b4053440f881e10543f8854908b5029e2be8f8310021fec2948bd10dce1c0438186d328ee029aa43c38318e951ce7c18801218a03d4294811928a6518e0368bc6a0bb01b459d482b905624cc41594631ff21ccc3698529142e3e0c373905ca8c71ccc50692db0dce285a950d2a114194ab637392daa3e3211c8404b4da8a6301a590c0e30daa4bf2415c57516422d3429a8ff920a20fa4a3891f112d220aca3151f18da614a407a8f830ffa200467f87db0ff6431408c87010dfe019c27b86e70c024ab43998bf7095247c2a38c35f02820e4ca394b4d969a4f7aa31c73313494f7e29485750e6626942548f878dce164c3fe8cff28c6255a5a6c0f5169a3e0c3fe908d0dce51a41c793df16112d363999141180d2c86a3889630aea2c841af873316992c8629a8ff920a20f7c1f486d30aea14a42ca87ff0fae1ff467f8f87164231d41c18ac89f0f1b6492486cb1f0d2c8607a85750a52165440090c50ff61ff43ed8cff0952046438086ff00ce13dc30092ad23e22c827c3c14106960d9c8ac854f1f0d51c64b18b4b254312a48f55295870a4a8290ac17d04953fee32685bc976f14147fd4829a42a020a053c5750b2a1ff48469469071e03d43ff87d719fe15fc2548f871f6e153c2a68549089a056c38c87f1014e17a41eb88290ce12ebe94a89cc969b2ca44eb882b16b12c9607a927082c751c40b18b25175e2d3406d80eb290e2eaa5a6c5290aea45ec07e84a90b2620043fd8bb716621baca0d90f128422eaa592cc09164a1bac5a64b55a0de2ffa5a6c5290aea03f485f93f922f60d9c5bf946d18252c9607e90bf27f243848bd8367169a2c945aa948d8aea14a4373946d8e124b9e25492a0976f420c5db8b5e82c751c40b18bb4976f14a41b383a525ce2eda0b1c16328da3022a44c6e716a951b6a458bcb26a6267a4c9c6d51f75058e6048163291614a406d899f12bf03dc972416392be058c3698ff917fd257e36a816281a704ec0698f8a82c714a42ba90e12912264c0b180db12be1bac3808843216251b2069c16d011a034a4afd0e112be479e294859510021fec86291e682c714a426f948b0dd61c0441c87a3133e24544898bff16fe03dc0b19326a91743845a949938afa264c5a49177108642c47c1548989a6438436d92d71c0551c6a388bb4a90f12a48c75485895238b2a41c6f707360404186812b025e14f4a3f548181d649dc2be853728024f9c843803f0bc250c436c94050b763efaa3fc03307a60c1c0e9805701091f0640484a90f813eee25083e11f76164aa3ec5e30db151ee243848b07fa130aa3cc58b0e1e32441a6547787be13b2a3ac057036151c66048a1328e2) (ReplayFast.packedGroup 6 0xf44212809d01b6069418c94bd04de0c0431393fd26d10c0606d93b10c0e1bfc420875b1fca123429993670b0e15f499893fd27ba20340338301131e0a4483053dd82f60bcc17a94f9287d4cc626584bf010e20340bd82f305ea50fc428c4050a3506961af857d0996161c2998fe50e6a1cdc0a084df01de0f1c1e88425013a036c9b38159061648040be943f10a24ff4998840126d206940fa4851a62e09bc24684bf10a210140d281f500ce0c044b189a512fe255c1c6936b8c0a53c2180c531060253f20d2c061034a3f5c37d87110d9a0d2a212c0db0142526c009834724020bac17482e70616146c7f88081297a4ec440684250c4d04362be813709be03bc06d835f02821cdc39a853326ce3f9408683c9295a0d341a392010ad21c44389817f27ba027414b823d29ea50fca5e85a104de4dc49d8860726d64ff49b48dfca6d709bc25f8851010e10149b5805d09154dae9d8860726d54f7609b810d07920d7c0a0857d09be03bca56834d0e0e1cdca5180db0e6a028404693dd2622206c9f454bd89f613c43738c13134a496c53f54b1a62240049f453dd9f3e1b9c9ee8dff0c8e53144a453dd933e2c4c9c2c0f523a13e7e6098abb1636191ca65410d8afa137c07380ef01b60d7c0a087370e6a14cc7f28587099605641e990e3262e043404e8f9f27fa1e949d891b926624da49ee9013215a4fa29b4c5870996461c9f494c10baa1154924856ea66314cc2c384cb270a10b4213851b24c34fa436386d90b421bea3d2c0ef028214cc9b385870afa132c3d2926102f208cc0c4943f00f210040fc8061034a146c7e686cd0df51e962c384cb230e18749f4924929821e92930c1fb03e64e1403c93309f3f14cc2c384cb10a23e7c3f8808727624f748dcc1a9035601842fd4f9fa0024fa481a94d690a3461c7cf93e8821b036c98b826f01de15f47f28587099605648ee80a10e221c4c19f8013021a4da49fe868b23723fc404081a910a24f744b2c96525f546e607780a1003a14cc9b384cb237249849f4881b085a07ea9b4c0ef0142004c06d91bf26d2189c7f881a927ba4ec6a628942a6d303bc26591b927d2461c80087f0a69f0d1c1738e8d901a286452c86051d61214653f93b11ce509bea62899e826f1cdc39a853326ce3f942c3857d02b209bc1e683d1201604dc06d80ef10a20c2c746809d269e4fa48098633049605f4a1f884727f64ff4210842d29f20bd49b453fba9620fca319c57d099618ca9a7c0ef297a53048568f949d1b195c7f895010c8e4d3c7ad8e8d1e214d3e2be84cb2972477209bc57d0a6609bc1e690c30656055c2f09329026e04fc1f9832b1fca108429990c30bc21cd49b384d30db216ec3638fd701e6211c9a7931702b214c4380883927f64c245c2924d16b13a361118e8c905714cc861919b065509be7f2848d0e6e1cd44158271079e0f2413780e729e6540c14b94c9134a25a44a194ed12ad532639a83c901b62144701829701b6207ca6482ff0b4206b403083030dc65312a81c657297625244d289690c8e0e1c1ab8f42a9e7304ca53cb7f070e37da137c3c9079e1cdc39a85331fca161c2be84cb02b2430c19581570bc2529c99492030ada04f4a6a94ad230e4ff48ee8297047a02ec345826f1fea53ca9a7d34f12c64ac44d254f39bfe35d473986931e4d53267fa86d905fe16b436381ad00c20c0a137c99f14f22c4c035826e90571cd4a64882b01b6214642889630ae326942b8896890a34c5ca62482ba99214cc39a873720163f94246857d21860cac1ef85e1294e20ac1b183d302ae0d9c90193fd10a226944c794d981565042428c137262e14c4a79482ba97625244b1882b0c8e21443eb845ca97703d4a5d54d5885a213c1f954c98a661cd439b900b1fca4d9c2be94d501de0544a6c9503013a53249f491871e7d53260a594c89e7f3cfc77486a11e75532639a8fe50b0e132ca5c94c10ade532422a81790bc611c442386d90d8e3f5aa81c0ef0b0e15f426591dd293652e49f4881b1caa5406a388948a9b31cdc2c3857d099652f49f48633a9b21774328863329ff052c2b7547181ea51c2a6ac53326ce3f942c3857d0996430c19585e129aa055c9949203027e108436c85bb0d8e211c28d54d58a6615f42c390c30e6a0d8ca5c920ea97737fc32394719576461454a51198bc2480a805cc13133e4cd45bf482d871e20b2414c82928e2036c1d98159014e267429880f524b6531453b86eb06162d42414c82902820d7ca3880e701de036c1d98159014e15f4265890f133a14c407a94bb072e535492d911914ee1b8c375900b16a152ee07a94bb181d20a6a3880db10522672a7ec53101ea045aa7dc09b042553e62008496a083169482054f7858239d2a38c57d09be51c2a7ac17f0562069aa38d47107660564053899d16f614c407a87a124b62d441858a7688c30d8c32b445d88ba150423054d39aa20b0c6f5524da2ee493490e5471a8e20ecc0ac80a729ea243c485899d16f614c407a87a124b6534c5a88a7729820e6c37b94f7155e53e40c381890db202743658847060553e614b83631f2953de3238dfea9eb1a44a5e94d39ff2534aa38d471133953ce38093fb107153c6140882ca9df0e1c1c68b22a9db181c1c3882c94a7181c52954eb87a60e5c39c54e987a60e6c39c54e7a9b217742b787130ca1)) (q (ReplayFast.packedGroup 6 0x2dfc8428c12a3d32f1c29186d525fa1f9c8468aef16d647a45e854838b5216c4311546387a605641d852df8b5216c40bd81790c4207ca92ac5232411468e00480a0a0d3036c9704f4589161acc2424d41811a4c8a3d2c54d08b50c063d28bfb0a460c0405383b30db61b547a281630e7241a406d80e925fa1f9c7dc87a3107648e453b83111a8253a4a7591a29a830a5c32b8aaf161e191c05491ff1a8141a63d28bfb0602029ca418b510dd603e487888390f4641a45bd839709be444c15582e107122c3a7a2c7a517f61b5436d85770a460c040538733181e1b9c7a2925501b6482292ac6e70f4a1b6c5fd8301014e52cca314f458dce1b54291830d078e43c496f8b51107203e41c687a324aa3d12a59c53d0dce1b54291812f01e604045a890f125be3cb41c68790a8c72fec8378bc88f230b0c3c854558256528c7949401847a39a2991c05301693da618382ff0de60af2180c3c5079a1e9436d836306be0ecc5fd8b7b155e1b548428c0f0e66058c230864706023da2842c6d5070e3cc23d2c0a72902029c1e692770a6e50042f080eb025e144c2be83632492483a37ec3cd290106960759277062204ac03f80392861029e3d28735014e1e940d294b30af6269437e93fd131e12ac0559411071e255a37ec0a70f4a06944d286e7132e52cc4bf86050df91db63238a98834b0694a59857b0e6a0f4484293230a724ff42cd848d28aa03d48c286e70a621db2a2aca7f0c0e01ac6fe843919554c8e34892370c4e4c8c37394631c4229643038dfca10b0f2439a82710d2215ec0ac82970cae421429c93fd0b3602ec246945529862c0454580ab0c8e346aa61c0a9071e344aa2acabb16362fdc32380a928a94216348865704e212ac91b9085105a530c54c8aef0c8e0e3c70c54c39c420f8403681ed196120b65e38b090c0a20b2a31d463178e18148ae5085980e530c5e841a58a6252cc2bd8735210a532429c93fd0b3612340d286e725b6532a3b6cfc914d62904225866309be036c3b654cb94e22fa414886072255069653f82910c0e01ac0d28ddea9931a440438627246e4c8c37394c91c422964148806b194d532653894630c0e4572991cc071c422f42956ca7f29b229aa842c735296615ec02692ad0a724ff42cd848d26460f4c1b385310af65324a6b90e309be036c6ea90852995535e07a918529b22dc2a66c42d085607ec916c04524595326a648dd4a977301ca6c8be8a6471cd4348835f06c6118499152ad809a03d429894bd255a0f4c1b394bb17a246145b590e309be2cec06d9084a97752ec1f08df8a9970a0456454c985022c6aa5dc531180e1b9c93a94bb21c62d2a710c60507c23882a61c3e10d22195c55d86471c454ab61af94c3178e4ab45e854c38c0a4ebc2988b7727f6301aa5ec3f107de400401c85d703f552cea598737133d52ce39a94b30dce1cdc96d8bfea97703d488f8b76a9671cdc60953fb8dce1c241c3914ea7bb010480d534f880a0092805d269071a0b827e4c60700d64572779c4390c4d20a609e82be8f4b26740538633a8a62fea086c08d0169029e265810d0da6029c2c385331fca4fa47fb88290c6605043d283d1078e3bcc7e4900b202608cc1859200a01715f404e83d1028214cc39b858709961b4c9f494e71fca3fdc02180e726ce092c0be8209287e402c96382bb068a16942b794e307e54cc61628eeaa01705f42658847258e0bac1a2851b29f215bc23884be9f930504021918710360284a4d8013068e480417482eb0616146c0408421269d3bce1e88fe527d214cc7fb8043230e036c39b87351826267c373853101ea0454862874f1f1221145a987030616404c53c92c70c160b9ca668bca8f4b20a43d286d327d23bcc11e900a8f4b20a4319873521c615f47f286d327d214cc7fb81591de60274805900120264ff43d24ef39036402a319c6d327d214cc7fb88290c663f2499883d11fca010c8c3873526ce161c779809d27f625a44d286e7070e1c248dd88530ff61e9c872906912fe258c216830b27ba404c4068942a7f73fdc06d853101ea4fec809830b022a4314a4f8b851f122ca2a4fd317223e51c63d08b58a7f702747fb804326ce092c9d8817d108e50fc9fd94f905d64b1a779cef3264751c43239322a76342bc9635369884a530a998c6d3105218cc9f485331fee3f2499883c91fca1cd49b3815926d202748058043230e05e49c19013296650fa9b4d4bb1de725a44a483570c8e3bca998c6d327d220a47e487370e6a0f4ca8182972026402e91f8df49f931cdc39a900a8c671b4c2998ff727d21cdc2c3863290531b4c276c53302a23fda212c5a30b4a1c52180c383161d09be06a82bc826f13b47fc949f2405029e1d98159014e043409b83d10d221b4c2be84ab1bf60f3c2618df50a6a0fac16784e71b2a0fa49f04137933a03d429883b302b2029c2be8137095609bc1858b5124ea2f2429a91530ee249cc587426f8d2229dc303829100d63f246ef8ddd034b10e46534137876605640538691026e0d7ca75413787660564053869116f61e846ea8b51051653a41b18aae821b15f426588290b0e14cc7f293670e6a1cdc09b835f0282137c077810d078e0f44212809d034a05e4119943f068e480408582eb29f2146c20284be834b0d7c2be84cb0b0e14cc7f287350e6e050426f80ef078e) (q (ReplayFast.packedGroup 6 0x3fc4a4d91dd067e09440f693fd1f6107b63138e8c836305341af94810db615ec26f80e901b605040ed853b0b361cdc39a85870c2e07b4033811d00fe01d466d92df097e41e4956809d011a195c0d88d8703ce09444108f289b0f195c06d81f320063dfc2d0868704a23b94410c64729c5187636a8bfe836306c420185f90915185e1e494ad240107b629d813301fe0d7ca4086db0af6137c074859b0e6e1cd42c3815903da4ff4a66932524fe187430b81b103e205e4801809d24364fac0fbccbb1a3e02fc6f241ed86be0f4c09980ff0a2e143426f814125be12fc956856f0e2607b4086848a83db1a1c80b85f903f105360ed857b0a76166c24687370e6a161c0f681f701b6039407580e9215e1b6c79393fd029a047403b843919b60544a3194a310423c5c04e80250d1605e47948d871e8239ca78bc6db1fe23c5a310c5fb035d05362bd8f2703ee03a407581ed0e6e1cd429d8587026650ac07f8621084a45d404e8ff1029910962d385af0c4505360fb80eb029a0f3c0ed84248c4303fc28680e901d64f9493f862122e9053629d813301fe07dc07481ed029a3fc404e8d88829b1cd439b81db03da07dc07585870af614ec2cd848d01d23c9c9fe813301fe0534212c6db2761053607980db06c611840a68ff11eea1094300915a884b143436d927f2606168421281af0ade20347f68a1914e21b5472a4f2783ee03ac36d81db03da1cdc39a8627104252cc79383c91c661b547974f278e6a07dc0ed815128c53906a4e86fb1b171684a684d8982f2406c2d39174904303ac06d8251a91209420fbc1ed03b615ec29d859b091a1cdc39a8587025e04aca1680fb01fe0adc0fb93fd085a10e403e92770db6208484b856d23ba2ebc7918fbf0b5216c40bc85b70ca21a141258ebb28aa47a436a8e731b161a4c6c44d8b9c8247a25d7c5a720360b5a410c6db0e6e1cd41b183cf078a11844109085175e361e36a91e8975f35cc6c586a11b1120867f886db1e4e3aea0fbc1ed0a7604bc07f941d025507b60ed853b0e6e1cd42c38821259607dc08e807f00ea336c0f6809d052e4b7c83c41ed80fe019c06d81a50db6195c6c394630792077c0f68bae99b716bc2dc86fb286d2ebe7948f2f0c8e23f454c41f7a596076c41090af01d206942bd853b0e6e1cd42c38159026603cc0fb93fd19b618745d78fb49edf16e42da83dd1edd3ed636d8f7520063ec634586571e5239cc32393d299b703fc28680e91f624f9493f90790c434c0c04e842523b907de29d813301fe03a439b87350af6166c2c381f71e7e188483c84bf013a336a310c5a90b62188266dc5170a1a47740508425011a336c7da4f3f8b4e16bc31041f78e6a07dc5d7c297175d07de29d81330a1a03a439a81f703f64da480141f79f6214ec09980ff0a2e03a439b87350af6166c2c384bf29ae4ab479f80a127c202340fb918909154b2e0a88820a55b0f7422990789e5f2f1c7cf86051e5d456e8ad91e99f3e52ea8adc5230daa4bf47dc931722b53e7e0ac92ec9eeb2d4c5bf92b118253cfe07f850d0b4e109483c84530add361ea068bfe9043069436d81db0e6e15ec29d859b0b0e04bc095942d2476145c07d806700f601fc15b84bf1042425c2b691dd052e4b7c7df93eb1c05208639b87350af6161c1b183cf078a118475d86db029e526c8ee80a1084a023480188210e2a16b43108f3f1f3e2f1c7ba86051b0d3e7e36a88fd1caa2a627bad4ef180d3cfe36d8f27a6c20b2c79f4ebb8db62ffc458c6d51c05076e39b87350af614ec2cd8587061a040488b93f502661b6c07481db06be05041c990e3294652b41a3834d02fe15942b487131d763c9c9fe8077084e10e428d86f91f9e0a8c458809d20f24fac71b8e391e831a4c71948b18e6e1cd40ac82a30176027483c8917298622c2793d41f276a12fca3f801300b21be4050937109153aee1c9835f061a438ca56834702fe05041a6911702024a9414b81df03da48dca3f80a10bce1be400f8fca83b74fd407480e501b60c3488b86db020214ec099857b0b36123439b873502a2076c75d83c91ed2015c04293fd1e4e195c73490851e2f3c5c794864715760e1c54a4f2782f6027483c85af03593aee39a8737061a4fd40ed81511d760f4a786c13f0ace0404a149437109641e275dc36701ca036c88b81010a7604cc2bd859b091a161c0a58ebb27fa109c7868f17a976148c36a92fd1f7220ec91c92ac950b056405d865729363fc4794864715523e7c54294109e1b036c36d8bff04a21b5437186e70a3629ec58a827918f53aee06d86db091a189c9da941f097e004c02c80571e82212c41094a50dc61be410986870916112412894b31d76148c36a8f0d1eea1a5c9654ebb96ee3c9c75d83251e2d09469708bfe83b714ec2bd859b0e6a1cdc9fa815101d2039406d8101061a04cc88b858702b24a9403a84bf29964b7c12894c90142526ca6c81cf03b6019c8f48eb129c72a6447e8aaca9b33d04a6c808f25f2109431051e98c0a47a2a6ccf4103e6023c2129002a9af04fc7df80b519a1532e1e481d31ed1094639b92a50af614ec2cd84bf061a445c39a93f502a248dc080813300ea03a40ac92df04a2532604e80b520f233462d783db0b6a0f7466842518142526c559808d17fe2dfc5e58b1306ae0942a59c6050c0e2962842c6db17fe) (ReplayFast.packedGroup 6 0x41625a6c36d02720d547ce9059169a1ee23c8c0a70f222d72866c6e725c11e4620f8791219a267ca2b895688bf092c322845ea2073e8c8dd50cd8e62107c3c889a5210a255a6bad0011aea0fca842c37b04fa02a41de92c10f6940b60b091ed15853f7626c87eb1f723f6c41d91489f6f181c37f4f7f8dd60dcc7a0cfdd0e013c9e3879479069a390632084549b130a4c1df4ced892a3eda5c6c27d01952d363fd91e4958f12e47f24ac3892a11a2418c4a5089649423c8c975083f2e3420f879101ea2ce4564441f971a20c414980f51672107c7208b4d074215ec398814115860d846c48f269587195c1528f7f1bc120c65c68b4d0e621db607a8b3916251a9e1b0815688f71814264441f969a2e3472080f50a622ce423d86a709562bbc20f927519da2b0a353c0f516721cc43c88ac688f71c3c0a086f707421cbc32e8f4109560a4c3538807069a18f42fe820708f62bbc20f8b0888f715ec2c384cb0a664d9c23d882a8d4f0d4c1b083bf0f7620c437d876d0d4d11ee2b780ef108e11ea7dac2d11c053ec676e822d1d713e7e174851a9eff191c5454f758db6380a7b3c53321853d063988b129e770ef489793409e5314e41fe84b5087d2d367978b4c9d1b0f6c8164bab894a033a5a6cb8d169a03d441580db26821d8ca1e8baa9aeb17741254bab81ea3a325a6d0fd16992e365c68e411aea2eac36d8d2b1e520c5c7014f29828215ec1d08f27a5460ac47634b8d9c8235d45c68bab1b1215ec29c80f5166a454c3b8927315cd36262bd81410e1e161c265856f07ba0fac40385390dee0e846c4872f28f20d3431e84549b0f1d540664bab9e5e2e365c6869101ea361c69594531755361e25580f519da2e425c6cb8d1b0d20ae2bd882a9b0f03d42988b911b0e2ef2415c533265220aa6c3c06d02321d8c542838f15cd35d672083611aea3cbc387857b0b0e514c5d684cb07d647726bacf271aea3ca46958d8717213ca65c8940b1e513c9e6ba86910e7535d67938d751e5f14e42bd94149e4f3c9c5c6d453171a3ca66c38bac971b1cc45c64f2781ea2ef43738f270da613b46954f278a621c04421876b023201b45c84f238dce41fa790c4b507fa14e49459074883f12ac1f0841e88331fec3e9870524261062720ce41288a03d478bcb3915ad3b961498b129d1b2ce458d4e738f720ef272fc09d108d3246255864708bd1f568ae87d50ed12eae5c48c9117552ba61c18ae89c8303d42988b6111ba236c09c91850f42514c5de8b35175a132c2998d8717220fac3988bb5095636245d380ab288e056c27b8771218a1fec08a870101b61b4c8614d898dee15ec2c3908107fa12d408588471f7e114c2b787250905361e07a84a519da35d63988bb499db107c64883df0da64fa2648c53100da181408c904b0dfd320664883488edf181c3b74bcd96722b125e2c6f50e5d2d765ae899c975f0dcc3b190c519fe1e8c3dc816105c6095c1de479186e603d437e83b90dd603d43c882d1058a4a3c9a047918dd603d48bb879129892d7648680f516ab2ce45874b4986ee0dcc5624b3984fa512a571c377161d2a1667f908d287524360538bb291f715bc0498454905b1f6c237482181ea4ba48c082c321991bf637585310f6a1ee43d187fb218a0b848bb82cb02291bee30284a30d51185e3f087ea867f16a42dd86d886030c041bb836d15a10c065ae838315c5094600a81a102163fd418441db8a6a41447fc83e926ce530436c92490b761b1c1f581db027e3efc0f6c84729f1076e1f585350afa132c2b7808f23e211520a6cd751cda3c4c1638d7a823b169c2dc86d8814f029c18087370e6a15ec29d859b0b0e05640ed811d06220f341e386fd029a050426f920101b60394074811f024605f40488cdb22ea07b49fe80bb284e46e42678565121907b60f6848d067e29c46038291105907b6a448bcd0c4e1b6c30e92e114f22f145a4860b1cbd053608e86fd078e0f341e8831103b615ec29d859b091a1cdc39a81ed01b642bc091814d27fa09448f4833f8a4615dc36a92e109ba441ca5a414d8db6189c0a694b3067e29c47cf8ced1e420b147b341ed823a0f341e8831103b614ec39b9097027a0adc0f694050c2e520c2128fbf007a0b5a30bc53b280a425c09f813d0ada159c39b86fb006600fc30b46fb8af6161c5d791dd004a3c8c2d481790361185e93f812c83db1cd439b81db023a1bf40a683110c4e0f3484b813d056e1b6c1e381ed067f4ebc88141ed978e3e7c3029432836316dc328824a829b52245e68b55167104760ed857b029a0d7c0a084df01d2185c0d8857b029a137c07480e506be0504a4081db0e6e1cd429d859b0b0e0f4c1b381ed023a336c19f809d11f61bec03b842720f220840bc92148df71b6c31384bf010a52cc20288211902146c542901b0b42169437d4a859902092c7948ee3067a0d0c34b856f08e639ca47dc0db29122a1403b92e111f52a1636d86270c3a29e497088919e76182c5e24821a93a046c72082bb0a3615941a7433f8db6036c24680a100264ed412893fd150907b60a6835f290206c42bd84df01d2036c0ed853b0b361cdc39a858702b204cc28680ff237207b404e8d89016a208431384bf067e203466894b320f23b8c1408880904303a4a15921b084a4f9219fc627097e2034668889120f107b61e986db0b0e))))) (q (q (q (ReplayFast.packedGroup 6 0x15ec2c38890814f029c147840f17591b861628700851f0c042bd87910a760a3ca0186e08edf0dcc59446e1851e1fbc370840f17fe0a4c5e38b4b0a5a18143758fde851f0a3c3c883010a7615ec2cd858700fe1dbc26583eb24ee03ac861941727ce0fa491d8891a4921b642dd8fbf1f02486a3b7c40f06021fbc2bd86e117fe0a4c9fe8b4b17d20dcc07c80ab22150a3e37087ef081e1e44180853b0af6166c0538315051e18a451d88910ede37f2448c6db14de18744484a3ba4ee50c4075803902550a3e05386e1062a1e44180853b0af6166c147927701d610b4095428f814e1b8418a87ef081e3aec538828f054e37523b7c60514a51b86053879106021fbc39d86f71476040429d857b0b36161c25f86e1061e310409781330a36039478684710ade1c9c7d590528dc30c042bd87910a76040451d945f0fde103c3b78791060214ec2bd859b14761fbc053873b0202517c36d840f0b0e1b8430e9457161128ee3c883010a7615ec2cd8101282e4a943f7840f14761dbe5388b770ede2ffa51dc0a70f220c043f7873b0dee14ec2bd859b0202505c95293fd081e12341d092450cba28ea370c6f718aa1b8428d4a3b94e22fa45ff828d26051fbe51d87ef0f220c0429d857b0b3612e425d840f28420dec5e38b4b17d203e41fc902c94771e44180853b0af6166c25d8731081e500c60347ef8f220c0429d857b0b3612ec398840f0202517c603908516111c161c693c2881f1fbc3738791081e1c14180853b0af6166c053873b0a46134c25d8d2b0e0220ec7dc8b4907c22e423f7c6d50e0a029c2078791060214ec2bd859b0e7612ec25c8b9317520f84418861716911dbe149876e881f1b5420747a586e603e4885440f8f4a1c143f7852314761b9c380883b1f722d241f0840f167528ee2078b588fdf1c14180857b0f2214ec05394148f4b029c382873b0daa134c3c883010db614ec2bd859b0d8612ec3828e031bca0c3c146852314fe29641bd87a48e0b134c05387051a561fba51cc57707c218147ee490d88962b0a3f7c7ef0e0a0c043c887310a4614ec2bd859b091a029c5da8b3528161bac5c8870127fa20e45d387db0156513c57347ef814e134c18087910e0a34ac36d86f702021cc429d857b0b36161c701830f18aa2ed4527940b0c0e2e4497d8e328e0b1b54207870506021cc45a9945715911c1636a84d306021e4436d86f702021cc429d857b0b36161c7018c55061e146c37087050c5238cc3f7860b0c0a2d7451e47ef96ba28e43038b668e0b0fdc2bb85230a76166c24693fd084e04b406d84dd24121f9c27d8cff0fb641c48f78b708dc3315437b81410e1e0e842b792450c7611c4047845486031e4497686e1121a1e4418080f91672103ca108b02881f0dcc5a3430186022b14486430194e61e44370890d081e2a1c53986e1121a029c180827d16ba2b42180d2cb16ca0f845a48301224a1fba207c6e1121a1e440d9828d25962d9451d84a50a5a103c037870524262dca539d28b07421e4437b86e1121a2b8c5398a87950e09f49744a87950e46045e192c116052a1e52a8a290a5a4b02539d28b0dee0e8457192450dc2243405384d314e62d54138827d05120a4c91c8a2915d62a1c5858afd1eca52f41b086b3076a3a52539c4d325161bdc3c883a115c60c3c5394b5589a61bdc1d092450e821b6c35a8ee895c74a2c922890d15c62fba5a4c5230aee13625a3c0f90dd6148c2bb920922ea1c02370c6e1121a1e445a486d328d62d1c07c8b390daa2c0a5a3c7910da651ac5a34b498dc2243456280f916a92b1699d8b49158a2f3413e928ea67713ec3758bcc8dc31b84486879126761b4ca3586d516e604e4581835521654b2e96584f328814cee370933b12194b061bb92c128954b2e1b692caa6772d745bd46e1a5161bdc3c881010a7a162c0a0870f0742491437084cb24ee15f40758ff9210215bc31c83e908aa026c36c86cb06a11b868a4928b07421bdc9228791121a1b8499d92a514d94cee5f7837716054c0e30380ab28252fbe14683bd26061ee427984ef17dd4c0e14683bd1e821ee427d84f717df1fec59c902d0dfe181c57e46e1a5160e843c886f7121a029c3708bef254a29ca5f7d24503660a345f786db1dd13c9e793856e97df1ad415346e18aee148c94583a10dee491432e8791121a0c3c539828d17de0f7c26c86e10fce1fbc7dc860719fe1f6c3df883b077a43c41bb84fb2472486457e4a73a51649144868a7306ee28a2539d3031eca29cca2b8a289ecb1acc36d8f64a60712542558a690cfe29ca5f7c90d15c62fba91cc49509562bf6585867f15f92fbe486828d0a461e441de8f410f7213ec27b87fb167240b491c86ff0c022fbc3598b0a97df14f421e83fd17dd1e9625286e70aee0f8426c87e70fd642343ec87a50e354bb6369946b22914ba653b918116054b2ea2092c189f63d02947c4f31e814a2e607890d210a2c3a8b5c6f922d540b6055844b205949fe119949aa4eb09f41468a28a4a308548ee5213908249dc7ed933aa3e31cf435991e98dee0e8492251818afa14dc0759431109e04c28bac839108a1e8c3df82e105860ee27eec52d1fb904c6080830f026145760ca8b0ea2b715f429b945ea2931b545fd49538152254a7efc3731fbd441e3fd90f092a702ac4a94b5d82720db41aa8b4d09e6) (ReplayFast.packedGroup 6 0x15cc7e3521f81ea4d0290cc6d5169513662b984d88edf0db43b752138c3e10f2905ca2f291e2002891c4af00da448a904d273163547c663a8b84a3cb47948f851fd8f8a20428f8c49d243147be05591ee8d031a0424551efa432479627c846ca2eb04e48ba51cb8b124ddc86fc5bd1f96437a8cac5450b25460622580ab244145d6054926aa29f15245e85147946a181c5a9512d8562036286dc50d01fe436a886c4030a35442e3058702a187198c905903aa14b15d4a4c50858c0e451a7c4d1531f1140f62b980e30daa479a403c141100d3f7e10f8dc49fbb1b543b24fa98f7a42c49ba4f8f895a16627c0d305227e1514a3344eb8f661e22274c4e9233613aa7bfc3f926ea1ff43ed921e9ecb029c52f4f0da4961ef2772c6e7229d208e0208ff09017202c4114b558a522d5271dc0f906e605825aac7b50f7a42348588b549803148c36a8c0096570dec59546a99c761aa24bcc0a712f13aee0dd93929d2b1cb470a4bef82fe05f41a34bcd808242b220dc3f9091e106a5e1c5dd0bb6139a56dcb93071e2b6a5d7c6e7071e51a25d4c6f707424294922415b81ea3ea40ad4b6780be40f25b2c6c10e812d7607a80f912c52d5698091ba969b09f47724b4986e603e48864b4783d6385a0c7c03d012208cc0c7820e96173f840664b0381562c0257ec27312ad2bae2d3802491c304e44704ae3a25e0efa568c05d016929ae24792308dc71ff457e8fa483b7076c53586e303b62f9a562d167239529ae8428af8906b09f493c46e38dc620d40ed86d30daa2f64a358ac4906b1b8c0ed8b5d16d907b61f581ed287d1b8e41a81db0dc629ac5ef8529167e1bac1b980f911220b1417087a92162417c5814a6b87660e8437b8ad08dc720d40ed8a6b0dc61bdc5ef85290e0220e44218cff216216542a28f8f167d29ae41a81db15c628ec5758af914d62f7a581cf8f15fb15142ca4a6b8a522cfc37580f921e62ebc41e8a6b17b12bae51d83b90f721fec2338bdf0a5220f2571c83503b60ecc1d08ad1a48a1d0435a8af906ee09f46ec4a738a524b6252cd1f10e8120d60ed883514e62db4562813906da2d743d0835514b21b4c36a8b3f20b21ee45ec86f7020213ec3fd8fe527d23f5c872842117812b165b69445131128ee1bb8373159120d6562853b14e6076c5688bd90db6148c36a8c550af6166c2468a3b096a0a4c5eb80ab106a3dfc59f4a3b891a380c5e086051c6628ec37f862903ca2cfc41c88451b4a1bac1b980f90f461efc1dc82c105c12b4629d84cb1fca1234a1084b517ae0a4c05588350f4a2cfa41ac58b07421bdc08092a5248a146c532865d07ee181c354883508d92b160ed8a8713112b0e2b7863908a92a1e07a8b3915f129ce0ed873117c51b86896884488cf13cc8f2428f877e10643dc41db83b60a3c29485750b2a20243df8a5908ce0ef413e8ad688cf0ddc56b41db83b60a3c224c58f07661cf2207c37b06ee2c6a0edc70f0b160a3c2ba85290b2a1ff43d188010ff61b8440487bf218a1f6c20784cb076605042be8a6b03b615bc1dc844906ce0ddc564858f0dee49143a08aef0cba19fc2338b008dc314a437041db881e0a3c2ba85290b2a20243df8801218a29ac44883b906ee2b242c581db01b603ac89f895694d715f40a0835302ae421c06d913f12ae28f61bb90ee8833181429687fb083213dc87244dd8fc61ef2207c40f09ba2ddc09c836d014e15d44198a72881f0a3c29184dd0daa2d342a4840f16d5137626e828f0aea14a42ca88010ff61ff43d18a3d14d6103c5e34a6b8b1e0ecc250873d0e820ecc1d091f11c2a0ddc58444dd851e163c36d83b30daa43cc2a486eb0e8213742078b3a9477380c7168e33061e18a2458c7dd01b647f2207c0a70aea14a42ca88090f7e103c4588a73014e103c45885290daa514c5a68968916322c436d85750a52165440487bf100243143fd87fd0f460ecc2c78997147a03d49a08741161213741bb82d1077122c636d83b30b1e1d041d98a3b062e22c251dc6d509bb0ecc2c7873d23e21bdc1d08e2d1c3a491424883770cfe2c02207c0a70766163c3a086db014e15d4294859510021fec3fe87a3081e28f405385750a521654404875d0ffe3ee436a84dd1476036c24684b714d528eea4280a6881f103c36d80a70aea14a42ca88090f7e28ec539cb7714b30db47ce4a3b814e15d451d86d50a5216543ff8fb909ba315c62a80db14b129be14683bc881f029c1d9858f0e82029c2ba85290b2a20043fd87fd0f46103c5378a3d096e123405385750a521654404875d0ffe3ee47e380db14d70ecca0d85170a7a29ac03f861f08860f7c36a8b4894d70ecc18a812b00ce4964067828d14d529be1d9858f23e12966080853d025a109c28d86e321e5103e36d80a70aea14a42ca88010ff61ff43d1840f147628f2207c0a714b24a9436d85750a52165440487bf081e29c42549485051a354c16883be94b31b6c51dca3b014d294e2489194947b14a45a586e18dd60dcc07c82e10dc2224251dc6d52909224629492a88fdf1bac878440fa54a1b6c2ba85290b2a20243df840e8f2319fc8f4440f94e212a4a42840f051a404c1df82cf1b39103e254828d1bf6377409186c108810c061468a2e814f1e44180853b014e15eca01853b01d649dc2bd859b21861784a6a83d909960fac29d812d01fe)) (q (ReplayFast.packedGroup 6 0x54ae2bd90da909f49dc427842d286154a630e8c10aa4f1b54584552586ee0dac4ef4abf959a270c1bf8abe957b0c9c12e82db1579548ea6d8fd5074d536e08080fd074d436e07d90da8c7318e42398454a61b048c03f807525be4ab425f4f3d8dce43c273fc6c305492a96332866b154905960b294da9af735ec98a930d1d5535ee72d8e7f04363922402cd7b100a3cf2732c2cf1cc954861628f1a9cdb39b41648f12aa3f03547bc83930579525e0128147292d48f633c923ca3fb009c2e1841509ae0f948fe8610a06300a49d090311eed0cee0a0833b1901547611d8e68aa370cd415e53ef84b219c28e9c0fd27dd1c6633580ad23a61c62a8cc57b02ae545e01d80d2aa2b0c348715513894e165a9b9c66b08964dcc9c054619e1a0eea803c52b212616522a9c51902da4fc439741438a7604242c386f7074a06142a994610286159c2cd851b08ee401aa88c0630359415e1aa9056aa1f14ec8cc51ad8a5246b49fb44f58f6a13d4419908d23bf13c48ef550d873e45eaa85c1091f15542607f80771f794bee29592fb07714fb698391670171419e07190668feb0f543fa4817a7da37d23a2c745102d541e396868aa34317d480a4fb59bea3ed46a64f1f88b2104c1f14e6b858e0b2c6d24dbb864a381419083271b890c9619083251b8d36162ec803d203535e68d083ae9aef35dc6f18dbb1a3935de6bb825b04da36a26bbcd0b04b2341a6b3cdd7036a36ba6afcd5f1e3e35dc16782c11af1357e6af8d671d060b2c7334d6785860b447354d5f9abe358c1628d669aef3c7c6bb82c91b093c7e16982cd058e3c7aa82c013001602029dcc69527713606a82802d00623602a82cd63005e39e221ac4350c4d1e563c48795040b066c0028204a1d714bc87546179fa2185c234550380a64c92a71c7d729c554066a694fda15e379aa7dc4d307c248dc6585067a0ce3f42923c12f248e04aaa6ad46b24ee1784075857d0a6e04aca6a8fe49097162c37b884aa9f30dec980827d224d53de0759136a0171bbc80554f585ca0adaa79c01f00220282a78c01d001e0282a77c451091553b600a801b0171430e24990c2a6634cc47804893901a224a76cc5291db14f669ec91b8a9d3404c80d85d908854d969b280caa90352046ca4201840206663c78198a8bb03f485f4aeb82f22bac80d40ed8a6e03b4a2e54e78d960ae2a71c3e108b553662e085eb082e1a7c30754d78b8a05d41f187c50f09515e2e887c528ad53466cb82171b89533604a82129e4f1c3c2c58f26883b13cc27c841ca99701bc2528cb2a9934ff431354c58c7e084278dcf1b29ee3cb27adc12b026603a4286851301fe3d6aa61c58d02764a22a5ed4bb211e4fdaa5dc5290b3152d61869116878345ec90283c120c552ce09d91ff02d152962418487080a02d2a4ccfe9002606b2a44c0370321521602782570335520e72c8e6f037a38f26b0cd61059639d20b6c13b02d952066ea81c31bf951fe6d28d4309ae366a203c5fb080d51a61e6831c85c71bbc17154638c7e08329e7c5750952165a917c4cb099e1b7a8f0c371214d43b6254922f24e51c8609d839502060d7c26f8ec701de034a2a7c6f70e5d11b6236846b09ee4782237c66b06f209f49e7416182c2057c27c84fb0a9e154423790ed0e41518607e816e840718bc1328202a8af038c1f25455801a002c19a8231042216cc15e5453882a0f8aa27c08b0401512e6ea83cf1be935ee6bd8d7f059e3582a23c6631bc550e607b86fd077142a61b681390a5250e48ac928b19fe0314854543d82720db40af44ef86da13ba8cac16102be13cc8ca51ef8fb633fc8f7543b86ee2b52a19c49d09df464c3fe84eea833005c00e80b4a5af4b5c18b54058926513a595c1412831276659589d888ff15ac23f44d98a3e13627e8c5211fa14e8e29e940496c74e8c5b153138d624c4aa15c64129f54bd629592f4a41f15f4907525b8a62496a86bc52d21ad4bc629192f08ecf123c3b354278d961b7a980c38f26014dbe09c908d19fe1c249b75411815602a457f530199fe509ca0844ef8156127498085990a8a1504277815f23da52faa14c09515a1509e0549460a3cb02ac24e93010b2e0d9c3fe872f19fe1f6c32e91e4a83b12748c95415895e4dd2980c49d0b2e464c3fe518b81c6462a864d0c90b3113d61bd87b50f7a20f484690b1260213d2a08d08d19fe0e3c27a9284a81b49cc84f85968227431c08953e7865e0c1a9f2c2b329e94f8660a865f16ad4f4e0368a56a787134426782baa67b1c7c27b933ca76314ac9544fa58ec6431467f88011f494dc63b18118a19f15cc601505fa162417c7d2d3210a8a456232fc52b01ea0e343779291219e15147d240078cbe001a9b4c019003e0f6c05a8484a3271f6c67f80ab02c2057c27c9192a67703d40b0530381b63fe27e3c5291f8d4bee8488598950b200486292e88dc7433c07a85290dce2a143714b8d81522e32976c53d1d81184e30c8612a4ff00f493f52e98a5244fa96cc2cb05c12c761c18b1ca35f15d48d79174a5971b4ca358d2a8c27184c2de52c186e60ef2569c29304fa2b4a944c4cd25114a3e8ba8a8aa51703d4a2052798daa2dda935c6d517d1492e25985989eb73efc2b74ecb9eb63b2c10d8ef6a473169c2dc86dc907f32545d380ab093a20fa918c67f0e81488636a915e9f8f) (q (ReplayFast.packedGroup 6 0x5fc0bd82fe969b1714a294b31828a1c3c1d1834c840b17b4317826104092936373871e947306ac9de8bc493db36fc6eb821d1b2127a637387d0937f4f0c7bc86cf0add236603f8fbc91af45442ca47d18daa495226ec6070fa104fe24f912a8163036c7b340658a76050c3988c1109ba04fc03282710af6543c46b8a1522c22e041aa80b091af235c5f28c110b161c3c46c865711622adc36d89138c8e38da46cc70f028205642c586a7162e03ac05486db1a3e3154a6e44dd82860194138950f091a1cd4398857b0da651ac26e814122c21c3c77f82a50d4e0d8458b80e9015252b4065834d0eaa0e8467f927316ad137629d86d328d61cc4a948143027e0194138857b2a1e2e041aa88d91dfe02c607e8fd5014645ec1b38be512322c5c05884dd17e5236609f814311af2e041aa813921662c5a46ac3551701234670c86931c3516ae1aa89de8287212c2d5814322c2280a0a1c84b0b5604fc03282710e6214ec2bd950f140623bc5b6917b01fa050c058835506ce2cfc25f83b70dd6505c3dc910717b122c6075920e9097076c09f465b81f251022d5c58b13d216aa30ec4cf057916aea8785ab096a163c05387310a7615ec30e80b113f228349d78a128c3b244c47193af11fd16ae2c780a7027e019413887350e62543c25f85ab0cb60b64375861d283641a45068be922c245ec7ea8b7706ce2c24051835509bb1374a02461d8dd60b6425f861d2836036c5ff86818aee495232dc58f014e1cc432d8b5320ee284a32dc58f014e196c50690771695196e398873500ca04fc2d5950f097e163c05385230aee1b5432d813b1faa061456480a3168a506c45894048cb71a044eb45ab8b1e029c07e810113ae03f42c780a70af6284c50686eb01fa03cc2bb8a0708964b8487880db107220ec3d187d71f3232444ef86a7137504fe39a8bb90b1e543c39a8065027e16ac32d80a70d02506c07e89f08d034a947ec465b8e6a2e7a2d5c0db01d62ee45cf80a713e22eb409d818525ba2cd223ccbb903b32e7c05389f0827f14ec39a950f0e6215ec2c784bf027e02c45dc81d90e6a543c2468bb90b1e1a0423c865b0b5628e45cf4681970e029c4f1465b8b1627a223cc6d328d634aa23ac101060e04cc0978057276901f607e816880cb01f403287350e622ed41408ae688e30a4452740b18b1604ec8bd80fd02d202c4395872702ca02cca1b84d120f20094019812c83b34b2c2c58b9b014e27b48b0813b22f603f40b4818516be500c393816516620ab436d93c318fd04fe00788d111b2234c46b9431275e235203ec0650e622d3203dd449152e0a141458a4c80cb162c4f4905129d201ec09f806500fa024c22a85b720f101f603d814b0b1627a4828873500fa15eca9a81511a561c9c387917b102e0c3c4df8d2a80cb04fc03d815102960394074853b0b1627a482894e90e6a34ac39895290db601f42bd950f01fe01d4099830f00ca07647ea8c390ade11c43878fab1ba61dbc99841d980be54b2032c07501fe04cc18780130b16158c2b4863908aa39042388635069a45ec3978515017601940ec876f109504fe03d815102960394074853b0b1627a482894e90e6a34ac03e857b2a1e04fc07f8075080a04cc1878c390a3611c49ff917b254626fa09fc58b0a7627a4828950f096a01ec0a894e90e6a34ac398807d0af6163c09f943520f24ab40468d0b08ea047c7ea8b9688eb3d6c3938816827f05442c58123261a4b7c40b90790e5a1c9c046848b0a12023a03dc53b0b1627a482894e90e6a1cc436d807d0af6543ca95812d025e01ec03f81e303de11d48ff84792366195c05094f10bce04fc04981572156023c28484cf0d0111e639884be88eb14eca95812f00fa04b40f7807f2476162c4f490510e6254a42bd950f013a12fc353952f08ea11e423b865b027602d232dc1570e46196c6398c790d2631da353c1410d4d54bea958fd500fa14ec2c589e920a204bc18787351a560e9c4df552b8b1627a482887351a5603f4080952f01fa143429d807d2476162c4f490510af6163c0478b97016a342a5cbceff2a6602a458b49e98af6543c29d927726ce03aca35932924be44642dd86c92a56505a2d5cb97014e27a2238c58b0e561c9c28d808f0ade11c422a8e410b4616ac2db85b3004a0aec02f8fcd2a4554d661c856e89bb13741db55339dfe1b540538bd8aa5f1c9c38789bea9d34fac48d5139812e02e2828c6db1bc93bfe50a8efb8daa28324dfcdd90edf1dbc77d89d106d626fa77dc36906e2270263dc58b0e4a023c31c856e90973bec77f86931df901f639a807d062a375203ec7350a7601f489c80e910963fc4072817918f653a404e8e8c98f71cd429d807d227203a44258ff101ca1cc4a87809d15d612fc2028c3911cd212e29d873500fa44e40a8853b00fa1cd489c80eb0db637946eb82cf1b2101f639a853b0af6543ca9780db1096109c03e842d20a21b6ca9a9097031654cc4738c7b05a6316aa99c18b0db6036ca0d83150a1a03eca99858b056e3eaca9bc36123b954d629d952f01b6543c425842d20a21b6c03e8077084e1cd42b3813f028204f457588e7062a0adca99c0db26c20b1c6b048e78b16239aa98c0ff1091491e1658dd2909700cc042952f01b614ec9238735062a30e4425552f9a92048c6ea552d98721c8a695cd2b1771) (ReplayFast.packedGroup 6 0xae0ce80270436060410a802b082a00bc0bbc177031607740f18ca682ef364406fd1dd194100be0c08027005e00ac0ce84111b3a085410d84c71b2103463618740805f00ac20a819d004e086c6ea951d195500ae0ce802704360604015802f03163642017c02b033a062c017408b837e1f22039c3cb0d860aa2024c08d15a20a7c87093b6805f0604015819d042a4ef46ca402b833a009c0c08049005600bc30880730436077c1574073843607fc6534049804e086c0c080490bd6151c02485eb08d6060402485eb00e50126013821b0302012406885470092034410a808b0396341c01e91fe8117060402480d100e736340e89532809306cc1eb819d0b960f54013821b02ee06040458fe309fa203c40888150f8a1d441f289ed08ae0124039874301be167c0e5861182a2350a2cfc1511a8913f60d985cb042a183c34f84fd0a8f36446d481cd1ba913f62358d9d098f0f3c73f446b83ba072c6d6445788ae328c0e58ca088af074c0ef8d8c87af172c3c295190f1103460d980d10f92009c10d8181042a0abc1eb81ff9b22078c6ea40d18366009c316821b02ee060410a81ff04be098412e80d1055e27b41ebc1df1a0a00cc8ff42af9942329c0ee8caa81a3172c1ea804b0c22203c40888150f06167c3a187c50ea24e842638f1f169a0f9403980f7055e1bb432384570a4a037c06587550eb61f6c068846b0a8e0f5c27e46118096172c1ea86110c1e53643238b4d0fea1f0c3e586e50f061d0c3a993a100e603dc15780cb05c21e9c3ac419d804e086c11081810c8a0854a6e8dd7007a06740d981df03c2072c6568e0b1b5e1f2412f91ff1a211f262f584150056172ca6b81750c8e4e2a0cec6450302369ca6e418d842a3fc2013c181042a363c6e180271b8a00f41138ff31b7d009e6e1930f1b921f240c08d8f042a54b40c681e303ba32940139402831b37442e584091fe206340068041006e16942ec8d47194a373481587c30f060672815c02f20554c3e0c08d8f204b085440d47c98302363c3e4902503ba370a812c1811b1e369e10a9362833b0b2c6e082bb05b20b9c6d3804b0bd606fc0ce47c98302363c10a803d1fe236fc1138dc502a206046c79453194a351c01390011b91009e10a81811b1e00f46df930f1ba2172401387c9102a40946e154578bb24992812c1b3039a07946d38dcd0bd61054350860e804f009c10a81811b1e00f49878dd10b9240ac20a90251b99514e0c08d8f2892078c6e15449842a50d601b8ff09cd3085473441818c8a08547ef8225043e36fc0c08ca52a5e47761e581e9053d3a9e02a8337824202020c0d52f044a087c6df86451fbe0f2c10a8181054307ac1504181843e50d43228225043e36fc7ef83cb066e060434886db0e8230de0a8832a83031914a298337043e08946df85cd0302515c20a81c500523f7c10a81511d4e4ef40e88da70bd6012ca24860e986b10249014337843e19147ef9403043e08946df8c370c8a30d47ef8215058e54bc6e083cb066e00fc0aa91dc866f0cdc1b25457a8ae366aa99cd952a5f087c6e1552d842a54ae2f19264aa331f143fc83e30c8e183aa6ecd8f1b4208846cb54d18b0e162c39f4c35986a087c62754579c46087c6e44ea79d4e351aa29cdcd043e38ba7efd45304523f7aa29cdcf043a3832a24c811102a515c3a88072a88307a4091831ca86b374416782d31b8a500e0a88d46a79716cc2ed83650dbe15f40a0900ea77b0f2c14f53b5a98219624f6cc51042a4ed49e593bd286a27b40aa814f2806403c32c49ed93da0864a6854359872085c618540382a2500c6a482171a85500e2ed94031bca0b4c6c854178812020aa01c2150cae085ca018ca10066505aa01c0c52805505e10a82170cae02840468d050186500e35d8d9ca77b4ed49e5821518a230d46df8d8f044637140a88155029e351c80786590bb60b4c6e853b5a5e6314610a9247276a31446278dcf0432085c7068da102a2055401e8d5723ba0284987801b1c6e4ef41658df0a76b085411382250436363c61b8dc5186a00f40a881550142477400d930f277a4ed46e053bd866e1b3c15e53b59a8e0b2c6e85247842a36fc6f08c3b1872087c1108d911bae00f40aa80a123ba006c0a88d49007a4ed4932930f0b4a379415e9246a76b05446a4803d066e4c3c6e982cb1bc91f5607a85310c0a12c403687d521d54ebe03684b10c0a0ef43dc87d3218a107620e90ea8dfb03dc37e50a381ee454a63fc36d027231fa3b9d43107e111b63bb88590ee61f84055866308d93e8e7398fa321454dce2e883e50d071a0c0b9533189e20462986c033010545468a88fd0a60b37641e78e04a5bb1d7c28d4307861a1bdc183527ba6021d5493d51a78cd6469a956c27d07754a8e1a9836721290f062be80eb0a6e0f0290dc27d16aa0ef27d4cfa9077947de7ea8019003e02e230bc44b0c2d45463f387db14d5154e87383a30e1e154a895c4672681441e8978110a0d315e49fe5051851a0332804c49923693f668fb80db02213d6e20483e1094a48dc70f4e7381520e3c0af4e1ba6ca165a648c379214931fe0719304909b03d4426463b8bb6194222ac63b08a931e68628e7298ef019439d4bc58aea12449b94b9b82760d7c1ca9518936b486c09949a993520e0c1c289b4935326a41c78a42972f178c804834696bf)))) (q (q (ReplayFast.packedGroup 6 0x22c61998143155e3e3447087fc8667050c5578aad099614dc19989bb154212a49e787fd19fe1f6c4a38a9511622aa4a0e80ab089652fc1fb94f7152e38ec1bd8a8f11ce2aea458c143155e0ccc4dd8aa1279e1ff455688b1153214dc26589b7157643e4547810121021bcc29b80eb24bd26de19989bb02862abc55093cf0ffa33fc556853711622a641fe84cb11ce116a4a3c143155e0ccc4dd8aa1279e1ff43ed8cff095215d455688b1153214dc2658139213248748c08abb151e2aa41fe88e691c333fc947433386662ab2458c143155e5054a3586d310021f4c3fd8143155e149c4588ab728d61b4c075915f222a2a3a458cab702862abc257852721ae457c50c830f151d0cce2be80eb28d614dc2c683c122f648144588333215652e2454c3711515229e36a86eb25e12056186924082872a8440a8ab70a76163c0a1857b0f3e029c55d82af13761b9c83780fd28be2ab240acab70b1e229445190a1102a26ea151caaf05462aec37394f721e62ab2151d4f705462a8244dcaaf11362522450c0f51f11116e22d8a8e904320844a4889d155e226e81e889b1559227639a8a969043252441089ba913726ec4a4889b152e208607a8820913726ec44e8aaf1136227e2548aa09137227444d8aae913b252439a82af1fca2aec036848d0e6e2acc93d8a8a913725242988599100243148f592e926862ab2171c0f924d20b8a44cd0831529225e55d93011515209e84687db0cc6127c99e47f581ea1fd43fe82af155e3e0c550482196722a2a3c4c789156e20560538aa08f1303d482f852b0f523e0455b80db01c61b8c5568abb10422a5c40a8789143120862958f8101c62ab42be80db01ea20f4a2283b9152a0d4c8b74815a26e2a548748a8f06160e6c6fb47f5a4e22a2a3c4c52b01ea3e9489d446d8f7e2a5c13e846d13760ddc1de446d952e228c7f58353077d0a8e5568ab70b1e152454c8733279e1ff467f84a90a7a0a8c55d846d217e26ec3c48a8f061a52d40978aad01b6463c55b478990021fec3fe8cff243a2a54a7b8aad156e147c910446d820203f454789bb08b749cc54542a385464fe48708aaf279e1ff48468a9522962a3a151c9bb05462abc2ba93cf21321ff49808a8285472abc15193cf0ffa43e49808a8085474a941519514855f116c0328abb08b62a641578a970f1215ec9fe917308da15ec3fa89ba88db543c2468ab3112e2aa2157c7892a1e12342bd93fd0b1e209c15789bb1042205423688e11522029c5494815902a2a6a410c06510422a8a157c0fd22f60f141574789a2e62acc0a0857b27fa45cca8780650a76161c3c48899152e137c1af94f70cae1b6c07494f329e20284a4d8093113648041e48a8b271e0a045528de291370c3408092a507263ef47f8834d085a10e42b287130bce45ac86f489987661e7a44bc37b02c11e26a87857b27fa45cc0328aa3155620843c48a96904f163c8b98ab1153a227c45080a7214226e2410c0650b1e22a44538ab92142029c4de48158b1e227444d8aa72142029c4db47f581fa3f541b2920501d247fa3e5d50926491f0e9fb88530ff63cf23cfd17318ed0586331846d0156058222dca9908b625223c4c2930f11116e3e1879f08b51e26545938f054a1e246f144d581460d9c0b6445b8a7215ec9fe8aa10f962a5c149857b0b362aa422d8a8f09aa26ec20f8ab689ab2aa4348907715764e3c152944688b7112c149857b0b3612341de87b70f721f5c55b90c50ff603dc8a9917726822ab426a84d708b51f2e2bd8aa1152e161c2c783670f962aec55b80a7137604ec83b816d02d62a3c286851906d22a5438793f124891f2e1bc8a8a8f93426c38e47c3a2e62aca3d6c4f7239d1e7e54c879f0e6a43843d68a9f151a251c44c8897154603dc5cd92b115211eb63cf87350a7215ec9fe859b091a2aec45188a5156e2aa43738b9b08962a54384871915151e7e4dd8aa10b1e029c55b478988c62a943338ab48f0b14bc86a4767815612641fc80f5238e43aa3a9c17b02f207ca203d019080d04d609a83508ea303dc41347438f463e62376cde721ea37d2181c5ad0df20af418146b78aea43b2308c6f10571167e74e81c31d21151e1f0876689fb36340e18db689d307046c644c78f3e0b721eac19507a911ae26884cb0ace3b1a22bc03501e101ce1c686ef01ee1c24156807287cb03dc89d43d781ee52521eac37d1d2d0abe09d94b30076055a12fc0e31f8d067605591ef1b0d056e035813902b50606036906680e704e4039417795760e944dd40df8cd64542039c8210f5900aea5280ba804f009c01595328093175c901402b804e00ac8128df8804f00ac013821b044206043228215009253747038dd703ba3fba024c04924ca062c2f28fb2809306742e08c311b22366c1e5803f009236740508155029e0544049808d1a0a05dc03981b303a236342f5825f02ea1e243fc80df0812183c34886931b4631ec39d40df87e2466c7b384e9098612f428186b70915012602480de83ff146c17a862080931a7c1e585c1082e030468281ff009236341508da30d6a0a92150c5e90c1e203c3c1826102e901260e8804883ff06cc0df80491b19067615082af1036376a015c0270436060410a819d005607fc15082af28ae377a157c1dd03150a866c88d9f07960a820ffd533005637f4017c21528ad) (q (ReplayFast.packedGroup 6 0x52f44048917052623ac277887e90bf219c48d852911ba23dc24e85990ffa33fca5e80890cb6245448d852911ba23dc24d859910121efc42f886b11ba246c29488f70936166440487bf10be41dc45d485f86d6429a32dc88511ee237448d865b10be1274a5e9077123d221646e891b03b621ea42fc527110a22e2320c5270c8214d447c88dd10be246c2988c7f10e1190646e891b11ee007c00c888f1222162c37b8641286e21c405b836d0156343c1778d12911f1b9c23788ae910b196c48d852711ba13341ed853d22e63c64473888f12220a348aa465b8a4e237444288b922e63c64460888f051a227c32d8870917322e448748859236237447b88851293231c24e83690dd614a42cc87fd10021e8c3fd90c522be219c07b92d925c522fe29a9346910b246c29388dd11ee3c6444288bf0f7a42c424e94ba917f0da41de828d112922161ec92770022008c00f8019117e22142b9849d051a165c40487bf11d629bc1b6886c91730f6400883db003214e445c84bb1291256603391e291d745ec1b391249153029c47548a381fa336a293c52711ca228c47080110032019404183d9120222a465883e111e1228e48d857b0b720c7c2da87152986163c0088023003e006447880a7280d149e472890f11e223dc293935b0ffa1f6c451937e929f04240b74949810210fa0adc53102b5251e195931127d12386299936691730f641ed85390976484a458c51f1f7522a6433806d11c90c9670283251bd5229609c9256904320849b082c91ac1228e05688b6913f03f48fb489d9e363994736489b8e12247a44cc10923ed225e09c91c49083161c2bd81412511209e0a083aa90434d846bf82c71ce919d60f394888ce73f7ca6e46418b1a0424a1b459da6ca164a288c35f068d142e339859d0ce90ce6288850b0c82082c19c856e8fe7193c7fd47cf8dee1cfa22dc5e3284d0f060f190ac87331fcc3e7839507320e7422d8ad7161e2c6c564914b10ae42c47c283c112ad116e22d8b128fe7116c589839d0fe62c6a3fac0db25c51fce1ca839906ce1fcc56b8ac916121c24377851f25911fce58787cf87320e741b387cf162e2c6c56491bd10a61fec3f987ef16111fce1b387cf162e116c3f9853916260e7458d91bd10a60e645648af9262e3f942bc84b5078e2c043fa90c312ae13e48a947f59fca14e42c680fd2446109c2169261092d1fce577839d0fe62c641ce87f3117622e43fa90a112b11fd61cc839d0fe62b2c22d933f16291fce3e7845b06ce1c2458b8b130a5a181477247cf872a2b5a22dc73708b511a604691a32649106e1fc83e10896106c3e784688fc31f8449b806d14411f86035806f129d116e1ca845b15ad1e2607b9341218e4d7222dc45b161e0f041cc839d06ce2c5ca938789237a2c6a3c4c52910a61fec8af8ac88ed71c248dd908f26b9116e1ce895716360e641b3845b15911d3e3d182a28e374c7c80d454b998a06ec71f446da59e083c2d982ba88b7432c8a5444990aa1f84535433381ee0cca100c5eb04010cce036852f18f20462155c29306ea209c893417780da181425890e51082210c7ed876b0839050e0a1894902ee2aec55b86e708922a54a2c89bb06662a5c15590e1151d11260bb8abb05562a3c84189bb252e050c4a482ab151e420c3c489ba86672adc0bb8abb0286252419990fd13750cce1558a8f11322adc224817795161c5c1998aaf02ee116c44e417785562a3c4dd81772a15116e0a18949081703d459c43338b1e050c55b83331376226c2058a9486670aac547889906662a5c55b82ab151e41dc224d45b1575102e1998a97028642a44a443338b1e0aac547814321c20ccc54a889b156d0cce1558a8f21c226ec1998143129211243fa433385562a3c1998abb21c226ec205844987062a2a205c143129214ac63a8cff0e661ff47c78ab286670aac54790e11376050c4a480f5230a2ada155cab7028625241998aaf0a560aac4dd889b152a04e490e837f249a42f43b88cff1f4a471436980db0ff61ff41fd8aad1ff213242cc841715310cce55b86eb055626ec0a1894901ee1e848ed8a95155a2084299857911422aea155c2ab155e102c1998a968817050c4a482ab155e2adc1578737267e2aca155c2ab08162aec1c58a8a8817116c0a1894901ee04ec2248a9705560d9c0b585070a561ccc55b8ab321e611b4556840b0b310aae22d8143129203dc2248a970a562294451854b156611b42cc87fd0f460a8c1708a9505560e541af91130e41152e0a1894901ee112454b813b0a561ccc55d889f0b321ff43d1908d05460b8438d8a9505561c1c1ca835f069511b62538aa0889311240a189490276163422d88a9156e43cc37e9439155a3e741a984cb0afa2a54598870f1901116e3758ab6881720042be91528667050c4a48ab70a621bac07b82af21d64cfc03687630e9e2acc8e6908d08b6102c3f983f9155212e4199440b8a96422c205445b8b06102e3988aba86673f94204840d081632cc8d98e1e854703dc7cb414385462a3c0a18aaf0666147c7c688010ff6488455b42a382862abc22d8a97054626ec55b889708da0e7c0bb94bd1529225e0a1889f155d11b6151917b1375116e15190e113750a8e1998143155e3e343fe8cff08b6050c4588a9508da0a8c55b446d8666050c5578f8d10121ff444b846d1515) (ReplayFast.packedGroup 6 0x290a610cee3038239ba60bc2d122bd2f1605691a6977f038c4534b4d81fa04b25a4c7fd279d196e32d9282968f1c3c1a84b3984fa0dc48994b1d8d2a1a746f048dfaa0236541648e028edf1dbc46f8b1d06fa0e244ed4b1d963a274a419c13906da20cc1dc4b03a7d23f0c7b34ae395c60462578c52f0fa643148e14acb812a02e255fcabd1966345c05f8ddc957b2af406180c5191d2af665380c11a15271655e837906f6271255ecaf106ee27ea55dc6b50e5d2ae62e381c51eed0bbe177851a82cf016c0b34991a5ee264428f852513352ade402826f1139175e6dd8de889cf175c2ea84e6956714a428f8c029563284c25889f8955f12cc5a94aad801a0212555c5351f0d18362e0862b0c1a2aa6611866e954f14dc7c34aa586e22b5a30ec4d10c390afe26784d1067a0b9415f4aa3885a46ca550d1d520452a7e2b98a728c5310e43144a9d953a070c0e08c20953b305c0e38c66953706f45454a998c6246c2357c6af26f12a560e793b29527094c9cf4a918a1a13fc0994a8f83ca0642546c6bb0ca12a2e2f59484950b00e49ea4a838b8e06e42f5860e950310240434a6f84b23aea22bc12308ad1b761768c7084d3133c26585d50db9065e35d84c2809f013c134819694d71ad4396873a944317b49cc867189d619c24dec5db245d26ee2d085a30d0d26e60468ad0936f12bc2598bbe9333132ca39495f8032007c05a4959900a0cbc410494993ee01b4498491f9346102c58c4917848608f42f3447d8b12142423e856e92230ef482a871c913b22747368f1a920f005400d80b4913b548444e48f98bda40c21a1d38d06830d0c1a048f781522c0a479c39922f523b6051816e91d717042f4864923aa183a27ac37b09e9237e3b78abe91a314bc891486180622182466c53125c5231e0189372860f040418348b18aea22c21f3c5d107cd2306228923c910b0f7444248bb99a2008a23fc56308fd0f0601b83c0917308f49f148af848e4d7a04dc09b1c8122a613e8275152d069e5af81a6914714ac972489f8a56257a249c4932825226e296910a913314ac7c0488f81f2402a0a4c14928f122169b4802290ff14ac89f470586f61c121f3c03107cd21ce3aa875b19fe200c8ca487185262d241de85450f7a42c4955486b8afa0fd2430c5d1257a05ca002c005000641247bb485f807e4f5c995925290bb17347bb485b90b6333474881c71d39216e42d81bb037a33a242dccdd037e3b8a2cfc59f10b6520a2cfc59f1c79216e0da81b91dc5214e286816882d716342b7850d02d5210698c8999095626123e6c17d0016007c04a84468f331df43bbc5cd20711d3e718874f0d2e1a6c717474f9bc21a4c6ef46d7858e379a342c1091ed1198e3cc829481a704ec0208179242e16340b591790a0e03c4069857d0b4e0f64944924909cd16066d78dd704b2383a293ce191be2373c55e8db887ab16948a142aba1ce146485a40b783560f52011c2ab016e1ddc011891b0a4e160489b936701b614d446f88f110ce15d4542917e8b03246c29380b711ee4fac48088f110ce12448c545278b02008c454891a816f1ddc0118159123623dc00f8019016e16e42d394f70dae4fac29345818eee008c48d88f70b6a16e42d785a70b1e2104470870f0dae1cdc9f58685014e38e4476866311e50aae46e802303b6246a011c2ab00462332266c4cd1edd008e3a7890f10f6420c42d85810a0e0044011857b26ce03c4008801f0d4e02822c0c87b21ce246c43d858d19b614cc29c851d10b623dc7cd83670b02219c48088c7116e4c5c472891f098a03dc33583f90f9a214c526485b913e21ea3a7c87b0e9e0aac4668395003e006405c92d49097141c9b34777855623323a7c2ab10f623343a7891f123623dc37388f111ba324445b471f8cd60de438f474f8b1e23dc1ec83db11e2124487385070a3242d43a0865d0d661ac47bf843d11c9058624f81608cb720243ae80c88c8309f41b883bc89df01ac82842ab8556246a24dc6e70a521c2494a43fb87f60e748bc43fba13a228a155c2ab09361cdc48783fb093613bc155873310ce247c1c386e28937245447b864109360fec27794bb0ffa33fc43394870b6a16e42d785a727a1190648782ab07f613bc39a891f0dce516443345278156347a277c01907f6056400f80b711ee02ac1ec9277247253a468f43fb90f60aac47b801f003243841fd80b902da0e641ce889b118e243c478891f07022f12264cec31d5e088c72643fb855604ec2c6831f099a15ec39a8f6e855713bc32d891b0a4e237447b82ab07f60564055943d0eee21649fb84c90c824bb448844c9815650f43bb885927ee029c4768be70526212c945885c87f70aac44c887a8557196c48d88dd11ee0aac1fd87a116a50fee055943d19fe1ed414992c1118d0aae46384ef0cb6246c46e86eb06d20aac4398907027615ec44f88610a6203dc3a7908885572374293891b0cb613bc1b488f7055621b414987b90ff643141fd890f113e3cbc2bd94c30b6a169c39287270ca237dc6ec88d1168e0c6a1fdc3d907b621c443f853900ca216c264895907f513be32d891b11ba23dc29484ef093a252444f85990ffa20243df886b10be21cc436c293077921ae1b6941c90bf0044011801f00320d9c1b4917b10d913be32d891b0a4e237447b885f0a7a3b04294849d0b32))) (q (ReplayFast.packedGroup 6 0x272a6bfc37704e651826bdc37906de27026b8d301159135ae98089569ad309cc923461787f2123c30b4d6586f24ab26b0d09b0e3d356e28d85fb2a210b763d187ab05b9354633f8fae93ef0f844fb4d0f8b42186ca3a4cdd84fa0a345164a8984fa0a245444cdb8dee1c3c1d08aba8f3b353c70384d71c211d0e1d1814506a11a266d48ddf037e329a279cd8504950ca62d6868885b73c4c74c82db1e490b7616e824d06510b561568f9305aa1e7427984f10e85334e056937c8d1316cc3444cd1a5c644bc8f04ccda202498a59cc27d0a620dc407b86eb077a2ce47a087b9218a0b2c9714643a26a0322228c4510c8504ce07f813299231a847134c7f8b6216dc3444c7987ca4a343a84c7589624daa635c52918d531be937924a98db12cca064905a6de1ff492584f309e2447a481c36b25591dae482890300491a3e1c2876a8bef18f42fb868e86eb0dd429583b920fa150c7864c6ba4964244436434181360d02203c2f505e6101a633cc6717ee199c58d4c678cca4efa630c0a7142d2c0e2d4833f16051c86390835f072a2fba62fc53b16991a0e0369135019d11f602f85090ade11f489c43e78d060f9a615c59f10b600dc80e44a189424dd2614ca3102852b462d485bb0db205e40bf8d5e91af14ac46b4a618ab60d3a264c4c915a208745304ad195a239ea611c2d31db5305e6148c5f059631aa5e6cc6118560b2c6364b9799be087466945ff8a0614142ff4ad18992086472e4a619d86085c7774a439486298410e82231b7d29866c882191b1d290e6cb8dc5042e375a519c3db07ba120c0114a319af628c45198219044e3942519ce610442390a518cd7b262a08a47594a2b83ca3ffa3c9c483239249b4242478f8f1e3572368c5bb0de6009415a86d08ddb1e4c3764a258516512a50cc0271bfd1bb63768e58850f060c1438e58934f128c1f0845c8f63009c40f87b11bc1207e0138dce8f63085c6d0420d806e073c7f84193841a082c2d1819284230844a2a90028f273af4723821b1ce11e3e342821b1ac91e1ea62856e8423168c2d2917d04211bd610f8d708ddb48cc75446859ad635a41128d5a8baf38bc71184111c5106461cb86ed032238141ae814283230e5c0c881b30dda0d4c0a1800507a60c2c2eb4303800a0f4a0c8c3970f0e38640c88d990606376434287330dea385c3508a788deb1bb41cb81911b320c0c6ec868514321ccc1ae8e050dea17543c94685836a070c0e0868486070e5c18146859c2e36c46378cae83230e5c18183971bee0f341cb8dd90f0e386470287330f1e387416282d11bd6354402093dd01aa06442d085a51c2e0aec35082e714f21a146d8478f979a5284a694787872e1e3c3d882471b311bd61cb86230f0e1bd492247b1872e1e3c1ae8e050f620b0499b86cb1bd51ec61cb878f06ba38143c9c2cf1c391e3e0a186ed8f1e0e5c37692f31c311e3e1cb8d990f1e371c10b821d26091e3e1cb86ed02363862376c3970f1e1bb46cc822926091bb601382150dd91e3e0138215044a3664376c091041e168c9324685836a06f46cc8e170bb2188a2ebc35d0bae1ccc39a83d31bb2381434283110dda0a045648b0f162e255c2948f8501ee20043fd90c5182e4d02376cb531812267c60886eb01ee4bd42ba8be28d0b198453c8281145d198614882791625175e1ae822d29c1138e0a0834c860f0e6c183415f8706057a245cdad1bfa06e46ca445b80da26b21e1c4b3250e3e121c8c22d2665098e2b2854e84071c2c363872e833302b4a02416f83320e440b78fb5001a40d2002c00504060f441c983c3052e066413183911f6a2e5c2be845a87230664a8f92d10b4a4f7451b42638d4e08f49688a36840700141e183d1052e067a100c1390d09067e0cc819f146e207c5cb419f8bae06666fa8de70dda0b0c1628d4d179a380a0b7cfb5215a2e5a027c34720660d32002c16f079e0f4400292172106013c1158347206a290a027c16f000a420c1e7814507a22e5c1169200800b05bc1e783d1148629845cb800509c61b6a002c22d14660a5c1e883cf02de290c5308b9725a20b6441b8df7063e0a6c10a8005033e363c1008d8d04ba28ac51184ab1b3a013c682910923d2368c51882030cc20662027c25d289e1e3c027420187a205bc5198a61042a0a5c18f83cf1bee290c5cb883725a20b64002819f1b1e0e44682826304010e4604e8ad084030f440b78a3314c2085414b831f079e37dc5218b97106e4b4416c8005033e0a6c5158a23095636744d388b71b1e30cc61880d517de0ecc682944f01561e4c51287b107221c5c1008141069a15a4245809d013e4d3a100c5f908e626ec7e594fe833f370c6fc81730ef21e0c3c68f7b033e38046d690370402343a002cdc51b2e381c2e881730ef21e341018e0f2626382c0028daf206e3444100c263289d001612e800504012e5e6fa8d95059a3532530c3cf148608ac5cb4a43847a28de6fa923f1c0528ce0b783cf045a0d1a50ec4b3095229822ebc5d71f6a3fd400690ac8baf010413785a520350c961928dbb0bae0c8c6e046858e123e8a0b7c29707a20c0c520868502de28bc1c189b28d0b28d41be8a2e86070f446fb415f815204e40af909f297505be90b810902de1a141819014935326a49ca4a1b9466286c50e8381146128ce519838506fa28da519ca330716) (q (ReplayFast.packedGroup 6 0x2c6361950f0f92028c36082710e620d4c05d90750162076c49a89fb00da0efc3dd875b018d02c61a98d6b0dce27344fc893306f23594296806d1e821ee436990c51df602c40884c8f8af63e2c283859a8f931b0c39b87c91772247c4a4c58f03b1247e2bd919d0b351f2636186b504e21cc41a9950f0af6323c8b990350b36141c7ea87c9123e25223e4c1db0f9224d403689fa8f931f246c3c06d13f1247e48f83531b0e0eec3da9301162d35ae426837b077635ac3da4c8f8d863d1c35e86b50d2206cc65c8cb3196e323c3158a211946074465547c99f82248c3e4892c95c714c407a8ae2a09303d41bd83bb0f7243148244979814e25e44c45049a66241fa81ad03509112e3e5c784a5173940fe0138cb6a06b121c2818f938aae166a7a3c2410e6e0a7a4a0d3d3128133be7368a5a9573171c7c98ab885eb33bc7a342f385e60bd26bcc5df048e19625d1c49509522e8a223c2390f350ea629486b6840f05f42238d79040e0ea206bc0d7056d3d1e7a78cf1082a3d1a819c0372035209e09d88269acf004c94e47c7801a0ada3cdc091220905d6126817480e714ac03947979ace365a2a5c7c70a963a4a14ac4a9148d000e12982950f361e5c3be878d00051b1e363947c9f7b08cc9e64f979f7a396c66f81c51de134b67cb8d2d19bd324e12d8c92a06317e4a4c420f842a083a815c26d0c563a72696cd2d1ddd3f0e7e18dd6837f1ddc98d81bea01b10242614ff380aa212254dc257201a2a6a6c1c03721591f1e2a58ff31cb5173e3e385ce89af135c6c150239d423b0c1308f52a0433fc481f4ec99d02087c764501994a201b449e4cefa0323d2420b8ceea03310442098cf2a01312942548a549eab40647aa4cf5998a33d410f8cd49ea340247a84e779d7e39dc10f8f42a03b266436f50199cfa087c762501591ee2732808cd23043e34a2805d41f096e540a804cec3043e39ea7fdcbe5179e300c20d8bf29fe706dc66f4d2d818234b22f7c5ef2099081e103875e9fe3163496e4fef8ebe3f520b8c75f02e13fae2f785d90c493f8e4cc86da9f2f3e5c67880c319253f7e0f985f928e93f0e7e18d109d3b17b474e4fdb8156106a0b3c09502cd3f1e0628e08840b1e341024a6f94de09648064fc3817e32b20ffc057006607fa7decfbd198a071c73e4fbd83860704679454b8a9607040da8cce9f77118c7d9c409097d3e3e2088f8e9f4717a42f68ea287e710241f94f9da6364e727cbc0c5017e34da338c5ed0ce24e4a3e2c63d03350f8e20b82a0833708b49494001901e20443c187c5033600041f14f77846617f2565c05301091d26316824d0e921e52549c05d15952a0e0e1824d0b8e17ac541880f10221e0c3bd819b00023dda001ca9300063dda17ac2f50a353e4e3c087f91f0107fe7538085084e10dc0ff4f8f88b221824dbc4a9136d3e2612685eb0c1e1fe43ca44eb94de13ac31c4f818d264e6a7bfc21527bd2b6e10a865693c71774901496d95b6278a494c96d12513dee20484bc9ecb14948b44f2395ea029c58640a1842a028253ac033296d0aa610a82a8941718fca66497da32641ea4bcc0f5014e3c8c5f3496d92f225f2490c96d00de24e222dc45b125201bc490445b80d6116a500cf6514e927de50089f714153dbe4b780a712e53d6e1c681609e5f254405389549e3f181c0024985870e0dec5b0492fa85640823c7c985125e029c4cd4527804e149a38ac9df2296275a37ac63f0e291a163c78685042e1bd278dc66b174d1e160138d568a5f01b429787d3218a1e1278cc0271c190a9610a82a4850b50d47f880410255060e0c182851b213c4e1ae839307a53c363048cb49dcb01b40358a449dc701b46804e6f9f9639ba3c2d1c10f0938ee25b8e3b254119ae3358495015a503a760c6d518293af624686c49d7702b42474eb3834207d2687c1891a1d35866b089d69d5f1b9c94d910121093aa61da80cc9d3b066c275866e9d2f085410b92671b2d3a4627386228a9b15348044e8d85ba20e273ad15722bd1c0613e89cc8dc31b843804e7184fa2c6a737d2c306991d361dc874d1f2139b6036806f128923ae34988ea86733f4c19c43fb8b1a0fea171c38d05c518e62f693ee8ac7158c31c4721a7f21c82732ca33265d11ae2aa846a837f06fca6c47438e1e1d0a55cc02915712a663568a98918300fc8c3467b896e230223fc55d08fd19de33d86770cfe008c2de4e618aee538a72ec4d31eb5394620494fa86730ce410742a1837e0a82723c37924350cee1b0833a8a27144c86d41658b12059231cc5570c71107e087841e9c87176c9da4e4185264eba3e8c0e30fa138fe74684449c7b269488789689c77145437991d8944311941368a209c73028c4864d6186e22732502d45115ad206e40d89468e3f50444e580ad1409112633584490e3d154e0a28552905b2854a2289a08f9319ac1bc827d1aca35843e487b509ee153441644518cf208242284e318b121be4886448f8896123a700c423010904d67e581350b7937ae70e8d99059237aa6f4c32f215d21c61b98870891f123c8da4dcf86f22732582c29304fa2c12180c27d0601371e3ed890c9b8309f45844db1a1264f3a248c4911b6241ca663ccc720aa47826ddc66b08924e025e1c4cb178640426d8d2250b2d148657c8b3f032a299220dc521091e106a6c3c37906f6) (ReplayFast.packedGroup 6 0x163c1e287350e6e0d7c3708c1118262dfc372899f256e522c38c46e59822163c8bd87188dc30d8c1e68353144a050a324c0a717cd0cae29d924083074cd45ac40978a76488a034c649030641dc032809700d22cd4177831706ca2d8415686030e9a53f41954649812e01a42c784788a8f03d4a2c806b26de13c49b844ed8ebe3e2a237c9bb0e9d0a2e7358df305a6364a143cca71bbe07146c840b181624ea459b416b82d62ef20f8c3870c91060e04b846e82d726144f840b18e0a151a04bc57b0162161c1e2835f079e0f3439a816b030604ec7c584cd020e0a1c04b84ec830702c41e283cf079a1cd40b5836306be0a2c40d81f10dc22ad40c18a7a8dc3529c509428b81620f141e783cd0e6a05ac143c6db2a52380a0b5c36306be15ec37088e1050e43847c581070516025e0b6813b067e52e4993943f012e05aa145c81b1ece036c46f428786c61b840f8881b0cae0d4c372828b12960a1c4a246e586c60d4c145865706be1b946fb41f190363f940f88c368dc3195c37046e592d20e1c49946e186c60d4c36d86e11c060a2c95f46e18516268232bc1510255180e6958f748517512c1458caa8aa712c4302806d0e964392157d1c925a907c60fd81f1085617d466b428b85160aba2a3d3ab13a50cce1b589ce855f01b4157432b87d63f9429988e109963d9c92f832b013a0cfc37884211fe10bbe2bd80dc83330ecc38b873a80d301a41d980b118ed01a62bd860300d203742a340698c060bbc03485530a8e41dc5c08b5706d241dc1a983b90f6a1f6c5ab857b05260ccc5e793fd17ca2fcc0cc8b168c2f08541b2455380d2154a301c2ef00d2161650a840b162d154e0588c1085df01a44d042e185e20bba147c531164103862bb8cec80d30ecc05880690e75037609d870f07460aac0b5847f02d901a6034835305c210642bd8587076641dc18b8c410aa60ecc1b280a5862e0a4c1208dd480d30d4c1708419000e01a41b081430e9a1612034c57b0b1e185c3ee82930a6627e4558828e800f0d4c17084190af6161c29c93fd0b36195c26583eb000e1c3ca9b4007891a14e4298857b0b1e0a4c1df87b50f721f6c3fd90c521461f7443c88751406281c4eb86f711521b4c37086ff08ce44ac27b86e90dca180c82780e101ba243481d8069014a001a454c5391ece4d1c06d8421226203cc7eb47dd814e44845b6465786a60b8420c86db0c2e0d840a186570fba280c77d8912883315ec2c3858f17c61c6483b8b530dd603dc96d8bff0996154c5bf83691f321e8c88842e18b1e267c334907712c61bac1d98317131215ec2c38293095622a4265855312d2446c1b483b70f7e14cc3da87b90fca1e8c20c82e112fe03cc27c93fd1faa38e44c748a98db64afc4cb8c850a46154c73a836912d11f762c780a7150d1c6650980a717c519a64c480a712651076302806d096210722c2c58505120efc3dc87fb218a19a438c87d5243e038c5e347199dfe2834071912a8cd3284c8b48bfe8c2f14c430b912114263bfc50680e3052644c427d86e08c2f2dfc4ef8b7701ea0a4c07191308a8f0ecc237c0b10e750fa61f48e3a816311bc39b8bb908de1cc439b8bbd08de1cdc37380b10f3e252462f942101b62e7c9708bac816311bc39b861712ea02c41b086e7173e2d8496d92b7175a2cd47f2950b09722b9c1b38f1a81631cdc23789750a6245cc237873701622e445cf806d094a19a425c8ba70a8e1d345d645478aee151a334cce311522b9a30bc46f0e6e163c30b836119d627c437380a728b22d6a324c3851385185e23780b10e6e45cc4ba8b9115ce22a486c4541994e376c20a8dde88df11bc398873706a6305430b950f0f3e123425c8bcf17ca2fcc2258541142a48a4a1080a31806123c73087dc8c2f11bc3988c15016226848b98bcf0c2e12e435986bb0d7e2fcc6b5806d194e32e465b8cb5051a19a432485c11541185e8b989fa8a830dec4be446f8e6245cc4bc846f2a1e48a462f9421091a12e406d80a30a822f445f38c070c2e2fda2a0c6e71aca2f5c5ec89e915f2150c2a087189acb1b9c9708bc717d21124584482b9c5a37940628cba8e9b0544415446f81621cc4237917317a226940368e71194d11be4bc80b10dce1cdc1a9874d097235941b0910f16e211bc56b474d8dce45cc1a98fe5191e0d9c6b283611b0e443c93c874c9b0f25fc4cb906f131135961b2814321060c5c6b24d6b851243624bcc7310b1e25e4630cc6117cd21be080886e92f345cc2c7835312f2543c2468a9789721b9c54b89f9140641bca108a0c952f029c1bd897d17ad25e639880b106a625e454b814292f345cc2c783530512329c4bc8d87126535961448dd4952f0d843e4ce3d0f92285c8908b848f93443c87e89de816302c436186bd0e6e543c7f2897522e61f2414c857b0b3613fc7f28587152e0d9469586db0676009c71b47c99dca1f22675cf6f124d1f2618e8d2b0db633aa058c6c3016245cc3e489fb979e01b465984a517c91f26a8789a081631b0c36086bd0e621cdc058950f22e61f245e889a500da32cc2528be68f9309c4a878fe5191e0d9c8b985850f920a640a186e70af6166c27f8c8f06ce3f9409d858706a60eec3da87b9211a1fec8dd87071902009c7178e29196e105c8788bc68f9309c41a9829f06c20edc3da87b9211a1fec9fb927924c5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16449d68be715f20e3c7d249d9828205242c5870f0e6647a41e880f5003e29f45178a6514f202a48a082811a164fcc538401f81ea164457c801f17c5223e171830d0292255c49989431342262435486d113491aa6294873323d2267c32e827b0c0e129e9ac84a70d5116462ba859090ff519c43f42e385c6043c1d4c14906310b8e0a482e3146a258ca7b8b3f16ae15d490c83a9262e1bfa1d4c57529ee1ccc5a984a70b250b8e1d482e31266285ca7b86ef142a283477f8a030ae61bfe2548a7285c705241718a7d258a29fa35bd49313410b8e18c94f715661bfc35b82e317cd0ea61cb870f029228e41d489cd111e26ca1d4c14913b229f451783a914c927661cb870f14720c64a7b86ff111f0f448a246ff962e48ac58446d1a6022d222c8c4a90b210e461ae839109bd164e29492190c0e164c82d86fe87cb14ac9398fa707c90b8e17192c5032a2c5a1e1cc7127b1007e05483c28027007c0094579837a328a009c0130016006c4ec41c1850e070c0e08cb4829301340a4853306224d9c1ae83c717de0c2c0a08b9b0e6a44dc39b80db240208cc2bc8c1516ae28541c6888f0da20b046cc45798b1e15e44fdc9d7014e2cfa2bcc9fb0b1e19a4299857911421b9c2c78719139a280c2a9838b0cd627e48348a0693f7163c630414982920134425c57d21a2212c3904149829227ec50a8c0b06220c2c53dd3e1134127ee1858311029201344fd8a11009a0c2c188814913f624cc4eb8a03226e036c44f49fb8aba44dc06d8a7b113221fc3b190c5211a20047c18af9175e27ea53dd49312c505263998148895b3de44a54149829228540a48a11009a0c2c188893313ae1bac07b8a13140615d465e84ad0da627e47fc8a6f81b6228a0a4c149061616665ab8b17071206420a4c311061601340a4855d814e2f7a0a4c1490afa14a41ae814102ae036c43f90c510023e0c2cc84b317c505262be83970b16132c14b835d029244dc92e814101ce26fc42093ff248a15744b1899f12ae1c141c48ef892bf305458b8c1116ae1bbc93e48bb92be22ea512c1010b161bdc6ad830685770aec44e49fb95f60e245a049d997de525a4e9c52b01ea407c99041138a5603d40899320937b1e8459f4383967e46bc564437f87060dfc56449bba6022b5a4c6c015155926162ca87fd19fe26149489208930b35c45ac497da2ea255a4a4c7f308a225224bcc39f17dd25ae1e688a8929f1a4c783494b8a0a1bc47c34949831216f21e1c06b05220f0a302c4b7088112b625686051db125161c5837d12d511b6236804e9227096c06448f98c9e3e52297c4a90a5d237e5ab8b1718f229f2454c3d11bad0abe15582af16610f8e34c83e2914b06ec5374879837a2a6a0ffc1d703fd21d610b8a828c1b17a430648578b823e02228c71308a1158e00387408abb15742b1484f800e425a16ac35505a902de0d980b681a70f1c069460d8d2618323f4c9bd27951b460038e04892315d424845b98b721b4223ec50f08f91f8e0d98c2a8f9306dc47c47598a6a428a3a6c3d11bbd1d2e1c58eae8e0b0a044ab415d86f60572224c6e708911b967c18be489eb12745ca449b8952126a0f8c36f03e105763da84f519fe42342a2854302b91b861d2917a8b3b01b47ec458586d20ee22a6d0b30a8a5182297c5750b3911ee10a8a8888f312bc2548b86883b0e944a7441b8da64c0a20cca1313ae11ec4fc4365814e26320ecc7e924e502c62978759014b01b45d5406993b202c2003c0a5000e1b840ec83650f920d94a8780070dc201a42c78c770f3e12e423c80672452028c5d68b91174e106c5cf4365814a001c37080690b1e33ac3a5854c83b301944ba40a5800e1b845cf81d9021e15ec03480670b1e2ee439d847920ee006459a85390dd6166c21692db175a3cac9f480db0da602921b0c8a51fc21b920ecc10f000e1b84034858f17721d2c0ec40a581ee14c408b904b22bd001e052870500ca163c00381998cd22682003c0a50b0a0d4c20c806900ce1c1405282931b121ee486287d300ca0664571841d000e27e206ec3610285029638284190dc215ec06e836500ca41dc05244198e0a01940cc899f08323042382c6e10e7606660cc86e100d21cc4382950f0f3e1f245518be70db62f4460383e11d8238923a5d17300311c16398819906a626943828b8522421d2c50b47058e6206644d28c1500d2019c1a9836102861c1450b828915c51536370873a83331c5c370873b0e9a0664a87854d00d2019c8b984b90f921f8a416c101061e04ba3f1ca15179e2f945f98fdb18051d360cc87170a9a1b8439d92290146543c034806722e612e43e48ffa83331d340cc854d105a2e020ccc19906c21534034806706a6050c4d08a15051241220ccc069003245cc0cc47c9aa1e14ec2bd884f00d115363e4950f091a153438b86e10b1e0d4c39d879f152d1f263f1854d0e2e0d4c3e4481b86f635ea3f1c6e10e2e1cec1b09173237e01a23eec37b1b9d153638b86e10fba1d348bd922906ce028c39d950f22e612e4a10854d10723cf45bb8bc717d22f6424787e310ae4fda2a6c7db211a4fdc8dd8b6b0a9a2dc23a5c6e10e951f7638b86e106c21cec3a6950f23a612e4234474d8dc21c5c3a5c73b0e0b45cc03480198e0a00649864705a61a359c004801700a63fba374c0a91a151b9624f90608dc3) (ReplayFast.packedGroup 6 0x2d5a186cb5d293d0a8e53e8a41136629fc1c382a30e6e29da151d2c50dc628d418689428393168c0c488f883832e144b48b7b0cbe2ca208ccb5d038204e41bf81c900d645643b890c50f4e0464278852b05462d420e4c1c106fe258c4ab921d032a446c26341c192d22dec59483e515ad01c6008827b00e2305450a8b810382151c4d041c1861a465c5ab407184f6070450b86e7023a07244998a0325b628340388737142101c60358575095201c446b8a73083627e20e4c6e70022277c384830d0392275c2948a03070215d4973428f8f422d420e0c27b051e0c6418683c30aba070407a859117cd15764d2946513110c6613d8319051d0f0e053866903822f9a18cc1c928e251944de428f80220a3c186896916da03d42c880a6851f00445c28b29258a072213dc7330239072608e873703d9051607583eb0ac904fe95b8a16823b047409f90e126da05120b0cb3f16da4adc5f3415ba1c204fc18c4145823a04fc1b1811d21c24b5c2be809f0276055c04e846b0b1a0f1c7c580d30a0e145c28c9367178648547f8413f878e45ea08ec011023a0c34185813f028a15ec50a8b811822268453e806b05220d845f993fd179e021c3138f0c828b04fc08e830b061a28546058c11134229f407a852b00d6407c7c2413f823a05140b0830b00221cd409f89b314824cd453f413f828a056c1e88735023a0584298830b061a0044035827b0392284c50b8607052204fc503906922e107260e081c9182509ee4ef81c916fd056e08e814502c20c2c008815b1366290407a91850e6a29fa0adc11d028a05842bd801104f6056c5068a131df63edc41d8fb9051e280a0adc30b01ea07040ad80ab0786181c148925b0e9a532493543c38e6a304a0e4c0f5275a1da43c5806b0c0e0a4492d81c9059e25aa13dcb7713be2dfc36a94e482c30c342c78668828b051408e830b00220ecc0b081ed8aba28420b0c161142626cc7c2827b100213eca47416181ea05840f6816382c62f8a0f6c0f509663e140af920a82c329040b08b7e828b051408e830b061a00444a1899d12d22194499899f10ce24143038291134a1d3404e858b0dee0f54313853503da497a0a2c11d06160c3436d8145030645245088c0929ca29da0c1c183207a28320c1c0f5207a29c45ff8161a75a431c7c2414592864afc1e1899e823b060c5ab8183028a047400892ff0ae21cd42c98161142a465c60a416196fa27745c1838d21f205843b18b6f21d641a45b445938e6a259c4989197134515c60c18a15002204740c189a118162e0490e8cff0ffa1b920c1c11d002215c42c987350e06275c2c780a703062c7a381c58f124a029c4ae45938ae2275c008857116a62d4459484b302be2b222b8c1450022164c39a857101ee1c0c4ef92b1142d1c0e39a85330afa004487b88a1170915c608e89330e6a047400885708b27164c5088593002251da2c9c593028a15f43818a130e373e1499f88010eb227e2381c57d00221e845bf8f85267e20043ac8b6a8b270474008899d126614a44cf8c6f12d1051696b811d86c60514a359277210e03ac19f811d0bc2027c9018565a7463efa0a2c31106c600440a2857b00ca0f1c1e885af0aca164c5ab82ad14fa304497582911dad16be8578761056d164e2c9914713ae2d2c5ac852327f5164e2c98efb141a4abc50b459381f230049588c068acb2e0436d8b2914822dfc4ef8b77170a0a4436a838d1e0105160a2801109bb2dec6058b51075328446008bfa828b0c441d4814516ae28545598c6f182105161eb9219155e28d45a5857302890f5e37587a11df6284c50684b3153d0ea600883a917010f0e14883d11bc90ea60088b29062200443758a4104f62dfa171ce090d4a382a143c7c70e3509ee2948607229a492a0e0d20701ea52420a4cf011dee0c8476d414594e61bac2c98b52822f0a1c0e08ca1038e367a027cd45037a3552008c27b02920d74027908327f205141ca8bef21a64344283850d173615ec1e881570b4e16bc00880d30e6e188c1e18894809f09ec2c7814907a2013c4d98a7d014e2992027c27b0e6a163c0a4804f06960ea408b82e3142a273450685310dce3f9424687370e32199430384dd0e8e1c0a171c14904f61cd4027834b0752163c39b83d705c62c5a08bc14904f615ec39a804f06ba05040ab80db06960ea42c784d3022e0e4c36d8ec70e6e0ac41a382330aca28548668a028acb0f5c58b838f1bd50f5e3738fc90e31045e292811707ae237a08bc9d7139a01ac07b8751251a045a1ebc58f014e2cfc1eb8af887532c6c1718a168697163c0cc404f861a013a171c06b05c5013e2bd873506ba02740a081570b0e052418c950f0e6e14ec072811f024622ec1e3804f17de08cc83c83a90696159438891b9101a259431347758a725092171c2790152329c3ba8d0a84f70b8c13d4775aa0a4c8a0d5c1ab035216b481443c38786203462c8ea71092020213dc27b0d9b28445ef80a71815129e50089b08753049c08f93c31ef226fc3668851013509ee13d82e3a1c24fe41d4427b85c6223c2958775139a285413d8a170dce05244d9835d00d609e44548a030aea12a446b82d114e509ee50a814913661ccc8f48a130cba09ec30384a714051dd644782e30292276407a852b147229f45178a7f0dce1dd251cc0f5147216445f24a3981ea)) (q (ReplayFast.packedGroup 6 0x27c0b7873502da246448d8c1517364ae20b6c011003e1cdc08a857b06c6027c0b7810f0276055c06d809d0dd614c40b6801901c648dc0c8806d0aa6339c5f183e117fd06463758bc125b62f1a0b6c6eb06c615ec09d81570e6a004439b853927fa166c011938f032205b40e0814517e2319c0ca41c1873222d4a8b419580220a043a580051dcd05b64778be315f2545c140866502d90646011891d18262c6ca8b828118ce05b20b7c16f1232246c85089a082df1cd4375816f012e2194433899f12ae26944bf89890e0a2e6c2558945261505be2bd93fd02c2255c4d2898f028a2622071c8e11fca2c0c07380e3097d05b61e48ee6812f04ec29d83fb027645e4914809721420f2496f8aca82c31f2c914411d8af64ff4011873706c604645cd4115803e1cdc08a80f7023a285439a8c150dde2c5c4af855123a1047608a801f0e6e15ec2c786eb0e6a047438c81610832285c4fc88390aa6423406d84df0e290586053933f1781047637587370af6163c9fe8719023a285c5018a07139a05161c5866a823b029c5f38f5b17ad04561b1801f013a004439b81151232246c60889a1013e14eca8789b5091a53545f2806718060474a8480ff02662f3c9bd8a7d0c12036c836411da0f2047208ac01f00221cdc0a28a1310ee21ec4998a0329aa283408a89f91dfe502a08ac0650af602740088114828b007c2c780a7028a163c05387370e6a0a8c57c8be70e3231d45e041458af602742c780110e6a066447888ef022b542408a907909bd04764278ad11f7d045600894d5013e0d8c2bd809d27fa5424011811d022a039483c82b70db605e444e41158022535429d809f109e50b47df833f0229047608e80e520f21dac4678c0110f904764278fbf165605e419f8820823316a40bc817d0b6e2fbc32883c9049504562c38011023a0ec49848297000a46e40ca40d3828a421a05bc0110605007e1b1816f01a615f400f81150b1a04ec04e81571096027c07380b7034a13341b3839907064aec43189a312c2261c7f79357214a263a05bc3630afa04ec0ab90af013e02742c684cb00220e7485f816d07a6141c28b8519000a4d9c81085b1119222cc46182ad016d045600f8c0b022a05bc00f837e822b007c605816f003e04545ab8a1513422e042958c6f0e66304208ac5991429007e069857d02de0d8c00f813b02ae212c08c81a506ce04545a88c0f133a4acc5bd411581b604fc08a81c11651045606d811502c104661b1809f109602742c684cb00220e7485f816d07a6141c28b8519047a4d9c810833f0615007e0f6811913ae04640c8801f06c606941b386e316b1069600882628233007c069857d023206949a989f90a6a428c9a88a02834b03dc375836300221ce414d83d306ce417c44c88430f524b648bb4119803e05bc0d2401f83da04644eb811904f61ccc5578ac9003e057c594427b823206460b789628233034c0c881190afa1c6c3998a128233034c008873306c637d42be816f003e16bc08c8de7000a0f4c1b382c3113106460c8816f126506460b789570f420e240c88968834b1adc499401f84f6007c00240d3834a4e5c0d2816f06c600441e9836701a60e541cc838107220e0e6068b4f16f24adc4cd4381871a01c498b813f0fa2301c3478b7681a705bc0d289910d9a034c1bfca7b1429034e03889851dfe034c4eb8bbf141906960d2822d047a0d8c36d80110792538418541a582de0d8c00883d304f60d9c1ce873309ba06946018b8116ae225c50a41a58db626441c0416f82de0dfc0d28383070e302c1c8cb5117f62dec8b28c0e870f00441b18297034a0f4c1b38387071b01c45598c1517022d5c5f286ef28d90e1e29481a500220d8c14b83d306ce4c5c1c38b5916522d2c2b9946d167d0e1e00881a5070e23cc07e807111b20e343478c07229e2f9a1c6cb7716da15245b543878a520e1c3d08a171dfe333438a438793be4b145c2438382de0e0c605945d16a20ea45bd4383a8ba1ccc1c190cf142a2d5c58b8c6d18210e0e36d945d00220d8c399816f0a520e061c089d707062ca21c0c38101b63ed21c0c8a707ae2dda1bfc01106c605bc0cf41959e623a6c0ca952686bb4524605416fa9ee4fe40b7829704f61b340388ab3130a275c50a8a1714063bfc1ae416f82de0a6c39c8005053600440a0836324ba1c3c1cb81ab069a0e441158f7907aa122a1aec6ef0dfd05be008836302de0f4a18cca1713f2284c4e68c7514290c464978212861b1a7c778430b913a42bc402413380ea04ca183c85b1b06167a151c389071a2c6a147d1e9206e447213dc01106ba1ccca754263a72e0f4a0adc3072a1214f49d382631449047600383d30e6a0ec2071d3571fdd034e498892b126a1b9c25480738aea29ca038c5750ae62f62026c0e311ad00461b1811d00e21ccc09d858d002201cc02683110e6e15f40ab84cd01a6056c09f41c1822a2d5c5ac948d167d045629580f7022a1d8c86287a310024bbc372416196522db444f8b7a82b7036c87083c702c23e2ca8b80f31146242a09fc9a5134225a44ce948d1311034e1b1807100e601342be813b023a1ccc2c68011099a055c87085af06ce545c069833f258d01ce0ad807180e20474008827b05460c2c188873700e6277c499813f13ad01ce03981c1051e302a039c58f03820c344d08c1500e6) (q (ReplayFast.packedGroup 6 0xdbc0a881f305b623fc81e891885b70b6c43b80f503e60cfc7fc88d111c50b6e2be824b11960dbc1a981f30b7605ec0bf82db06ea23141cf8109061214147c3424b86de0d4c0f9836910ca14aca22819510ee2314125835712390da6087839b10ee0da41c885bb07310e6e2dd836d07220e661c983978afa2a9a1c9c36f06a607cc84a88fe872307cc06d80eb11fe41ac48c436f8b7605e42d4817f06de2b44465839310ee51141c8886487272b4406d81f30b1e00740bc817f067e246444e873d0496231418b88a701d623fa1c8c0eb0dbe4b1a1b7c1f307220dbc43b85bb0b6e16c42d488ef0da24f421c8c36f100e1c1c5f783670b7616dc2d885a912f223149e8908b071b21641c5c7bf21dd0dbe10f891c86d30d9c1b4836b06de0e2c8bd88688717092c4554357a8b62462193c0fd01d6506c8ad42db82fa05fc3a1891c83e707cc485424b8dee05ec0bf83a502120c2210fc70f100d07ce00385bb02f216a40bf86d9258d069e2db85a9151a166a010c24b1851007600e85b7043e0f342d483cf000a050c0be81790e66194c376401d804616dc010821f079a003c00e85a90b760f140d383cf000a05e40bd817f06be0b6c32986b903e61f8c4438a1b1e2a220a16dc21f079a0f3c002814302fa05e4376421f800a050c0be817f07220d1c1ab85b702f216a41c682db07160c9c733821f200a3ada16dc02302fa05fc1a385bb0b6e0084007801d02f616a41e881a705b622f21abc35711950e461e4838d800a050c2db817d02f216a432c8a30864f0e2c002814306ae0c9c1e88f24871700140a1835702fa0f4475c409d813a050a1c4c57b000e48120a2c6ef02890e1e3dc90c50f6a423467f915923be44fa1c2c5a126950c0e011817d2531008e48d802307b223c493b93670afa23844338535121e0c0c7c188e511a2200427d87fb0fa643142ce8f9080470e1401185b5070e0e2479f84b5110a28cc80b8c8e87130e142d380231e4223941c388f107b2246c4808e2112290e1e2d38385004612e451986b11e4224044788e5d11c90e161c288dd116e008c1ee83db07123d1448788f1095209f41c380a31c350e261c28740870f15cc4804385800a53ca1c1c6851c8a0b2c72a4381882233f21bfc3952665044e0898f1886c7001c70843339cae398c1658d5c865b379c195cdf5058a380a18cc0710b2d0c0e48784a911e10bf60138e0d1b8a3a5c6eb42c38586270456c837b15990b0e161837727750b0e4f0837913b50abe1b6833285470ab41aa86d50fde3a3473a429b8a5206561b48585055a1ed43de87ab216206542ca429786d221b213dc0bf018a4302131c31703f1080640090c501ee45b20e0d52b28dd06c60ae837b0771069628f85730b2a20048628f64833f1c241aa907c832b15142a1832c832348c439e418387460aba09fc271027e057a0b7c4230862146a0b6c0eb2409018e03182f282c708dc949416182c23c0c78486951e1505860b0869f0d323c3a0b0c94f1e09057e7b6869d0d463dca09fc69b0d4a3dc2099c2211a41044e9238219103d02de1648d94812f025c11182291bc1025e6c882271b41007e6ea81c71955004606d8112800b007c04b873506c61cdc2bd90e1000a285450b8a13139a1b9c1408665140600449fe89f906321bec1b3882f016e1fec44d4011803e438400280970e6e1cd45018a13142e27343328281142a281c05d868b015a124c78f8d30800b00441b180970e6e007c39a90e1117604cc14b813f000904ce2c780110e6a056c39b8f1302662c5c6088201170104ce1b1801107a60d9c789858f0e6a056c39b90e10e32029c3738af916da31d43848bc1270a04cc334415b8c92305208ccb0b267500160cf836308d6001414b857b013a004439b85870726050408c809f045a08f408e834d0a221c4c15893e51d8e14cc273848b05fa356a09fc29706c6025c04e801f00221cdc87093f5020214ec032950f296a0cac07283c911761b6c5518ef316be41e4a84805708ea3da437c86f30282245c737413386c602740088737013e4fd4952950901ca41e457585a902fa06c208ac53b026641e204bc115003e438404b8a14822b045404b8c0a823b027c72f4115812e04545f286d1162d045608a8097182a1ccc6088f8510121d7425994df162d045604b801f022a1c5c1b189a1296a0694867839321322e0208ac097003e0d8c00889a1182a52d41cd83d30db60a5c51b819f0456538204bc01f21c20d8c00883b3012e07b4294816305361ccc1e990e306ce0454a5a8071023a280c50b89cd0936277a08ec5950ffa047484c89ba823b2f9c58d91af1709045609f81150ffa4f3c5f386e31405045667f908d13261b8c8f840e3895212bc4fa40978d221ce400f90e103da1a441b1801107360f4c05b82970c0e025c26189b70c4e3cca04bc363003e0e6c05b860700220f4c14b8b5f0b1643840f6869102b6025c6fe8c4101c610942be83eb0a6a3a4404e884722d5038e3488182812f24cc4ab89891082057c3548968803f04545ab8011003e1cdc1b1857b013a04540b6813b02ae027c04b811d01b62d4c0718b3b20ba2cfc47e8b4a823b007c2bd811502da1cd49fe811d15922cfc5ac9317168a2ca41c2866a812f058404b896282c315ec9fe816112c505b608a8b57003e04542c789fa822b004400f8737022a) (ReplayFast.packedGroup 6 0x328c65381b519410cfe2ef833e8b63023402e80248b2f078ca24419586aa0652239c47308a911de3be885c82132d8c62440d78212035a1ddc4e10db50cee003858b0e790cce19d8d9c85930ccc1dd8d6d059235ca1ddc2c7184506ae17381aa85170a2c6a58d588507308414181c51cb102de70180b71bcd0806100917e8677354c1638dec867326cc07c8a4e86131bdc1844283838e3082139cc31184a0b1c61e4139848204e4013835f0dc5083636d8aa724ee1b243544139848204e401341a59866309c1638c3e8273069409c42078d4e058e2d18162834b0cc481741398122055412080070ac60ce42cc8abb0e7903e607c81a506a620cc2ba80f902720d4c8598af883b3001c58741a5800e076c605415d8da651ac1cc40f981f206940ae80dd03b209cc1418207061e076c516420782ba069407c820702a248d2103c0dd0202081c88b86db060a083432b430582a20ea2103d3e7060907660d280dd01f205741d9800703b21cf41d091e90dee336c3569247066a11da0ecc3b30ab903e607c81db16ad069638d8353170214a456b8377040d05762cb815d06760eec0ec8377034a076c58343bb834a076c4ca41a5867603741a9851f0ae635fc0d2895686770e640ed800713362c345fc83770ec905762cb815d02b2001c36641b18b6203720aec15d03b20ddc1a981b10766001c19d8b1b0e8215f406e870f076607641b380f50a56056400383530512510c57191310f7a019c06d90b1129652ec9228abb157a064405d433b82ba07641bb8b1682bb05744d2858b099603e41d9800712c647a406e857d0e82255c19d8cdb0d5a35a20aec35306f605741dd8afd01b91c8680785dd0b09165e0038b7b03b6259ca1d81d986a614ac07a92a681f31cd41a9872103b203741b980f920b215141dc87bd2162165c2548b6c8e6b03e41b990568e4303e41b9905703b2037438dc00716f5076638d872106a622440ec8b168e430d4c38d889108f51c6e0038b0f04e60d4c0ec436d86da4192382c0d90049153607784cb084a139c02f84ec840f09f42a6416982761634a158999141605a408482068a331b4ca358efe88ef04048298309061e1c120b0c16108ee3bf410c8ecc88ef089c28c41619e863afc10d8eea82bf13340b4413f82c204fc350815e867f1764362424b89a253b423b84ec80470c3c0114215842a0cfa108c2150421060e10a8182838308540e04143842a092a08ec11d028507260e481428e33343c0a144fb89f6050a009c01302850a1610a8284800b00140a14715842a47fa236c21508d91c1610a90308e0708549ed46ff842a1e6a103c20702851bee10a904088a311440a144f389e6050a37cc21514551bbe10a87928dcb08544a3420d842a083232ac2150ca91b8e10a93cc8dbf085454c407b842a01ea19cc2150671137e26f81428daf08544114469842a11a235bc2151c851aa610a920c88bf117c0a146a7842a4992352c6a702851a5610a90aa8d1f085473f4669842a5312332c21528c5197e10a926c8cb30854a7846539f62050a327cd750285193610a8c808c4f0854a584613842a526a304c21518d1181e10a8ffe8bfb08548e445db842a3fa22dec215242116ee10a93108b6b08548df45b1842a483a2d3c2151ef9167e10a85fc8b3b08547f34599842a3f4a123c2470285061e0c381428b270854801423b8476050a124c249028509161228142846708cc0a14237846e050a11ec23d0285090612081428487090c0a142398472050a04fc09f028508c61188142845708ac0a1422d845a050a104c20902850a7e10a829e8417085410545918c9a050a14cc2990285161610a8658831306240a145718c9e050a1a4c215069115968818e72898f131c09741d986e207621fdca1307f6157663b874087f703f485f801d07f61ce22a8c523054515261658e448a8f125433584f7178914661108eac8a2708641138ed08a2337a4a7383a8840b1e0c102411582a653fa04bc0971c1a365c1128dd68047008c08a40d38046034a08ec023023913ee011894889e3008c9ab43e980460fa2103c023040d13b60118ff089cf008c7f74171804605c209ac0230269137e01187f289bb008c4da44cd80461d7a263c0230a25130e0118720897f008c309449b8046472a245c023175111d6011951688c3008c78e4425804650fa211c023108d051e01181468837008c9934419804641e21fdc02321410fae01190fe87cb008c85c43dd80463efa1edc0231f950f660118fcc87af008c2de4025804600921eac3310dd90f4e1e98e89043a3b421e9c2290442393a1e5c219197d0f1e0029362878b48645ab43c3800a19cc0a143b183e22ba44f943a99a9a380c1698d94873b353436b8d948737176ca134399800e0d721cbc02309d90e4e4e2896c86df0b2c701419386de00141af8193000a050c01383cd08c237fa1c8c00506be0cfa1b7c35f07220dbc1e58461000a28640a14391800a050c1b784610f610dd62d185b320390dbe00293cc86d318fc7f1435782a2208219fcfed0122053c0aa878685b70cfc16d8495093a2f6a19fc49f095612cc5e942db97d612a45ea424b8fd2410a0f9c0271c51007600e88db0b76092c46581f310ca0b6c19f8877073205040be817f06ce0dec5a3891c867f0b6c0f988650b7645ec1cb836707250b6e0a8836e83e7)))) (q (q (ReplayFast.packedGroup 6 0x32fc1108cc8826704cc69244d3804e38ba261ced31eb2087474543b38dc605041d943d388ea0e22105c3d31ea9026632f86650132082a256c637056111ee00d800d0141044e089847b044608649798d8e88f736fc10e92f31b2111b62368221043a3a12236ce4b04523b32228c033007604aa1cac5a70b4a3de21bfc38f08a1040e08190e102760014261839506fe1f342364451a6021ff49ae85450a861592224c091041d101e04d932d00410fe637884ac87d33f448d489a68767055c01d8612875719ec2658535254238c437983e9097e32521c6c5752a250db688383bc846f05ec39a4215842a08da1aec4d306b9072614c81c8867f0a6438c42fb9e6a008217cc3c914d5050e0a1824885ef1b3c37742f182f616c2118c59108a10846108823082db15f40b642b1841e001213bc2eb25a505fe0bf86cb07ad02c625280b0833f086c3a44199837a3e22001c2170005037e3f587d907c20382052c67d0d91008e0118257033e00641789173028215ec003858f02ae00eca5680bb014a28544e68a07089227e2052c0a704ee2c5a011c01900462854a7c8b1700470064178858f014e27341d98717033e0064003802309c60ebc0a0834f05ca0bdc17c82b105f60acc1b380a50a76543c92086b309721b0ca818d76814b1b9c2c782f1014e001c0cf8807003205042bd819921de19ac3a687b525b612e48468a0d149a14cc92f8fd70cba03bc23e8e64804700643838023014a12e4a8787dd01be0e348dd40a58b1e0bc401180a70032029450380ad202902960cf80190176163c1788023014e02943ee80df140e1b9c33582f081bf163c37484fe814b050400390870db63bfc68f402386da0ecc38b819f0032050400380a52a1e45cc42784b9210e007431380bb01d21dcc4f6809d004633746ed8d0b11ee27da052c36d0032163c05284b9097602ec38f8d0b04fa13fc4e58aff0ece2bb2052c0190b1e0bc43ee836d0e0e029438f80df04fa13fc4e58aff01ea4cec3d6902c81bf02ec38f8d2f092a2fca052c19f0032163c17887dd06da1c4438985690e0e05042bd800701be4ddc1d584870cba1ab438e802110aa05e43ad849b067e11ec0cc80a5179d0eae9bb9419289a126c38a833f89be00840c4833f19ba1974488436d8ad21c1c00c82f10b1e1af435a86c30fba0eac28185390a66120c91b80bb06da1c7c68b8d1508b2346a1d5c6c323310db60538a0713f236ec4e6419f80320bc41b68b810756067c2c7944503310eae1788a1506db163c053836d0e0245521b6c58f014e277a0cfc2f10e2e0ecc2c7950f22e61afc25c86c3284200641b683f900d20eac36d8e1d1dfe029c5c0819f07890fe61d98007061e0eb440b436d800e508438b83b306da0eac18a881686db14ec2c783f91dfe029c5c088d506d90fe636d80070b0e163c7018e111bca315471985ab080e029c6de8355037a28fa1a0c55914c10bc61a083f92a1e12e400c950f091a2f645018be517ae0dec79e9193107104be2b38827020220b4096812f0066021417895308c4f0ebc90043f98032280c1a08bd90b1e0dec5f28fdd03310d068b981692842280c5f2858f21fa066206fc3fd0972121424186b11a8241d200cc01902d21cc41c480db22e62f3c5e38bc1219a2f4200cc1690e620e2406d80192a1e48a48bd848d0972028c1b3834117ca300c60a8bf301be2c5a1a0c3410c4e2f9c5eb8af913d20fe42a191a68c4f1b54296857707c227a49278bf686832f646038be916121b9c335401982d21cc41c4803b01b645cc00c86270db601f40518341263a26944c492bf0dce1a02313c9a117ca1d7c601434197b2265c252864280fb007409d807d260e139a0b4c7310e6e0e2401d857b22e6001c2c385331fca12e435d86c3003a11d431380a10a9a05a432780210d8e4fa20b4c4cb068205a2313c007013a024431380208c8701b4321475f80da39423accb9719811d4615883168e9b2c04503840b131d1d2e80a88f718391d0e7e2895312451cd6a7685b08deb3b9449046ef868a1bd2324cba1094a2e4a2cfcbd9094a2e221a4cb9f094a2e42181c65f0bb6529212bc257060612e4003950f0af60d242b589071fca3b1a1c3c64916310d262c384b904ae02542bd8349045a0e1a22dc74309050e1e25c8257012a0c0c6a0927f2852529425c87310d6207d44068fe50b1e41d4a87845b246e0e1c13e8ce30e6a33942088ce08693197c1a485090ddd095e25c82570cbe167c243425784ae1d1e25c87438a06466212bc4b9090a095c25c8f928c9319244e746e9a1fa27321c3c58f09fe1d0c58b425789720c0c2c785390a6614ec12b84ff0e862bdc5768e5d160d09de13e86e884af12e424486b10d5a1ad429d85330a7212142ab942b06061cc4352923701b649fc12b8be704fa37746f084591bb5095e1bc9237076609dc3a383871bba345c12b8dfb278e36d23a3c3b31bb6345412b8df9278e36ca1c3c3790b1e09f46f08ddf08b210441c3892884ef376470c8e171b32385470982771f1d1d0e1d989cd083e2be227fcf2f12450e1e1de838714050c0e1d984b9000e161ca87857b123e0e24647859b012a02cc01d8fe509fe140c1a483030db6475c11980d504260e7c18b889c88b7116c80c80a712811cd652d89ad14ae213449d471b948a129452346c98806068e30a81a28caf) (ReplayFast.packedGroup 6 0x1c366847906a603e449980e325f507ae0e5802f0db614dc93b80eb000e064c39e91830e821ac410180dd0866536c09641cb860a072c0178244839705441454163848a02da09ac1510baa1764182828a805f064c1828151005e072c41081350ba6058c0f5838282c7072c0b18134839700bc0aa81510326001c8c182690396185c19d873d0e821adc35891e904060f541068316826b00bc0a88193060a20840f5802f060a05444108155029e064c00e800705920b2c3228225182e2f3410a873d0e8242dc358848b055604d210ac151042a0aa42a48684859700bc1828151104205540a78193003a001c30b833b0e7a1d0485b86b10d72122c15582cb026b0c5418b861528d604d421183311ca9072e0c9800716c9064e002802f03260d7c1e6830506ae530482281ca860b409c18283cd06be18741e4821102a20e4c10a43c9860a064c08183cd07a20012182c3c9060a07ac37c8387204e158c35886b90c2e0cd419791e9055639549228317084605541fc42a9842a39520f5c6c103d60aa21e8c02f0dd90c161e4802f204e0c121e4c15107920f4481383a90cea04aa1e8d027079251ac00387410d621afc5b280dd070e00741e8831503de11841b1836706a620ac69583991b6242545ec43d18792001c3a086b10d7e2d9406e8387003a0b94187836322f61c2c3868fab097e0f42211c51901f234aa1e8c01b002a263405a8abe8793001c3a086b101ba0e1c00e83c9063a0c5c172846106c50f2681383b182a209141d44393990e318c1698c2c870f001c39e43638e5e153c30841938d72064a100c5730a3e08044ba43098c2e0cd43d841f188460c220a4c3670a9e1dba08fc2c307620dac0f8838680d3543c032800718ee1e7c33586bb097250840978069023e052436d85af24fe001c44e8c850d4d052629d857b000e161c0ab942d246a04ac22883c8823f16bc63b879f28421b6c003866b2a1e1aec097806908a248dc35f853b0292019c08f84dd06c638941c9809d082a144a0a4c5af0f3e508436d80071c2205241c9c5af18ee1e7ca1086db000e19aca8786bb025e01a47744149aa1e31dc2d7879f28421b6c003866b0d7604bc0348451097200640a483d10e960e4a1e8c2271c6d0e4e2d78c770f3e508436d80070cd6543c35d812f00d212e400c809d271234ca0a4c53b1a061374113809c825f05e40be802080d31e7ca1080690db616bc0a4812f01ca115c65d412f8f3e14ec032857b000e161c0978156829331dc3cf9421246e543c35f86db0b5e0d8c0a48e2486c731dc3cf80651722008c5e8411f8b5e1e7ca1086db06c501a663b879f2842543c25c80190db616bc0348141109e039422b80bb023e1d2c64e411f8d8e543c63b86bf0f3e508436d85af00ca00641c984b9246e047c0a4c4151c65047e05d874b1a7d01a6363879f284201a4072845718ee0064032816b2a1e31dc25c801900ca19ac00380bb1f860d54161406998ee0064363806500d20c3c3cf94210db6047c2d7866b0a76001c09683d105d60b0c4d483b1051a0522363c79f28421b6c70e85af98ee1e7ca10801900ca163c6958eff00462f9c76080a71809047e2bd8007020203fc08f815702820f742d7803d1abd1a9e2bd80070b0e00840a5809b05ee15ba1e8c53b0af6001c2c3812300660f440ab40ef8afa0024077868e81a751ac93b80d322311a3e0ab932907b91a1e37a802319de39b403589808d0334ec22c8d34898700f438a42298986189c11082291ca513fe52a84a914a1087667a84ff0452087466c466b8d86543a332ca67094a296a15dc3c705750c2ea6083150615190e01f94ac8c7b1b0c73d46279d92130a309c70f0e79033e25480cf0eb6200c9e7404d8ae601322e1c47917150a5614a8a4a8b77040c34745ab8b8a170c2e08f6a8b3b0d544b4455585f6149e31e86310041100e029802487a3159c1e4cff307b90eae08083ab2861062e11e8e69007a062c26584d1152203c40c592f3079204e4641418b847a07742aa818b0ace1b5c0ab43cf899648b21e5c09d00490b2e6178c8d059631f21e4c5670aaa055a1e3c80501aa227217fc75904460bfa1e1c4a914ed0e5617393c0860745745a842ff8796330217ec2f103f1044e08982fc8397040c3d880048207072c1e7800502060e5439994a30ce50b6e242848708061ad43434103879e00143718103000a024416d865f0f8a0bfc18186c328f61c0c08642db800a0e5439982ff03960f3c1e1811b05b50f0e1e48005079e0e5439981cb07a219cc00286fb29c24cdc55b439583960f441e78395000a0f0c0cd86e3028202442cc865f1832266495a8a3685b7130416d85648767313c618822918890e5617f86bd0e710bfe39b81cb079e15ec00294a307660f0a0e5c1cb007a3dfc00241cb878e072c2d583c9079e00141ca82ff295e167429342ff800a11ec00283c703960f441e482ff072a16ac1e794af057a16943534395878e072c0ef83c907a200142dd8041072a0bfc5db80d5102a40949a380f0872b16ac1e483cf000a184c1ca83468c270f242d58005078e072c85785268b5716ac00245b19f361f3426645ab8336168c35345a7943a30242558a5e8b23372c704821d1b3915966ce8e2904523822236c46d1ced04ce6929011045204ca2a2cf510a8a08841148e4c8a8b3b3c10e8e8689ff)) (q (ReplayFast.packedGroup 6 0x19fc23181b30e2e1a440d2820d0b7a189c010862b0d861b042a2820b0bd219b4412881310ae105c10e8033014108360468183289a02820c1c0070305081e12c8e9c83b31cb40e5c0d70e7500062e280008383181c1194137a00248b409b8496834b001c7064193a01213fc2578a5e82df001c3a883c682b7001c70540018bd600043074113800e00f42c985a30892044a013c0071485002e0038097001652b4339400b800e1c0c23d80d7012e0a7c0d986c30d821ad4138815b0d2200fc01d80330882357c40281d100161b8c114820b0a8a087420b85ab0bd2183c40787f729ea11b42e180270182118c9928132804f009c5768acf22aa142a013c37904d60994336862b1d1d002e00380d7012e00ec4028d5f0066002c38186c302b6184c39e858b02de0e8c05a8193057e009a0c9c0070a8a0874060813282df11ec0b74027800e05040488027067a19340a98d5e82b7006406b80690b1e056c675818513e2107c5dc418581ae2e7a0adc7310032163c011815b142d05be9ff8aba8133156c2b38141013105960038672812f001c04b40d99a1603646844163850608320aac4ab095230220a8d2250941053e019808d0805050e0f190328083010454741398b5216dc328812e826f1414921410381ae01a207cc09d084a1a3a071c0e319663d7c20a8f6281c7038c67c84171ec1038e209838081bb038c06e40ed81da1a8c18640ed9e9e1a8477740dd9d96037478840e39d96089c10c8ed481bb088475a40d781ba02440818005000e12b404b803d01ae0ac206ec10313da001206bc5a30b2500be64d815701aa3b1a013c70f0cd1001e0a88007079a009c97983a926720e72013c007079a040c002802707520e743d893c90d96546c2688390804f54b40e581931431001e0038151004e0374a9681cb03264bcc50c4027800e4bcc003813903c607340a881b301ae00bc06e952d040e40943c28027248e207c269903f1b7238dc71181c1049a17aca9391fc81bb091400340d9849a341a003c151000d0036109868d0fd9001e09b80d702aa04e404f800d01da00bc00383a90fe21b2c55586da800f001c39e858b0492035c0a78155013a04e404f80dd0c3a03b4017831705d20b9c17582e503ea036407c80151f56153c0c880e281f3001c39e858b0e82187406b80ed003a00bc0128083056a05bc2f3867706c61b142b48427086e1c8a06cc6cb0db609447c385350105003609b80dd0272035c00680ed003a00bc003839d05161cf418b86f7013e02740a7811d01b200941288eb30342014c3968d77139a03e4573413781ae03b40038617028205440ec8163186630c409b8165051504de06b815103b2058c6188c330422185c0a0800d065e0cd41848d991b1e055412781430e4204dca3f818482c7054430b814101da001c0b1828b034a09cc0b2c73d062e1b6c34a83a10afa19341a841638422085c0a8861701ae0cbc19a830902c60592108c1510c2e035c6c88d49058e0b4c6e98de5065e0c240b1c6df02c504e60068339042204e406b802f060e084409c80d7005e5204856947d00123ce2108c21102720ec2108c13901ae05446d381d987520e7499c8308830b271c07c8ae082cb37441698d4681af035c1204163800e1cf436d92450afa252a09cc0ed0639035e2b186bd01da035c18b85630c2e001c66d873c81af04e46ff400d81da003406b8316820f14ac86440d7800e41dc39e404d8c5a0662006c00d070d006e5d18b98801b00340a885630afa04ec265858d003a00bc003894b08361c9c1d1872d011e185c124809f0482139c26686c508fa059424b84bc801b00341d1856321ce4b5415581070cfe4c92006c6db01da04ec0068067030a380c00389911a560e641e2819512d201345bb400d8c2e1b6c0b180d70276185c124856301da00740178007030a3e2c7ea82b9056e1cac39685a500360034a7683f50c0a14fc12586c5047614420d8cd191a3a1a4c68d415d880a051a076c1b1005e001c1a987410e7a03b48bd80fd0dc2439c3968617064e09240ae81d904220a6c5a592a322f508468bd836704224254591421196ee1bac29486d50ae639d453982711d7907668bd836706a6076484a8b7483b309241a981d9219e45ec1b38ab328c107668bd836706a609c4362848d18062c5c5ab9283055a0b743fe415da2f60d9c0ae821104fa0762108c0071816001c1a983b70f6a1ee43d187fb08ce2d4400386eb0fde3e645b940ed800e06c407c8a110362084407c8a1501da275c2bf88450f7e03e41a9829b288603744ef40ed800e1cf407c821501da283210ac0f906a63e3440487bf0e020efa0d8c0070e7a08540d886e1064d06c6075857d154e1c2c29b8bb90b1627c40768b350f4206c45b0421597724b2c0038bb30e7a1d0401782150dc227c45d68f8d0ffe3ee426c83df10021fec3fe87db19fe1b6c7198bb908ce43cc30184f7061e293c3058b910a7a20fa10ac00717662eb45dc922b16690846369946b084503b608084cb01d615f493b91170a6e239c076830f025a0164700420d99d24e1c6614203952607d20f5c52b0329072e6f3836f1a99064e19a821081c7053c0aa809d158500be071802f060a09140a8839c826b13c427340e38396001c0c9873d23061d04358820306ce1afc09a9249060a07aca34831703ca187c8fa81510666) (q (ReplayFast.packedGroup 6 0xd3e003852681a7001c069434d800e1a3a1a3c0070ac90d0600383b2867f001c203433b800e34b219cc00706810cd600384e282c3001c0b0421f800e087a196c00706590cae003832a8667001c55b416d800e05b2198c00729c1072600381c8865f001c3cb4327800e408a009c00700250c960038f968637001c6b7430d800e3c9a185c0071f8d0c260038fa2860f001c3ce4305800e13ca17dc007146d0ba6003858085bb001c26442d7800e0c92165c00708d50b26003845e858f001c7da42bf800e205a15cc0071d8d0ade003855e856b001c75842b1800e0bea156c00726650aae00382d68553001c889429d800e421a14dc00707b10a3e0038ea28517001c73e4283800e381a139c0071d3d09ae0038f4a84d3001c7a94265800e33da12dc0071ead09460038e0e849f001c724424d800e365a010c0070041092e0038d4e8493001c6224245800e311a0abc00702ad0906003834c8477001c7a74237800e33ca118c0071e5908a60038e10844b001c7504221800e33c210ec007199d085e0038dd6842b001c6564213800e37d2108c00719bd083e003834e8417001c1a34209800e3b0a103c0071b89080e0038ec483fb001c75541a1800e33520cfc0071a21059e0038edc829b1f047c14133800e3822060c0070b21026600392c680931ad4a83404787ca1cf2016c007005a34a40618ec2805b001c01e81b3005a011c05f8d26808f001c66781e31d3100b6003802d1e9e030c69c402d800e069431685c10bd606640cf8745081234dc3278680801b001c7408f531eae06fc67b4005800e00b4002867f0aaa458405d4005800e0084060808d0132003438b8691034a04cc0a680050176043423180471c1e001c31585ed009219b466f8799104900161558007011a0084109816723ea003404c80050615059e3878a0a8183001c010800d02ce0302099c007025e402ca819323283e1b1433d86190265059e003867f206e540c7498ccf0d660314750402d800e0084006802d02ce030602893b728520a3c50591f480a3001c6d7402d800e003453a87310132001401081fd0e2e06940a685cd02ce00b477a8cdf0f920b6418d8652805b001c2e68691034233dc12c8049018228a449b802d00a229ba0d0c0070d22012c0248e0e82cf001c010812f0cfe155405d9325074600242d8414d800e1c5c3488e5b198a012c0248e810d66031473d40498c56081a016c00719ee327c31585ed005a012433740d1800e152a060c62b0bda192c405866e809311dc412400d800e0034060812f0042024404c80490aaa034404f8141029a001c3a58d10829b0e8c0b840d18d62080a024c007001a0304010804904061b1406887310132024409781b30e2e1a440d2809f097a10240a68167085a06841048d23017e3312104c007041234e405f8cf28413001c2e6862b0bd2215c40788110fee1dec3379039192506860038e5b1de22ae466f4167800e10240d288bf02ce396c7768ef102e64c6c42b4167800e18ac38b81a104b6059c73e85e91552215a101d5030405068600388eb1a71059e003871704b6059c0b98f4d1e92549c3064167800e1e043fc88571c15053600381b31eae3bd4740814d2a0601e42168d3d004a3d2c1e3817303ae1de47528783151505360038ef503ea33dc11b80bf1a79012600380d10e62030404c8021025e00340d9858b034a187c23084bd013601240a68c8b1ea63a047ae8f4b022a116426b83e6829b001c30f80c1013201240068021013604bc23081b30b161a440d2814d1c0e001c22c8e08829b001c315814d1d06319473d8e790b9204549dc8d630b9e20720a6c0070b9a192c40e877d10ba05cc6c08c89022904ce10983eb21690346003800d0182008404d80910b16034409d82ab06d2084a068c007001a030401080990136027c048812f0b161a440d280bb01a2084c38781411fc5034600380050366162c38b863f04124ad40a4899907ba011c6888e0f1c0a40ac1d381a11b5d026600380210122162c005865f0132083a060c29900160534003829900160a7400687310e2e1a4435a80d10d82189c2a2820b000e17a40d2862b036611a40998465144219b4412881310ae102420b8411223208740e98e9e801b001c398867f02ce003414e82990016196423d814d026603447328033000e1514060821c829b162c048819b0cbe02662cc809906e900360b3800d00eb001c7e1400d800e00840488d510cfe162c01986ff000a01d4109942b0c7e53bc28185150a1210140068115010620b4a914075800e0014010812f0cfe1e44118814d0422169403a833d1ef2491435285150aae3d1203ac1410f22354403a421182821c3c3c8867f1aa20fac397833d00eb08440128075062d084600a8083041b1064a17414d800e08c438787910cfe354419f83eb0e5e0cf405b814d0db216b4a3a86bf0912399420280e50105059e003867f011a083414c812f004208440b382ab2645059e3c882150532059c0fa42158e1e4d241d1942882cf08c4387808d0cfe162c30a861b07d60f5c35f90b50e5e133c086802b067a059c2028557216e146c1dd86a48423001c10682990042023433f942b042235044dc802b0d7e07d2108c007041a0a6401094cd2856282c003867f23ea16cc14c812f0b16027c09d84f11332134495a81150572357a106c007011a) (ReplayFast.packedGroup 6 0x2c14c86b50d823ca403287310972163c081809d013e0064a5282410ad215ac19a820f02de0c740788958801700ac041800a805715ec0bc80830e6212e42c3858f005600b4030823d0d8a040c00c867908fe12040868d411372016c83a813700ca09040a0849b03120c7442d806880c3130c016c02b097205e4041802d023e1b1433c8061007a3ddc381950f0142051c2298fad1ace126c800833b0bc61b9406e83590911018600c806081af035c9d2404781ae011a0b7c0d702dd080606b82008213035c084447181ae11c20a4c0d702910a5606b829489a7035c3a8434981ae0d22267c0d70c91133606b859e8993035c2ae407b81ae01ea161c0d70585064606b8190897f035c5c7416b81ae05aa256c0d719d5128606b87ce892f035ca68448b81ae5102244c0d71a55121606b8a58856f035c15b448381ae292a23ec0d7115911ee06b8888853f035c14f42a781ae0a9a23cc0d7174111de06b8a4688db035c5ca446b81ae2792234c0d71739119606b8b2c88c3035c5cc445f81ae234a22dc0d71749114606b8ade8897035c4f3444981ae2cba21bc0d7174d109e06b8bb48847035c5d6441f81ae2ee220dc0d71355106606b8a48882f035c527440781ae25ba201c0d712e50fe606b897487d7035c4b843db81ae256a1d7c0d712ed0eb606b8938863b035c18e439d81ae1cfa1cdc0d717790e4e06b8ae6868b035c56e434181ae287a16dc0d712990ad606b89ee8567035c4f5426381ae270a0f3c0d713e1078606b89268317035c5dd416981ae2cca0aec0d71761050e06b8b6080c300ac04184b9023e1b1433c802d02f2050c0c4818700c212140ae849a80c300b401580830972047c362867d02f2050c27d818907b61cc42b58f7702d1015606b805500c203fc1314143805612e40a180d700ca047c01584b90e6205840c580690c16532c5ce802317cd01a606b8731097201a41ce8cb30cca008c38d418b81ae12e43988069073a339464c80c31a01058606b8069010d047e25c8731005a047c0c58587007a494411e411f8ad21c4c16d402d805a1ad425c9034805b020c25c87311f7a00b406b858f123e047c1d68160805b00ac25c802d0286400406b80650e6212e42c78069123e021c120414387fa14e4809843c805b45cc06b900100ca00ac04184b90d8a07247de867d0e62163c3488069123e047c7f28241075a1b6c54a8143158a3b7c1c9802c805712e4159802b056a079c0f08abe856b17643128feb0be61222015c6b1097202347f28019120e00ac2b580d700d20ae2159c61f1b09020e35c80828483035c1d6811f01c505a606b820f04820acc1d74095812a121a041c6ad0d7a020c83a84b913c605a408d82b51af218d422d416981ae020c35686bd0972091c0b4808d06821d1c24185570ad215ac04f806900323f941a2815707360fac26f91670db616e21f5c9b90bfd0e6e04186bd048e035c03490750e620c5c0fd839d19550c5e06b8316868b12e435687471f26120a1a0c17b269a224a0b4c4b90d5a40d2041c0d7097200cc356816900d2020a0b4c6ad068215c47d78f2102d235021a0c4b9006609bc38a8fae8107020c8f98405091109bea8785b48337035c39e4165873640941a0902507aa066c04c82fb0496052c137816506890f566198245059e315a1a2c19b0d5109be06b804301aa09bca7a861d0d9e0424928434189964f5c1a04165868a1c840b2439b8336409441b82ab82ae0aac09e81411fe903e62be80f885a715f40a992f305560e6c125c3d504520934169824a87ab0f546d282d11a850f5616782cd1ab1066e1ea83eb07aa15f41fc92b52a5a066c0b243f982a60b1c1ea81dd0016035c2bd874083bb07746d343f587aa0fae35e8ada87ab0f1c089c113012d0f1e08d89ec873b035c343422b81ae0a7c11542b5856a0de6220806480ff01fc03242ff81ae0bfa151c0d715c901961bc8b6b15de0e7403283d505460d544bf8bcf06d650e483b8b3a85470f1c4fc4065878e27e41bc8b6b22f60d9c1ea86e102da0e740328bc915662f3c5e38aef05462cea1e3c3c707390f2604e839686f30de45e8839d07922f3a1f3c09f072d05c6051817087cb44bc46643d9a1f6467a1ebc37716490f561bc8bd087a31bf496043cb86aa04ca1bcc39d06f20f441ce437980460de45e7439d81ae2e421bcc3cb1792516c1ce8379159d0e765aa839d07790f465e58bcf28a22bba1e6c3791f1a09f487d43cb97920f245e88e4715dd0f261e483a322f625fc83b8b3b16722bba1e4c1db13f10f1e0ed8bce8777035c3c887408767036c0ab43b1813e0f2a152c0d705490e9e06b8740873b09f456742ff80461cea16ec13b0b1a47d49f9841c856b0b7415a841705fe001a1ccc14110510a6e0bf829a835f0b9c81481ae87273cc41688d7c872338dc6e88de51b7a01347194171827605c21c3c3dd0e09006e06b801b095213d2044c997141a02245bb438381ae2eca1c0c0d716690c5606b83148627035c189437581ae01a44c4436f84fa0ddc7d4436981ae0e9a1b1c44b19a50d7e45882d123490bd64578c50812b02540154007800e0bd2171c00705c503b600380ec81bb001c06e4139800e04e207cc00701f100be003802e81df001c077412f800e04ba15dc00705750d5e00383c686a7001c2aa42ff800e0bfa1a8c0070c79))))) (q (q (q (ReplayFast.packedGroup 6 0xd0e06d906b17010cb61968b7b16ee48ac5c0432d86922dec196896901ee2e0437592f50aea2db2196c32d068605b44b48b8116722b5a1a1c9df06862dec9d8889112cd0d2616c833a86870b64196833b803a03ac29b857d01060a7400783150ada131a196cb7716f62a9484a425785d602f418341eb8532012a0acc0f71e2d012e02581591812109c6098b131c8e30420acc25702b20fec12b81eb074a2d4c1d1832d16fd07ae12b907703d50ae6144852e83d70ae45bf842704ae45ec4cf8b53009607aa196c04b133e109c0f5c1eb18110bd6032942305e90ae612b917b133e012c604801320ee036c5a9889f17c5012e025834904ae0e2406d857b02760cec213810f0572098406a836701320d0c11e832d046e109c13e82570712098418b83a5073e2b4c5828b150f862c421a4c33b0db50d0e1448359015e019c1b6433b803a072c12b832780c20f4a192c7090a8d095e1d38257084d0226044842284430df42a8421f8442056a106c21f02650036350800c827b04f41064055821601520dfc1c5037d05d628f817485ff0bfc0cd41dd82fa16c2084c1dd047903be0e681aa81af035c084400f801e03ba042c40901090c2e20483ee861310241f84065888a0192183c43d00c90bd621f806485d712dc03242e988560192171c42d00c90b0e2178064856b108403242af8c3e0192150c3ed00c90a3e21d8064851710e4032427388520192137c43100c901de03b806484d714d4032426988020192132c3ff00c9098600e847484b707bc7794259803a137212bca1302061db44cf41838662060c1d08f78800b06cc10981e3039a079400242518d7e045a082c1052259093e34883a6849b12ec032423b86aa20ca076c0ed034908de6e9821704570b146f2422585d63e7a111c2231b3508866cf82231bbd087e6ce82231bb908761ac80ae821b1104086421b896a0192108d0c515e247e4088420f80161cc45fa4149829205aa104ca5f1fa229b2101cd91194202fc68241fd862a1b8418e41a18a7a01920cbc1d70db9064e7148e2b0d2e37720c1c141041d038e071837882d705ac40d82af058505d62b991aa82c3085c10a81c702b502be05785bb015e059400386c10549047e2218064815f047c05741478616085a08fc1130d762b6c08940af8266085406282168097040c4cf4029852611c2002c0050d761acc361804b012e0934028821505d2056c01480ae8097001402584bb00ca4004026c21502b61054141404b800a1b0c35d81a50d661a4493f811f0812013402882e900960942006c21b00190136108821d046e06842e0821b0099047e0329001097a051c0b084630c560c2408f82110342096431c87b304361e5208fc67109d609840fe404b8c56012c74e8717033500362e08198800b0034003833b007e02340028179200248b49a2853529da38fa002c00d0676047c0fa807b000a066a08fc007023e3f9491b411f801a14e422284010676002c00c9390801b1ad435e8197053e06940c984090306065c14f81a50412014408f823d0019047e0ba811f051600a442e822d0ef208141014175837e05d2104c29f0d220894134823b0b82215c150881104121dec115877706a1064e003821f07e2065c3b9829f0d6a08b47f2819304420c9c3f0421f807e001a0cbc00702ca0a620c1c21d046e099442b880f040a08b40d041758b8208f4116800d07c6093a0a9c21519520b1465d40af809617ac0dc80ae81a31bdc0e5408797864f5a03dc21f115e085c126808700ea034410a830b00521aec03d8239040e054c0ad85c723221de43c087830fee1fe40ba80512176094434d8253273a3eec7d04153843e085c043821506161aec03d8239040e027c06888af049a461c14181730ef21aac62e8251040a0142043c21f042e021c35c8153033e030c779813282a71ae401984c9296d021e0a9825700ca021c0b78103032d054e12b8283115e09340ad85c7043e085c0c1840904b6231c0b987810ff24e7412886310d5a054c31d830682a71ab412282490296054c1358c7b1b160e749fe8fce84d704cc8fd85a684b7087c37f824084af056c01988af049a087c10b89e3150a111c204842d040e04cc1718875018601440cf817b01a652da120c2f5004d034645780d118ba0c9210fc29f0485060e12681c302b505be09982830822056a0b0c26504d6105412d4147843a09cc20a828e800f11040038064823f0a7c11e410d882a0192078d09f1f0501e603c8064802704ec0ab85590746087c0c1801307cd037632e8490817b0ff403240838afa020a04ac1410619023e36d8228810703ac29b923b069901a629c806480c30e242bd8587099614cc393872b011e1532005c00b005745cc032400b8812002c12b8061083d002e005802b010612e4010826f05320582030c0190b1e0614016c0a703cd002e39884b90b0e163c0058257158e00b403081030af600640348095095a0194296806d1966133425284cf081a131423583450b061b9c07a80bd2509025603284bf08060a8c0c582b500da02a41c78c1f192e33ec23f834280d301a4081806100ca002c12b84b906923b8c1fc40698d6200b2030cac709720ff429c8f29007e5092016c57b0972002c00c80950ad6040c5638157206a459c086400b89723f9425c800b246e00fc1fe877480171b6c01580830042) (ReplayFast.packedGroup 6 0x3413e927514463f9472e8a26801b120c23b8fe51cba1062000c0010012007c0278021001a09f4014807b018b288c2548a2880f70f2c084402984fa288c51484a9026636741da8e15067a0b046f6400d8002013c0978009001a027c04e801f090611dc14a93cf1b3a38a440485cd0eba00a418f834100f6032405180a909ce106a03dc009003e0a540998063a0721dfc3d7835a8053002400f84830002003423b93cf10121d743fe8cff052a00a40278021025e027c04e810900c6345c064938d027e38ac8d088a51b69018e05184e7083645d41a0404f80120034000801f0c8a08e4027804b05260a042418477052a0e342ba8d9d1b961ffc3eb82c908ba113422782df02e5013e004807b001a027c04e80010ae2013c9eb886b00c604241aa841680c709ac26581410d4a0a7400e842509ca0f5404c826905f60894189404f809e018a061c3c314c9018e6ce8e1f0d721ab40b985d11c4e3e74715404f803e0a5413e92750952288a006c0010012007c10682890529000645780011bfe0004004800d009e37ea028c4771cba106406983ad15024372027c6a3094a12bc24c804b14be002c52e400d800200346c28dfc803f15ec034859a801b00344578601027e000400f8241044e17f409980c3033d007e1198dc2801b22bc300813f000200346d690370bf2013a000c8af007a42b400081ab1b0a404c0c6901b046616942df801f019e018c0ad805102de081c006c62d0019018e0048c9b00c6055c2bd80c4819f38cc7128e2d0d4210441c840c585a2299453b84a91aa5018e0048f79019e0b9407183b5082d007e0d28e370bae0b441bc80cf1aad000601e90ad115e00040d28e37058a37c2000c03d215a000400f8e2d058a37b200fc227013a05e406280c302a6007c68682c51a3d00066c28009115e00f40bc82450492056c0768133202606340b7800705060274119812108b2030c00f8d0701b2000200fc14f14ea014c09e4009801206cc00f8241060a040403181b3115d045e0c98b1d1bc61a8c71a41018012007c08080210cea045a080c1010cc206cc08b80330012174c0808c3b1872375412d8ddd02b20a3c31185f125f23fcc19b4159820212c40254117994e1984080c1b3003e090400486b9060900de8f48108803f007c00481b3006e070432b806380c606dc0dd8d9080c7007c2748da8806f007c00481b3006e0a3c03181011b59018e0048037051e018c0d98117020304a4540403780c6007c19781b30202045c01b8d91059a0c740918d48806f06cc0048063020218a401b81b51b3a056402586b90d6236846d1862b233210cc6cd85cb08b24ee440c87f70c72118c146801a82b31a743518da30d56368208bd13d1b290406031801f1b5a363419781b3063a048c1668d4480c700240d981c0803f06cc0048d85003e018c6ea40ef806604040404063803e30e461d80090bea06cc8d093c5276606b455f806304a210d2027d3b3157d00de00480970c6e1ae432a401f851a09e41c940098366007c004804f022e058427e818f032e05dc01b803300ae05ec0108091004a13440ac93a701dd063e08d818e824300cc02b817b07620f740408123285e04a409082e70c41063e02781170012058427e801f032e013c004816109fa00dc0e14161837a06d46cf404f835e063c027801f02c208cc0cb81c282c3013c0048161036600f48568153038e082c71941af8366369a0c7c01f0012013c0dc83c1035e063c0ff820b858a37ba0ffc1bd058a36aa027c009003e06cc0d581b90782013c0d7cdbd037a38ca027c1b3003e002401e901b0b42013c0d781b98372071c2bc41af8b4a16840d741b99b6e06ec65a404f8012007c0d980cf072a013c168818f80a206f40ad40cf82460c72004c01f1bbe00243448da9037236441e082370366063c6df806703fe033c17290831bb20cc412e8b1b139a0dec1c940cf83660c4c2908103019e0c0a0ffc21702120a1c19182e51bb1002661c8c3b003e06cc01b800905da070c0c7811700ae4e9c08d80ef83fe04fa004c0371ba6085c0d98c710352045c00490ad045500de00f81b305ce03bc6388116803f3754a4081b31bfa007c01b81bd1b5a015c6208c43010202140d0820b036637f40de8dad2766007a105c5fb020231c209fc13f0d8a012a0e1c2d7041604220bbce171b32070c6ec4159856e091461f83210211050e295828d233e0f64400880906ce43143ae913b09de03cc4764109828604240ed815882130d2459481090286056419686eb13be0064025829302ee01a41934171813e02740b88e1a864f15ec1c4859b01b612344668769218a1d6c3dc80cb09aa0ef20acc34902860d0c08488c9164e0cb40ac89dd00320e24193804b01b62dd456a852519a105660a18349164e0564084434986922e021a6c0bd05d64a021a4c3490286076c4ef4349a0ee0d0e0a1834316f62e14011804b140a2e0213dc52b01ea103c41e8fa5077a09ec827434397022e147238ad6807300e4184410992d204240818b7a821325a41a4801d01a60df436d8143069a0d0c12582c71702042418786d51bca0a34520437d80ce163c0a1832d164e076c58f89d1095248a40b680a30cb62c8a1a4c58f12d2050c196834916510d4636182a686930d241a6c01d01a62dda1a4cb6d068604041a488b1034204b21a4c6d51701)) (q (ReplayFast.packedGroup 6 0xfcc460846f0095000680985e5008a0fcc00082af013a091c0d9817900ba00ac04182eb0d66139c045c74b1a3234744758d1a810708f400a405d8002017400c800b0175017680985e5008a0fcc00082af013a08f4916826b01060f3c0bc808b27060ad417580f900ba07e404b819b0dee0c5a04bc4ed0175022e157826b02f203e4134807900c9000600083a680ab31ec3a740018bca01141f9801f0bca404c022922d07e6091c11e804b000209ac0bc82b5039603e402a8fd70e521d3a000c5e5008a0fcc174823d0001020e8098179010648b2040c2eb009501fe19c810880f70e8408440778d86012a031c24d0095016e005804a807b166c00184b100d100be1fb811e8053006439880231412029c107402581fe03ec1d8401b8d220a9200bc59d07f100560018001095e12945ef4001813e007c00d8001004a00a400b8014804b000400d801f0012000c0258155096623a42308025052607bc0f18ddf1b221a6434f88611bc637846ed85dd26f100a600e80010036027c04e80250762078c01482af005e0f7401e80d502ae15f4028c6db049500f61c384250db60262017c5070a2e0c1a014c1e3076200bc12580d50131009604f801f0036000400a809d157e00a41578025017a02e2012c379004a217c0e6813f06a6462484180b48053007c1d34015800600541348079157e017401282af03ca125c02584b3093e0554051800908c22f4c14984f1187236444ff8af510c20ddc3d28ddb1bb22cf416182e0804b01941bc81f504d648b2000c01b003e027c04e800900060a5401e800114be12cc24e804b14ba009400a8029157e13c44d781db14c500a600f803d052a014c03b84e7127a01444d74025817a007c04f80248003000c004801f007a006c04f84a9092a055453480bd000200961ee802501f20bd4040812302ae155c1a6819a804b068418e4001803e002400184a9092a29a40aa803d052a000404f809d00520094029807709ce24fc4d8805188160312014c0150d62129c0598e648037006c00f800300520abc0258155096611841498dd4807b2234254888a8037006c014c0011ba9009613480151bbe30ec0018abf06f2329c178805b10be36a409b8de1037e364200dc09f0036005403c82fd157d006e0148753003648b413580f8803700a4123801b1dc2012a00dc0290ea60ec4268809f07ba091c09f82330312007c04e8003007a095c18380f90036115428b850f04ca0afc3968025256a05fc14d8387298e045201ec26b0db60096163832b004900a60148d94805f09bc07c94aa8053027c3a981fb00f20f741d8801f06ae00bc11c813f007a20dc0148dd4807b3f7c0828352805f008410982d302ae0b04012c0d51bcd003625284af08c1000e0018025001200346ce8133059a354c2458dfa800700940d98003001a36740318133196601440db8db50bea411c01e4025800600946e58133005e01ec0e5402f805e377470a807f05f238aa03fc00d1b3a018c70f8025018205cc3bc878d0006372c10282671b6a345c0ea805103a60a9a03dc367064600c61988108805f000c02580311c4e1a6c715800d004a09c40108003074e1324a4e81d91fca15ec01781c28063003401282710042000c2e983a71b16332c00f4003801a36740318e1f0ba200940608dcb0d2200c40048ddd004205cc3bc87f700f6389c3568e2b04a618bc2f480030cde1c5c17f407b801a009401886b9004100c6360806300a2009400680c10532312c62686b5006638ac018805722c606a40d68085034203bc2fd40319c4e00346ce80631c3e00c401280c11b9636d491382050ef24642031c00d1b3a04cc16782cd1c5a20dc6a94039807e00e41f985a901a50036012800d00c607cc35e823e80c708f400640519c4e32cc0868e1e801b00946e58ddd000200340c4818700c632cc1238e290c5a37ec54781cd1c4e01446da85c1033210541f98e1e80c7377400081e31bf500f61678e2c804b00f46ee800d013e00f46ee800d047238a41198d9d0b9a0024012809102fa04cc031807f1c2a0ed403d407f807a377400682331b3a04cc16782c1059a38b46f68d531bf60b94968407b86ce0e5c6a080b51966017481c8db50ef609543314063807a377400682391c5208cc6ce85cd001200940998691022e01449c685ef063e1cb474a81dd076a35040318cb2807b0094048822d045e0d1c01e80a0804b345c012807b00fd0096048817d189604cc6268ddd157e003401982331b3a0b3c16082cd1c5a37b46a98dfb01aa09dc012845709c23fca03fc22d00fe3ff408d834680ff08b46da811b1c520d1c45c94011c4e32cc04581651c3d01ee08d822d0f8a0d1c7158ffd04da36d2028c6a3192100a60068239027e0d3c1588033000201e403f804f032200a2027c70f033500a604d817d07ba024401284d100520c1c2808115020a0c5c7ef4029813613441a7850f0bee242408a872d055204142698fde801b0f1c006800118a202442ed8117027e009e157804a801b00040278029004e025c31b8adb0b0a186c00640298226013c11a85df007a0fcc0288219005101466e48411082637343048ca4809f04cc1068227043238a411a8dca805305bc30480ae801b177410f816f0822088a000c00100120034257802904fa11ec02840299446220472e8a2701a62a0486e8936801b) (q (ReplayFast.packedGroup 6 0x5d45ec84a9000501469168050821b006479140d3803a034a04dc0190d99018e00c813900c6026c15140b5803249dc0078dfa8137018c0f3809b08d24f3c3fe8cff24e605a204dc06308d2079c031809b24ee0f7c29b857d003a15d49e787ff0fae4ca4676810d08b5026e00c807108d24f3c3fe8cff22ea026c37b8117016a479422d409b88d21b440c5406383ce0064294806300e216543fe8cff01360d141bf927322ea11e423286f7022e02d48f2846c81370e4c0f384a9000614a403180710b2a1ff467f9175013604f600c80d08137079c294806300e216543fe8cff24e60e02031c52901a60a7423e845f235e011202dc027023d00a62ba818480470064011802907d607841d784070da20b6a014c0190f1e008c02d84a90051016e011805b126a248c723893080b7016c4ab4029931624ac4a8837f130d008e01180190052018c0f0840705b612a49e780030ffa33fc93980d107b5018e01480230032018c495892309524f3c13e800310121efc04d81170c82249204dc0bb0e8601dc685406380c6076c4aa40638052016c25481db130d016e1bb80a910e62e32014c0190f1d008e00c899d13124f3c3fe8cff12fa24ca00cc58f0032026c01480a717ce008c0c240298052008c20f40298136305200cc0191406018c0148495000500a600c805b0b1e04f4225802913f904f602d8bf3027a016c2c780a702a611b209ec1030032016c2c7892d06ca260a031c0630032016c50380630b1e04f4053805b17e504f6031813d0206006402d898313fa054e2058af280c700640a98a0302a6040c00c893300c601b409e8153091a15ec0aa853304221f7c75d80230032026c4e7415582a604f401180630032060404d8a0e82a7018c09e80230b1e054c05387670206026c4d1415386ea1d9c031413d80c6040c00c805b027a11ac2368767080d04f602d81530b1e006409e415380c600640a988311d76098a0a9c063020600642c787e50eba054c256806d24b1054e00c81e682a315041da804c8297105402e8cb88293022c65a414183c60c5209fc151091d00c603d8030827304e4159413d8896029c22d413988c2029c0ae40f187f2079c078948682130d6410b409584d2047a02ac0950211012e02a804a802f0c7c00b41378d224032099c6911f6500a6014804a82631a44260404f809e0422002c005009504be35a804a8243095c025411da2c20422009c0130211046e177810881130c7c044411787760422089c31f0621035e18f80d6821b0eac02540238046012a085c69118fd04160d1804a814b029402540198032012a080c691099103fe19a810881f71a9408440f980960c7c0e440ef861a0422076c04b0f220422075c6911785038e0848cdb0095038618f952481b31a44a8340d5aa1a0422068c4850211033e7a2804a818b0ab408440c1a23a042205ed0e7021102de85a8108816b1c3c084409b8e62012a04bc6c10095022e35f804a810f1aec025405d8d66012a024c67f009501160a0810880871a440e5403f873e0422015c0ad0152112a005c0ab04c50006005800f049a00040e5800b001e086c139857b07120984021813b013a01742c382b50596020a000c02b001609cc007809d043609342c382e9056a000401f8045070a52a42658048808b022c025403f812e012a015c00b04e6003c2bd809d049a086c2c382b505c6000404394cf048600fc2658bc30ada00ac09c80f9013604ec0a480448137042c068851a808b02ec1b48044810f05040434097867e1d3c1a9868b070a050439289992951022e3a580bb036101262bd809d0b0e31fc345832908e601243e287290e4a146c2b7811d0732070a041c7270e5623ec2db84ec80bb040c007c00f003a034c02e831d00020bec007857d00021394155405d801e002c26582e9056a0b8c139800100ba020c00e8317023a022c14c8eb301f1022e26085890942146a041c00b05c6000417481fb05320e9a02ec0eb02620cea02ac2eb0d6602ec045400f874e003c00582e300020baca5480bb0bc20154361820280ab1b0c02e400f8002002c02a94a90bc20a842d485a3001e0f240418098801f002c00783a729520a8404b82eb014612341ef82710532032c3ab875b0fae200c18c8a6914be038453640978b5204ec04e815e8107008419e82b080eb0e0c21182010701017603a82cf03ed015602a800b05d60e9a02ac6bb098101166ec8caf017e344a01fd3d7004100ae2ee86ae801f002c17482e3000206cc01f802b0002002c13982e3056a0ba402a800100160b8c174856102c606cc15a827300960a44022800e80ab06cc36181630ac2003c54e804598e6316c0e28c1a807f0d44406402b83660d42007c2f32371002e00580010056003c61a85a50bc251ac24283170575003e01f800f000230d42d18571056100fe0078299000200ac61a85e128d60c7417d400fa01a002e00585dd07e60c2c299800e8017002c2f08c348017002c015c03f0611002e2998ff700860fcc2d2800b0d863ecc073801d09960004321809d076204d4202802b03961c3c0c1402b803a040c2c382bd00560ccc18b81d105c207c40b58dea80570c7405b400b8af6161c0008021007e0fcc18485a30bc2132c2998ff7029600ac005873111f60bdc04c402b807e0c2429983f30bc23fdc0a584cb118215ec0258055007e) (ReplayFast.packedGroup 6 0xb640038005021e0064a378074802b107c002c005002a005c2be835506b203ea002c00500410056002801505120a7c0844015800e036c002802704c20d9c180801500d60db200ac005000e006400a402781b600140138009000e00644d980c314ee03d40834027800a09c4097822d00420d5401380770005009e00380db000a006424680c300d64a7c1b6876906ce1d6c07f80c70ad2028c243874a8043001c087831d0425005653b80c307b10016003801d004e07ac00b857d00320274002804501f6027c06d80e7084a00542468001004200c4033807902221a0c862827d1002505408689c88063001c00b857d004e007400280fb01b607ac00c809d084a0054022809f01ce000401081b3010e022c025854102a201b413e8111139a3e9458740218032057c09a814f00be3dec135805a800b15f404e81eb0996006406b8355042e001413e80310276044c0108087002900c600394451399009e1448359043a084c0f48216802f00c4003803f0a5601c42ca88090f7e009c60380171611009e0138031182a00fc1e68b168063009c0188b57000e00fc29580710b2a1ff43ed8027003201045f289190952013c20e80a3057201440318bf30092029402391f480c71074051801912f6243432e83f723ea0414023c0f9008d01465f286f7016e045c32e897b17e5013e01f802717ca12a4003852b00e216543fe8cff142a000c07a90710279010601f8071004e001c5f28a7d095201ac0a189d3142900fe0138019181500c60038027021e0064605899100e2165440487bf0c822c5a013c041000e14c4038859510121efc013804f169619045844027804e00740288007043a0104038903d00622f6401f84a9161209f40b84041800e0064031403186aa001c038903d200e0dac5844027804e001c298810f003207b403885950ffa1ffc4048cff1f721efc36d825f2886092c5068089046600c413d402781b6001c2988019004e07b403888d70b2a21fc03687fd14061f6c25488a3000613e40408a070e96294a013c027000e14c41308367007e0e9402080710b2a46b4404838b1635010600c8c0f161e09f48aa402781b6001c00c806f04c20d9c031800700de0144298807111ae16543c4806d0ffa1ffc4048041167e2d2c3ed8fb90f7e009c45184db077a13e41ef80bf121a0de40408b4480df001c00c81ed00e21e2443f89d680a3001c00c805100c718cc5ef405180ce001c298807111ae165440088090ff643143df904f08ce013c1688dc1077d013e81e80068083001c51a8b3f0952050a003c0070e2e00e600c819a805f12a40c2401784fa44a2009c13b0b1a214c08a4007800e005c1fc4007802e0e6c003816d00261b840c283810912107c25486eb00e5005e0098017005e2f9c9e788090f7e001c8bd836721de2c6a017c013000e05b4370811d15661b6c1aa8195078a08a200bc02f002626244ab93cf10121efc00b8902805f004c0038019005e030405189a5022e00dc4c480dd131d00be009898912ae258c9e7827d06e243ea012c3a505ba0984385925e802700644ce8007003248a40b68023004a068400980db01d203940938125003a13c410e8cab00de00bc0f58a6d14be29a406f8208805f00647bd801480270684009812b02da006401781fd033500be1878019181600645fd8bdf28122d42009d229011a0684011816d0032014c09480390066021405081eb0336004c36d8355005e4524118402f80322fe4586827d06350096003917b004a418c914808d02da00745a6803301fa014c1c382e50db60c540f1824a804b48a4072801d005e053c012402fa45203a400e80e509e2036c011917b06ce05b407e801917ba2fe45f68b0d005e2d3c83b80d5064a3032017c01917ba15dc0a28c0d017a0d7416a4025a446008c0b68019004a21bc5fd922901d2007407284f101b6028c00c86d5005e2cf457a86eb0fde088492a8839023a150c846908b17c100be36a852300324b8497e84f70dd61f9c6e38b42804b036c011917b06ce05b400c831503fa49d406a835522aa0edc5f08bfd0f6e15dc291918c804700641c140078046018c04d8007004a0d5401780630a32280c50a84a900e61b9c3758a1713ae038c18780ed027a0c043a580bb1a5d00be031802506b20d540038519140628542548073016a1bac36d89d7027a3cda012c0070a32034c047400780c6034c038823b00c6034c00381a1095e00941b78b0906be2be2012c007034212bc28e806301a64aa436d8229000604f41e2400780c6034c00386db015e092c163801d01f60094119807f018a04b41728140800f014436d80db0082013c0038155095200bc0458002809f048c17d4007800e085404b808b028d001e36d8007091a0c6440487bf05f600641dc809906ce103c13b804f00ba1cba020c0e501b6014400c813908ae01040178005000e034418a402f80e22acc0aa85950ffa20243ed87bf147a04840558a53027e00ba090c12102a904e606d805100e2084c559859510121d7409c80670cea0554254815301563aa4a19415381b605540388ab30b2a20243ae8153106a0486584835f20d604845f9415597b241ac5f24153895212bc0908bd6827303a436d80af013a0962057c28906b202bc09c8123042e0bec0ef8284827302bc12585971cd2059a028c1650032003c02883df01b6)))) (q (q (ReplayFast.packedGroup 5 0x612029c095017101269f6807c8073032c051815e801701240058023000e00e44c483d906e22be201cc0490016014c5ec816d0072280a029c0490a3e014c5f380490016065401c811d140501265ef805d1406040c02f800b0712046c4c48be501b60f94024405f97ce014e005805315f1017600583730046040c4c483d117c9016602c80028017002c0258988800b04dc002405b8266001202cc1310009015e1b18004807b00f4002401b80360012029ccc7000901460d88004809f0fa4002404d82160012025c1010009012614b8004808f0d8400240438aa60012020c0eb000900fe6338004807321c4002403590da0012019ce41000900c6a288004805f0364002402b91fa0012014c4930009009ea028004804b4cfc002402385260012010c647000900662518004802f12ac0024015849e0012008c6670009003e13f8004801b010c002400b97ca00140058293000e00341c4813b01b609841b3886d0f721eec862875b26824d54065400d800a002c2bd8009021e0a4c0068a03109a1f549458be70436011403d82cb01dd00364ea840b1581002e0048b3f000a2f945ef8c6b15f20dac06840098006001e00284b1091a007c1274005801600240088007021e006400684a90006001406880f10725002600893cf10021fec00486d3000a001c20f9177070100360028011005e003400380110a5600243698005233e20043fd801508d2498c233857f08f223440078464802b001c008800d0afa04ec00486d30aea00541d991e680230014011400f84d60092006c6db0013001400c8383000e14ac00280290b2a0024006806d100243148db8380801b001c004806d000a002c0138009000e043c008800d002e2a02006c019000a002400680070006003c03b806d0a5600a42ca88090eba05246538cb10726244c0a54011800e00640028009001a000c03b806d0a5600a42ca88090eba00446518149194e21e4064401180320014004800d0042000c03b8029003200140068007021e000c7bd806d00ba00cca0b805900a6033c6bb85570ad6098c0088156804300240108019000a00340018007021e00647bd8033282e02cc20e819a8043001c0058009000a00ac0368019001a00a4659800f011600c4010804c8063001c966800880430084003402b800e01b40028027829a09d41c9402185a2235a00bc007021e015c0e781d7282e00d41d4400b800a0612004c005005e002401c9077000a005c1c0400980060204045808700ee017400480bb0016346c0cf8d191a16347411388ea80170014015800b08a1005e003852b000a00a42ca8801218a1fd400b800705b2043c18b83a8802f) (q (ReplayFast.packedGroup 4 0x5c1c480db0046010c009803501e603dc3da8fd5168a1f6c0518026800b005c01180690af6163c02c80430e9601cc0308a070022009c01487e50c021efc00280490a120d9c032805480e7010c50a8bf300d647b40134071802e01be081834a802f010c00b406380c601ba02cc02107ea01640d240139e76004a037cd61002501ae1eb8012801702c4005406581c2004a01ac035002500ce0198012806300c400940639476004a030c0a70015017e7e8800a805300a40054027804e002a02ec3e10015008e01180128043008400540198032002a02cc3590025015e1b58012809f0ddc009400f801e004a024c3bd0025011601d84e68087002410d8014805b0e2400580db009e0162009c0130b1e0052009c00b083e029c009402b8af6040c0228037059631ea009c015001a079c0818013071241dc06d826100b200ac00e80608057107c1fc800b00da00ac22486eb0085004e005801300ae163c016841e8027015c2bd858702760e2401d8261001a0124393805d1faa004c28685170126020a02ec0570712098400680490e5a1cac2c3808d01722d9c629843700220e4a024c3890076040c299804880af0e0c0058437279e1ff43ed80570725005e00b800a800b0194000811e8007002c00c80050005016610d801e802f005c02c400b8016) (ReplayFast.packedGroup 3 0x10c00380230002019c00680050e9601c4066875519fe1f6c0358027140d00160068001002e01a42bd80590086001400f9503034e013447a828b015a0142006c00100ce005c01180070206016402188b512ae2c04002874b139a067408c80470cba00fc01b8062800b0e2404e95030089000600b80230206163c00088b512ae003458b8061139a0e2483b83d301b62b241b380f70025000600080050019000600b802300d2040c02c8043131e219403880ad00220e24014801f013a0114300800100a5001600b80690b0e01640218005071241dc08d809d04c2015c017872b006a24645f98045002202e46298b66806b))) (q (ReplayFast.packedGroup 2 0x140018001002a0e2406d804b001e00643418996800b000c00080150af600f402d83890076036c025813b001e0064016805d00be008400587eb013a21943ad8038800700040018001003201bc0368009000a001c50b80311429001600780a90009001e0008a15004a00cc4eb80650055001602781188003) (q (ReplayFast.packedGroup 1 0x27341c480db0d05001600a80030b1e018458b4003800600541c4803b0af604ec2c68001007a016c002853301ce010400e81350122027400d8c50800b) (ReplayFast.packedGroup 0 0x8c00a81030006000400c8957000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33533 : (runProg 6 (evenMask 217) (s33533,get4 s33533 0) p33533).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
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
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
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
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h8 h16 h26 h28 h62 h64 h70 h78 h80 h87 h90 h102 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33533 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1063,(R (R Z5289 u102 102) u124 124),Z1063,Z1063⟩,⟨(R u107 Z1819 107),Z5859,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2628,(R (R (R Z7359 u16 16) u28 28) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z188 u72 72),(R Z4258 u87 87),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u8 Z1211 8),(R Z5419 u87 87),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2041,(R Z6550 u28 28),Z2041,Z2041⟩,⟨Z2827,Z7458,Z2827,Z2827⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4688 u62 62) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1408,(R (R (R Z5570 u62 62) u87 87) u126 126),Z1408,Z1408⟩,⟨(R u107 Z2227 107),Z6869,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7665,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z883,Z5028,Z883,Z883⟩,⟨Z1585,(R (R (R Z5750 u62 62) u124 124) u126 126),Z1585,Z1585⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7258,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3818,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1104,(R Z5331 u87 87),Z1104,Z1104⟩,⟨Z1864,Z6010,Z1864,Z1864⟩,⟨(R Z2675 u124 124),(R (R Z7378 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),Z4356,(R (R (R u70 Z296 70) u72 72) u102 102),(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨(R Z1249 u87 87),(R (R (R Z5486 u62 62) u102 102) u126 126),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2060,(R (R Z6764 u16 16) u80 80),Z2060,Z2060⟩,⟨Z2853,Z7533,Z2853,Z2853⟩⟩,⟨⟨Z599,Z4921,Z599,Z599⟩,⟨Z1467,Z5656,Z1467,Z1467⟩,⟨(R u43 Z2244 43),Z7069,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3237,Z7707,Z3237,Z3237⟩⟩,⟨⟨Z970,(R (R (R Z5054 u62 62) u124 124) u126 126),Z970,Z970⟩,⟨Z1611,(R Z5767 u102 102),Z1611,Z1611⟩,⟨(R u113 Z2506 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u70 Z1135 70),(R (R Z5371 u62 62) u126 126),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1886,(R (R (R Z6254 u16 16) u28 28) u80 80),Z1886,Z1886⟩,⟨(R u113 Z2726 113),Z7406,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4496,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u26 Z1312 26),(R (R Z5524 u87 87) u102 102),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R (R Z2099 u72 72) u102 102),Z6781,(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨(R u128 Z2884 128),Z7598,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4949 u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1506,(R Z5686 u102 102),Z1506,Z1506⟩,⟨(R u45 Z2299 45),Z7168,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 (R (R Z3316 u124 124) u126 126) 128),Z7771,(R u128 (R (R Z3316 u124 124) u126 126) 128),(R u128 (R (R Z3316 u124 124) u126 126) 128)⟩⟩,⟨⟨Z1001,(R Z5224 u87 87),Z1001,Z1001⟩,⟨Z1652,(R (R (R Z5794 u62 62) u102 102) u126 126),Z1652,Z1652⟩,⟨(R u49 Z2523 49),(R (R Z7321 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4108,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1161,(R Z5393 u102 102),Z1161,Z1161⟩,⟨(R Z1969 u6 6),Z6308,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2792,Z7430,Z2792,Z2792⟩⟩,⟨⟨(R u26 Z473 26),Z4596,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R Z1383 u28 28),(R Z5545 u87 87),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2197,Z6822,Z2197,Z2197⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z7646 u28 28),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4999 u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u78 Z1553 78),(R (R Z5715 u62 62) u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2321 109),(R Z7192 u28 28),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3403,Z7798,Z3403,Z3403⟩⟩,⟨⟨Z1028,Z5267,Z1028,Z1028⟩,⟨Z1742,(R Z5831 u102 102),Z1742,Z1742⟩,⟨(R u113 Z2556 113),(R (R Z7339 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1077,Z5297,Z1077,Z1077⟩,⟨Z1837,(R (R Z5864 u62 62) u126 126),Z1837,Z1837⟩,⟨Z2647,(R (R Z7364 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R Z193 u72 72),Z4274,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u8 Z1215 8),(R (R Z5428 u87 87) u124 124),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2047,Z6574,Z2047,Z2047⟩,⟨(R Z2836 u87 87),Z7479,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4701 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1412,(R (R (R Z5575 u62 62) u87 87) u126 126),Z1412,Z1412⟩,⟨(R u107 Z2232 107),(R (R Z7055 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3121 45),Z7678,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z922,(R (R (R Z5034 u62 62) u102 102) u126 126),Z922,Z922⟩,⟨Z1589,Z5755,Z1589,Z1589⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7285,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1113,(R Z5335 u87 87),Z1113,Z1113⟩,⟨Z1874,Z6174,Z1874,Z1874⟩,⟨(R Z2680 u124 124),(R (R Z7384 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u8 Z308 8),Z4368,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1253 u72 72),(R (R Z5492 u62 62) u126 126),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u8 Z2064 8),(R (R Z6768 u16 16) u80 80),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2865 u64 64),(R Z7568 u28 28),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z611,Z4928,Z611,Z611⟩,⟨Z1487,(R (R Z5661 u62 62) u126 126),Z1487,Z1487⟩,⟨(R u43 Z2248 43),Z7098,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u128 Z3242 128),(R Z7737 u28 28),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R Z983 u87 87),Z5197,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1620 u87 87),Z5773,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u113 Z2510 113),(R (R Z7308 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u70 Z1141 70),Z5376,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1890,(R (R Z6264 u16 16) u80 80),Z1890,Z1890⟩,⟨(R Z2756 u62 62),Z7414,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),(R Z4542 u124 124),(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨(R u26 Z1316 26),(R (R (R Z5530 u62 62) u87 87) u126 126),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6789,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u113 Z2924 113),Z7602,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4964 u62 62) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1514,Z5694,Z1514,Z1514⟩,⟨(R u45 Z2306 45),(R (R Z7176 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3328,Z7777,Z3328,Z3328⟩⟩,⟨⟨(R Z1015 u28 28),(R Z5230 u87 87),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u128 Z1660 128),(R (R Z5809 u62 62) u126 126),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u49 Z2527 49),(R (R Z7325 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4118,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1165,Z5398,Z1165,Z1165⟩,⟨Z2018,Z6332,Z2018,Z2018⟩,⟨Z2804,Z7440,Z2804,Z2804⟩⟩,⟨⟨(R u78 Z496 78),(R Z4630 u102 102),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1389,(R Z5550 u87 87),Z1389,Z1389⟩,⟨Z2203,(R Z6843 u28 28),Z2203,Z2203⟩,⟨(R u43 Z3007 43),(R Z7650 u28 28),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5010 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1573,(R Z5722 u124 124),Z1573,Z1573⟩,⟨(R u109 Z2325 109),Z7215,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3436,Z7813,Z3436,Z3436⟩⟩,⟨⟨Z1032,Z5271,Z1032,Z1032⟩,⟨Z1771,(R (R Z5841 u62 62) u126 126),Z1771,Z1771⟩,⟨(R u49 Z2576 49),(R (R Z7344 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3794,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1093,(R (R Z5305 u62 62) u126 126),Z1093,Z1093⟩,⟨Z1849,(R (R (R Z5869 u62 62) u124 124) u126 126),Z1849,Z1849⟩,⟨Z2652,(R (R Z7368 u16 16) u80 80),Z2652,Z2652⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4298,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u8 Z1220 8),(R Z5456 u102 102),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2051,Z6735,Z2051,Z2051⟩,⟨Z2840,(R Z7502 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4708,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1456,(R (R Z5581 u87 87) u124 124),Z1456,Z1456⟩,⟨(R u107 Z2236 107),(R (R Z7059 u16 16) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3150 109),Z7683,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z933 u90 90),Z5042,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1594,(R (R Z5759 u62 62) u126 126),Z1594,Z1594⟩,⟨(R Z2456 u64 64),(R (R Z7295 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1126,(R Z5339 u87 87),Z1126,Z1126⟩,⟨Z1878,(R (R Z6234 u16 16) u80 80),Z1878,Z1878⟩,⟨(R u113 Z2708 113),(R (R Z7389 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z341,(R Z4408 u87 87),Z341,Z341⟩,⟨Z1292,(R Z5503 u124 124),Z1292,Z1292⟩,⟨(R u8 Z2068 8),(R (R Z6772 u16 16) u80 80),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u128 Z2871 128),Z7573,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z615,(R Z4934 u124 124),Z615,Z615⟩,⟨Z1494,Z5668,Z1494,Z1494⟩,⟨(R u43 Z2252 43),Z7115,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u128 Z3298 128),(R Z7746 u28 28),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R Z988 u87 87),Z5203,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1624 u87 87),(R Z5780 u124 124),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2514 113),(R (R Z7312 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3882,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1151,(R Z5382 u102 102),Z1151,Z1151⟩,⟨(R u109 Z1930 109),(R (R Z6280 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2781 u102 102) u126 126),Z7419,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z429,Z4554,Z429,Z429⟩,⟨(R u26 Z1326 26),(R Z5537 u87 87),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6801,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2942,Z7623,Z2942,Z2942⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R Z4971 u87 87) u102 102),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1518,(R (R Z5700 u62 62) u126 126),Z1518,Z1518⟩,⟨(R u45 Z2311 45),(R (R Z7180 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3357,Z7783,Z3357,Z3357⟩⟩,⟨⟨Z1020,Z5247,Z1020,Z1020⟩,⟨(R u128 Z1669 128),(R (R Z5816 u62 62) u126 126),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u49 Z2532 49),(R (R Z7330 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3653⟩⟩,⟨⟨⟨Z161,Z4236,Z161,Z161⟩,⟨Z1201,(R (R Z5406 u62 62) u126 126),Z1201,Z1201⟩,⟨Z2023,Z6384,Z2023,Z2023⟩,⟨Z2810,(R Z7449 u28 28),Z2810,Z2810⟩⟩,⟨⟨(R Z509 u90 90),(R (R (R Z4644 u62 62) u102 102) u126 126),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1393,(R Z5558 u87 87),Z1393,Z1393⟩,⟨(R u43 Z2213 43),Z6850,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3037 107),Z7655,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z776,Z5016,Z776,Z776⟩,⟨Z1577,(R (R Z5736 u62 62) u126 126),Z1577,Z1577⟩,⟨Z2329,Z7234,Z2329,Z2329⟩,⟨Z3463,Z7837,Z3463,Z3463⟩⟩,⟨⟨Z1036,(R (R Z5275 u62 62) u126 126),Z1036,Z1036⟩,⟨(R Z1779 u102 102),(R (R Z5848 u62 62) u126 126),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2603 113),(R (R Z7349 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3810,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1097,(R (R Z5325 u62 62) u126 126),Z1097,Z1097⟩,⟨Z1858,Z5972,Z1858,Z1858⟩,⟨Z2666,(R (R Z7373 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z237 65),(R Z4340 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1240,(R (R Z5479 u62 62) u126 126),Z1240,Z1240⟩,⟨(R u8 Z2056 8),Z6743,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2846,(R Z7522 u28 28),Z2846,Z2846⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (R Z4722 u62 62) u124 124) u126 126),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z5585 u87 87) u124 124),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2240 107),(R (R Z7063 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3232 u64 64),(R Z7694 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z958,Z5047,Z958,Z958⟩,⟨Z1604,(R Z5763 u102 102),Z1604,Z1604⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7299 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u70 Z1131 70),Z5364,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1882,(R (R Z6246 u16 16) u80 80),Z1882,Z1882⟩,⟨(R u113 Z2718 113),(R (R Z7395 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4418 u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1302 u90 90),(R Z5507 u124 124),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2083,(R (R Z6776 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u128 Z2877 128),(R Z7588 u28 28),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u45 Z634 45),Z4942,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1500,Z5676,Z1500,Z1500⟩,⟨(R u107 Z2273 107),Z7140,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u128 (R (R Z3311 u124 124) u126 126) 128),(R Z7759 u28 28),(R u128 (R (R Z3311 u124 124) u126 126) 128),(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩⟩,⟨⟨Z993,Z5218,Z993,Z993⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z5786 u62 62) u124 124) u126 126),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z7316 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1155,(R (R Z5388 u62 62) u126 126),Z1155,Z1155⟩,⟨Z1955,Z6296,Z1955,Z1955⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7424 u28 28),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z455,(R Z4578 u124 124),Z455,Z455⟩,⟨Z1360,(R Z5541 u87 87),Z1360,Z1360⟩,⟨Z2176,Z6814,Z2176,Z2176⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7639,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z724,(R Z4978 u87 87),Z724,Z724⟩,⟨(R u26 Z1530 26),(R (R Z5707 u62 62) u126 126),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2316 109),(R (R Z7186 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3394,Z7791,Z3394,Z3394⟩⟩,⟨⟨Z1024,Z5257,Z1024,Z1024⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5826 u62 62) u102 102) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z7335 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3675⟩⟩,⟨⟨⟨Z177,(R (R Z4247 u62 62) u126 126),Z177,Z177⟩,⟨(R u8 Z1207 8),(R (R Z5413 u62 62) u126 126),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2032,Z6482,Z2032,Z2032⟩,⟨Z2816,Z7454,Z2816,Z2816⟩⟩,⟨⟨(R u43 Z531 43),Z4676,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1398,(R (R (R (R Z5564 u62 62) u87 87) u102 102) u126 126),Z1398,Z1398⟩,⟨(R u43 Z2223 43),Z6856,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3045 107),Z7661,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5021 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1581,(R Z5744 u124 124),Z1581,Z1581⟩,⟨(R u109 Z2356 109),Z7246,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3488⟩,⟨⟨Z1040,(R (R Z5283 u62 62) u126 126),Z1040,Z1040⟩,⟨(R u43 Z1789 43),(R Z5854 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2614 113),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3761,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1064,(R (R (R Z5290 u62 62) u102 102) u126 126),Z1064,Z1064⟩,⟨(R u107 Z1827 107),(R (R (R Z5860 u62 62) u124 124) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2639,(R (R (R Z7360 u16 16) u28 28) u80 80),Z2639,Z2639⟩⟩,⟨⟨(R Z189 u72 72),Z4266,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1212,(R Z5420 u87 87),Z1212,Z1212⟩,⟨Z2043,(R Z6554 u28 28),Z2043,Z2043⟩,⟨Z2830,Z7459,Z2830,Z2830⟩⟩,⟨⟨(R u107 Z551 107),Z4690,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1409,(R Z5572 u87 87),Z1409,Z1409⟩,⟨(R u107 Z2228 107),Z6879,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7673,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u26 Z894 26),(R Z5029 u102 102),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1586,(R Z5751 u124 124),Z1586,Z1586⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7262,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3820,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1106,(R (R Z5332 u87 87) u102 102),Z1106,Z1106⟩,⟨Z1867,Z6012,Z1867,Z1867⟩,⟨(R Z2676 u124 124),(R (R Z7379 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z300,(R (R Z4362 u62 62) u126 126),Z300,Z300⟩,⟨(R (R Z1250 u72 72) u87 87),(R Z5487 u102 102),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2061,(R (R Z6765 u16 16) u80 80),Z2061,Z2061⟩,⟨Z2856,Z7534,Z2856,Z2856⟩⟩,⟨⟨Z605,(R Z4923 u87 87),Z605,Z605⟩,⟨Z1468,Z5657,Z1468,Z1468⟩,⟨(R u43 Z2245 43),Z7073,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u128 Z3238 128),Z7708,(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩,⟨⟨Z971,(R Z5055 u124 124),Z971,Z971⟩,⟨Z1614,Z5769,Z1614,Z1614⟩,⟨(R u113 Z2507 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u70 Z1137 70),Z5372,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1887,(R (R (R Z6256 u16 16) u28 28) u80 80),Z1887,Z1887⟩,⟨Z2731,Z7411,Z2731,Z2731⟩⟩,⟨⟨(R u8 Z363 8),(R Z4502 u124 124),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u26 Z1313 26),(R Z5526 u87 87),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R (R Z2101 u72 72) u102 102),(R Z6783 u28 28),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨(R u128 Z2886 128),Z7599,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4950 u62 62) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1507,Z5688,Z1507,Z1507⟩,⟨(R u45 Z2300 45),(R (R Z7173 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3317,Z7772,Z3317,Z3317⟩⟩,⟨⟨Z1002,(R Z5225 u87 87),Z1002,Z1002⟩,⟨Z1653,Z5802,Z1653,Z1653⟩,⟨(R u49 Z2524 49),(R (R (R Z7322 u16 16) u28 28) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4110 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1162,(R (R Z5394 u102 102) u124 124),Z1162,Z1162⟩,⟨Z1996,(R Z6312 u28 28),Z1996,Z1996⟩,⟨Z2795,Z7432,Z2795,Z2795⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4614 u62 62) u126 126),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1385 u28 28),(R Z5546 u87 87),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2200,Z6823,Z2200,Z2200⟩,⟨Z2999,(R Z7647 u28 28),Z2999,Z2999⟩⟩,⟨⟨Z750,(R (R Z5000 u62 62) u126 126),Z750,Z750⟩,⟨(R u78 Z1559 78),Z5716,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2322 109),Z7193,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3432,Z7803,Z3432,Z3432⟩⟩,⟨⟨Z1029,Z5268,Z1029,Z1029⟩,⟨Z1754,(R (R (R Z5833 u62 62) u102 102) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2557 113),(R (R Z7340 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3765,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1089 u87 87),(R Z5300 u124 124),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1840,(R (R (R Z5866 u62 62) u124 124) u126 126),Z1840,Z1840⟩,⟨Z2648,(R (R Z7365 u16 16) u80 80),Z2648,Z2648⟩⟩,⟨⟨(R u1 Z206 1),(R Z4282 u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u8 Z1217 8),(R (R (R Z5429 u62 62) u87 87) u126 126),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2048,Z6590,Z2048,Z2048⟩,⟨(R Z2837 u87 87),Z7483,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4702 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1444,(R Z5577 u87 87),Z1444,Z1444⟩,⟨(R u107 Z2233 107),(R (R Z7056 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3143 109),Z7679,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z930 u90 90),(R Z5035 u102 102),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1590,Z5756,Z1590,Z1590⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7288,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1122,(R Z5336 u87 87),Z1122,Z1122⟩,⟨Z1875,Z6176,Z1875,Z1875⟩,⟨(R u49 Z2682 49),(R (R Z7385 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z309 8),(R Z4374 u87 87),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1254,Z5493,Z1254,Z1254⟩,⟨(R u8 Z2065 8),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2867,Z7569,Z2867,Z2867⟩⟩,⟨⟨(R Z612 u80 80),(R Z4929 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1488,Z5662,Z1488,Z1488⟩,⟨(R u43 Z2249 43),Z7103,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u128 Z3244 128),(R Z7738 u28 28),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R Z984 u87 87),Z5198,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1621,Z5775,Z1621,Z1621⟩,⟨(R u113 Z2511 113),(R (R Z7309 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1143,Z5377,Z1143,Z1143⟩,⟨(R u45 Z1892 45),(R (R Z6270 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2757,Z7415,Z2757,Z2757⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R Z4546 u62 62) u126 126),(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨(R u26 Z1317 26),(R Z5531 u87 87),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6794,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2928 113),Z7603,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4965,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1515,(R (R Z5696 u62 62) u126 126),Z1515,Z1515⟩,⟨(R u45 Z2307 45),(R (R Z7177 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3335,Z7779,Z3335,Z3335⟩⟩,⟨⟨Z1016,(R (R Z5232 u87 87) u124 124),Z1016,Z1016⟩,⟨Z1662,(R (R Z5812 u62 62) u126 126),Z1662,Z1662⟩,⟨(R u49 Z2528 49),(R (R Z7326 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4200 u87 87),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1166,(R (R Z5401 u62 62) u126 126),Z1166,Z1166⟩,⟨Z2020,Z6342,Z2020,Z2020⟩,⟨Z2807,Z7442,Z2807,Z2807⟩⟩,⟨⟨(R u78 Z498 78),(R Z4632 u102 102),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1390,(R Z5554 u87 87),Z1390,Z1390⟩,⟨Z2204,(R Z6846 u28 28),Z2204,Z2204⟩,⟨(R u43 Z3009 43),Z7652,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z773 u80 80),Z5011,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1574,(R (R Z5723 u62 62) u126 126),Z1574,Z1574⟩,⟨(R u109 Z2326 109),Z7223,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3437,Z7828,Z3437,Z3437⟩⟩,⟨⟨Z1033,Z5272,Z1033,Z1033⟩,⟨Z1772,Z5843,Z1772,Z1772⟩,⟨(R u49 Z2579 49),(R (R Z7345 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3795,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1094 u87 87),(R (R Z5308 u62 62) u126 126),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1850,(R (R Z5871 u62 62) u126 126),Z1850,Z1850⟩,⟨Z2660,(R (R Z7370 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4306 u62 62) u126 126),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u8 Z1221 8),(R Z5461 u124 124),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2052,Z6739,Z2052,Z2052⟩,⟨Z2841,Z7503,Z2841,Z2841⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4714 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1460 u90 90),(R (R (R Z5582 u62 62) u87 87) u126 126),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2237 107),(R (R Z7060 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3151 109),(R Z7688 u28 28),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z934 u90 90),Z5043,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1599,Z5760,Z1599,Z1599⟩,⟨(R Z2457 u16 16),(R (R Z7296 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3522⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3830,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1127 70),Z5352,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1879,(R (R Z6236 u16 16) u80 80),Z1879,Z1879⟩,⟨(R u113 Z2712 113),(R (R Z7390 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z344,(R (R Z4410 u87 87) u124 124),Z344,Z344⟩,⟨Z1293,(R (R Z5504 u62 62) u126 126),Z1293,Z1293⟩,⟨(R u8 Z2069 8),(R (R Z6773 u16 16) u80 80),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u128 Z2874 128),Z7574,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4935 u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1496,(R Z5669 u124 124),Z1496,Z1496⟩,⟨(R u107 Z2269 107),(R Z7135 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u128 Z3299 128),(R Z7754 u28 28),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨Z989,(R (R Z5206 u62 62) u126 126),Z989,Z989⟩,⟨Z1625,(R (R Z5781 u62 62) u126 126),Z1625,Z1625⟩,⟨(R u113 Z2515 113),(R (R Z7313 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1152,Z5384,Z1152,Z1152⟩,⟨(R u109 Z1931 109),(R (R Z6282 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2782 u126 126),Z7420,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4558 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1327 26),(R Z5538 u87 87),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2155,Z6806,Z2155,Z2155⟩,⟨Z2946,Z7627,Z2946,Z2946⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z4972 u87 87),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1519,(R (R Z5703 u62 62) u126 126),Z1519,Z1519⟩,⟨(R u109 Z2313 109),(R (R Z7182 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3359,Z7784,Z3359,Z3359⟩⟩,⟨⟨Z1021,Z5248,Z1021,Z1021⟩,⟨(R Z1672 u80 80),(R Z5818 u102 102),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2549 113),(R (R Z7332 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3654⟩⟩,⟨⟨⟨Z165,Z4240,Z165,Z165⟩,⟨Z1203,Z5408,Z1203,Z1203⟩,⟨Z2025,Z6474,Z2025,Z2025⟩,⟨Z2811,(R Z7450 u28 28),Z2811,Z2811⟩⟩,⟨⟨Z512,(R Z4648 u102 102),Z512,Z512⟩,⟨Z1394,(R (R Z5559 u87 87) u102 102),Z1394,Z1394⟩,⟨(R u43 Z2214 43),Z6851,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3041 107),Z7656,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5018 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1578,Z5738,Z1578,Z1578⟩,⟨(R u45 Z2330 45),Z7236,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3464,Z7843,Z3464,Z3464⟩⟩,⟨⟨Z1037,Z5276,Z1037,Z1037⟩,⟨(R Z1780 u102 102),(R (R (R Z5850 u62 62) u124 124) u126 126),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2604 113),(R (R Z7351 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3811,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1099,(R Z5328 u87 87),Z1099,Z1099⟩,⟨Z1859,Z5982,Z1859,Z1859⟩,⟨Z2667,(R (R Z7374 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z239 65),Z4342,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1242,(R Z5481 u102 102),Z1242,Z1242⟩,⟨Z2057,Z6745,Z2057,Z2057⟩,⟨Z2847,(R Z7523 u28 28),Z2847,Z2847⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (R Z4724 u62 62) u124 124) u126 126),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1464 u124 124),(R (R (R Z5586 u62 62) u87 87) u126 126),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2241 107),(R (R Z7064 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3234 u64 64),(R Z7695 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z959,(R Z5048 u124 124),Z959,Z959⟩,⟨Z1605,(R Z5764 u102 102),Z1605,Z1605⟩,⟨(R Z2483 u80 80),(R (R Z7300 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3547⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3859,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1132,Z5368,Z1132,Z1132⟩,⟨Z1883,(R (R Z6248 u16 16) u80 80),Z1883,Z1883⟩,⟨(R u113 Z2719 113),Z7399,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z4420 u87 87),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R Z1304 u90 90),(R (R Z5508 u62 62) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2092,(R (R Z6777 u16 16) u80 80),Z2092,Z2092⟩,⟨(R u128 Z2880 128),(R Z7592 u28 28),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4943,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1501,(R (R Z5678 u62 62) u126 126),Z1501,Z1501⟩,⟨(R u107 Z2275 107),Z7141,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u128 (R (R Z3312 u124 124) u126 126) 128),(R Z7761 u28 28),(R u128 (R (R Z3312 u124 124) u126 126) 128),(R u128 (R (R Z3312 u124 124) u126 126) 128)⟩⟩,⟨⟨Z995,(R (R Z5220 u62 62) u126 126),Z995,Z995⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5787 u124 124),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),(R (R Z7317 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4056,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1158,Z5389,Z1158,Z1158⟩,⟨(R Z1965 u6 6),Z6302,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R (R Z2786 u102 102) u126 126),Z7425,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z459,(R (R Z4582 u62 62) u126 126),Z459,Z459⟩,⟨Z1371,(R Z5542 u87 87),Z1371,Z1371⟩,⟨Z2177,Z6815,Z2177,Z2177⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7641,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z746 u16 16),Z4992,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1543 u14 14) u62 62),(R Z5709 u102 102),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u109 Z2317 109),Z7189,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3395,Z7792,Z3395,Z3395⟩⟩,⟨⟨Z1025,Z5258,Z1025,Z1025⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5828 u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z7336 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3680⟩⟩,⟨⟨⟨Z181,(R (R Z4248 u62 62) u126 126),Z181,Z181⟩,⟨Z1208,Z5414,Z1208,Z1208⟩,⟨Z2034,Z6486,Z2034,Z2034⟩,⟨Z2818,Z7455,Z2818,Z2818⟩⟩,⟨⟨(R u107 Z542 107),Z4678,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1399,(R (R Z5565 u87 87) u102 102),Z1399,Z1399⟩,⟨(R u43 Z2224 43),Z6857,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3047 u124 124),Z7662,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5023,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1582,(R (R Z5745 u62 62) u126 126),Z1582,Z1582⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7248 u28 28),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3489⟩,⟨⟨Z1041,Z5284,Z1041,Z1041⟩,⟨Z1807,(R (R Z5855 u62 62) u126 126),Z1807,Z1807⟩,⟨(R u113 Z2616 113),(R (R (R Z7356 u16 16) u28 28) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3762,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1065,(R Z5295 u124 124),Z1065,Z1065⟩,⟨(R u107 Z1828 107),(R Z5861 u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2645,(R (R Z7362 u16 16) u80 80),Z2645,Z2645⟩⟩,⟨⟨(R Z190 u72 72),Z4268,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u8 Z1213 8),(R Z5424 u87 87),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2044,(R Z6562 u28 28),Z2044,Z2044⟩,⟨Z2834,Z7464,Z2834,Z2834⟩⟩,⟨⟨(R u107 Z554 107),Z4692,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1410,(R Z5573 u87 87),Z1410,Z1410⟩,⟨(R u107 Z2229 107),(R (R Z7053 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7674,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z906,(R Z5031 u102 102),Z906,Z906⟩,⟨Z1587,(R (R Z5752 u62 62) u126 126),Z1587,Z1587⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7263,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3821,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,(R Z5333 u87 87),Z1108,Z1108⟩,⟨Z1869,(R (R Z6170 u16 16) u80 80),Z1869,Z1869⟩,⟨(R Z2678 u124 124),(R (R Z7381 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u8 Z304 8),(R (R Z4364 u62 62) u126 126),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R (R Z1251 u72 72) u87 87),Z5490,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u8 Z2062 8),(R (R Z6766 u16 16) u80 80),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2859,Z7536,Z2859,Z2859⟩⟩,⟨⟨Z606,Z4925,Z606,Z606⟩,⟨Z1471,Z5659,Z1471,Z1471⟩,⟨(R u43 Z2246 43),Z7078,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u128 Z3239 128),(R Z7733 u28 28),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨Z972,(R (R Z5056 u62 62) u126 126),Z972,Z972⟩,⟨Z1617,(R Z5771 u124 124),Z1617,Z1617⟩,⟨(R u113 Z2508 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u70 Z1138 70),Z5373,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1888,(R (R Z6258 u16 16) u80 80),Z1888,Z1888⟩,⟨Z2734,Z7412,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z372 8),(R (R Z4506 u62 62) u126 126),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u26 Z1314 26),(R Z5527 u87 87),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6784,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2889,Z7600,Z2889,Z2889⟩⟩,⟨⟨(R u109 Z660 109),Z4951,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1510,(R (R Z5691 u62 62) u126 126),Z1510,Z1510⟩,⟨(R u45 Z2301 45),(R (R Z7174 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3322,Z7774,Z3322,Z3322⟩⟩,⟨⟨Z1005,(R Z5226 u87 87),Z1005,Z1005⟩,⟨(R u128 Z1655 128),Z5803,(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u49 Z2525 49),(R (R Z7323 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3633⟩⟩,⟨⟨⟨Z139,(R (R Z4114 u62 62) u126 126),Z139,Z139⟩,⟨Z1163,(R (R (R Z5395 u62 62) u102 102) u126 126),Z1163,Z1163⟩,⟨Z2006,Z6314,Z2006,Z2006⟩,⟨Z2796,(R Z7434 u28 28),Z2796,Z2796⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4616 u62 62) u126 126),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1387,(R (R Z5548 u87 87) u124 124),Z1387,Z1387⟩,⟨Z2201,Z6824,Z2201,Z2201⟩,⟨(R u43 Z3002 43),(R Z7648 u28 28),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z764,Z5001,Z764,Z764⟩,⟨(R (R Z1567 u90 90) u126 126),Z5720,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2323 109),Z7198,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3433,Z7806,Z3433,Z3433⟩⟩,⟨⟨Z1030,(R Z5269 u102 102),Z1030,Z1030⟩,⟨Z1755,(R (R (R (R Z5835 u62 62) u102 102) u124 124) u126 126),Z1755,Z1755⟩,⟨(R u113 Z2558 113),(R (R Z7341 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1090 u87 87),(R (R Z5301 u62 62) u126 126),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1843,(R Z5867 u124 124),Z1843,Z1843⟩,⟨Z2650,(R (R Z7366 u16 16) u80 80),Z2650,Z2650⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4294,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u8 Z1218 8),(R Z5446 u102 102),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2049,Z6694,Z2049,Z2049⟩,⟨(R Z2838 u87 87),Z7484,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z559,(R (R Z4703 u62 62) u126 126),Z559,Z559⟩,⟨Z1445,(R (R Z5578 u87 87) u124 124),Z1445,Z1445⟩,⟨(R u107 Z2234 107),(R (R Z7057 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3145 109),Z7680,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z931 u90 90),(R Z5039 u124 124),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1591,Z5757,Z1591,Z1591⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7293 u16 16) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3826,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u70 Z1124 70),(R (R Z5337 u87 87) u124 124),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1876,(R Z6196 u28 28),Z1876,Z1876⟩,⟨(R u49 Z2688 49),(R (R Z7386 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z310 8),(R Z4382 u87 87),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u26 Z1255 26),(R (R Z5497 u62 62) u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2066,(R (R Z6770 u16 16) u80 80),Z2066,Z2066⟩,⟨(R u128 Z2868 128),Z7570,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R Z613 u80 80),Z4930,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1489,(R Z5664 u102 102),Z1489,Z1489⟩,⟨(R u43 Z2250 43),Z7109,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u128 Z3246 128),(R Z7739 u28 28),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R Z985 u87 87),Z5199,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1622 u87 87),(R (R Z5777 u62 62) u126 126),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u113 Z2512 113),(R (R (R Z7310 u16 16) u28 28) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1149,Z5378,Z1149,Z1149⟩,⟨(R u45 Z1898 45),(R (R Z6272 u16 16) u80 80),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2764,Z7417,Z2764,Z2764⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z4548 u62 62) u126 126),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u26 Z1324 26),(R Z5532 u87 87),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6796 u28 28),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2934 113),Z7608,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4969 u87 87),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1516,Z5698,Z1516,Z1516⟩,⟨(R u45 Z2309 45),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3337,Z7780,Z3337,Z3337⟩⟩,⟨⟨Z1017,(R (R (R Z5233 u62 62) u87 87) u126 126),Z1017,Z1017⟩,⟨(R u128 Z1664 128),Z5813,(R u128 Z1664 128),(R u128 Z1664 128)⟩,⟨(R u49 Z2529 49),(R (R Z7327 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4206,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1167,Z5403,Z1167,Z1167⟩,⟨Z2021,Z6344,Z2021,Z2021⟩,⟨Z2808,(R Z7444 u28 28),Z2808,Z2808⟩⟩,⟨⟨Z500,(R Z4636 u102 102),Z500,Z500⟩,⟨Z1391,(R (R Z5556 u87 87) u124 124),Z1391,Z1391⟩,⟨Z2206,Z6848,Z2206,Z2206⟩,⟨(R u43 Z3015 43),Z7653,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z774 u80 80),Z5012,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1575,(R (R (R Z5730 u62 62) u102 102) u126 126),Z1575,Z1575⟩,⟨(R u109 Z2327 109),Z7227,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3439,Z7833,Z3439,Z3439⟩⟩,⟨⟨Z1034,Z5273,Z1034,Z1034⟩,⟨Z1773,(R Z5844 u124 124),Z1773,Z1773⟩,⟨(R u49 Z2588 49),(R (R Z7347 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R (R (R Z5310 u62 62) u124 124) u126 126),Z1095,Z1095⟩,⟨Z1853,(R (R (R Z5872 u62 62) u124 124) u126 126),Z1853,Z1853⟩,⟨Z2661,(R (R Z7371 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4308 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1223,(R (R Z5462 u62 62) u126 126),Z1223,Z1223⟩,⟨(R u8 Z2053 8),Z6740,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2843,Z7507,Z2843,Z2843⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4716 u62 62) u126 126),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5583 u87 87),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2238 107),(R (R Z7061 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3153 u126 126),(R Z7689 u28 28),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z941,(R Z5044 u124 124),Z941,Z941⟩,⟨Z1601,(R Z5761 u102 102),Z1601,Z1601⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7297 u16 16) u28 28) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3831,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1128,(R (R Z5361 u62 62) u126 126),Z1128,Z1128⟩,⟨Z1880,(R (R Z6242 u16 16) u80 80),Z1880,Z1880⟩,⟨(R u113 Z2713 113),(R (R Z7392 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R (R Z4414 u62 62) u87 87) u126 126),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1296,Z5505,Z1296,Z1296⟩,⟨Z2080,(R (R Z6774 u16 16) u80 80),Z2080,Z2080⟩,⟨(R u128 Z2875 128),Z7576,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R Z617 u80 80),Z4936,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1497,(R (R Z5670 u62 62) u126 126),Z1497,Z1497⟩,⟨(R u107 Z2270 107),Z7138,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u128 Z3300 128),(R Z7755 u28 28),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z990,Z5207,Z990,Z990⟩,⟨Z1627,(R (R Z5784 u62 62) u126 126),Z1627,Z1627⟩,⟨(R u113 Z2516 113),(R (R Z7314 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1153,Z5385,Z1153,Z1153⟩,⟨(R Z1939 u102 102),(R (R Z6286 u16 16) u80 80),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R Z2783 u102 102),Z7421,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u65 Z440 65),Z4566,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u26 Z1330 26) u28 28),(R (R Z5539 u87 87) u124 124),(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨Z2174,Z6809,Z2174,Z2174⟩,⟨(R u26 Z2962 26),Z7628,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (R Z4976 u87 87) u124 124),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R u26 Z1520 26),Z5704,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2314 109),(R (R Z7183 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3392,Z7787,Z3392,Z3392⟩⟩,⟨⟨Z1022,(R Z5250 u102 102),Z1022,Z1022⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5819 u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2550 113),(R (R (R Z7333 u16 16) u28 28) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3656⟩⟩,⟨⟨⟨Z175,(R (R Z4245 u62 62) u126 126),Z175,Z175⟩,⟨(R u8 Z1204 8),(R Z5409 u124 124),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2026,Z6476,Z2026,Z2026⟩,⟨Z2812,(R Z7451 u28 28),Z2812,Z2812⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4666 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1395,(R (R Z5561 u87 87) u102 102),Z1395,Z1395⟩,⟨(R u43 Z2221 43),Z6852,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 Z3042 107),Z7657,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5019 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1579,(R Z5740 u124 124),Z1579,Z1579⟩,⟨(R u45 Z2331 45),(R Z7238 u28 28),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3465,Z7846,Z3465,Z3465⟩⟩,⟨⟨Z1038,(R Z5277 u102 102),Z1038,Z1038⟩,⟨(R Z1782 u102 102),(R Z5851 u124 124),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2605 113),(R (R (R Z7353 u16 16) u28 28) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3813,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1100,(R Z5329 u87 87),Z1100,Z1100⟩,⟨Z1862,Z5984,Z1862,Z1862⟩,⟨Z2670,(R (R Z7375 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4344,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1245,(R Z5484 u102 102),Z1245,Z1245⟩,⟨(R u8 Z2058 8),Z6746,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2850,(R Z7526 u28 28),Z2850,Z2850⟩⟩,⟨⟨Z593,(R (R Z4730 u62 62) u126 126),Z593,Z593⟩,⟨(R (R Z1465 u90 90) u124 124),Z5653,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨Z2242,(R (R Z7065 u16 16) u80 80),Z2242,Z2242⟩,⟨(R Z3235 u64 64),Z7701,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z960,(R (R Z5049 u62 62) u126 126),Z960,Z960⟩,⟨Z1608,(R (R Z5765 u102 102) u124 124),Z1608,Z1608⟩,⟨(R u49 Z2495 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3563⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3860,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1133 70),Z5369,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1884,(R (R Z6250 u16 16) u80 80),Z1884,Z1884⟩,⟨(R u113 Z2720 113),(R Z7401 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4470,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R Z1305 u90 90),(R Z5521 u87 87),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R (R Z2097 u72 72) u102 102),Z6779,(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨(R u128 Z2881 128),(R Z7593 u28 28),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4944 u102 102),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1503,(R Z5682 u102 102),Z1503,Z1503⟩,⟨(R u107 Z2277 107),Z7142,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u128 (R (R Z3313 u124 124) u126 126) 128),(R Z7763 u28 28),(R u128 (R (R Z3313 u124 124) u126 126) 128),(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩⟩,⟨⟨Z996,Z5221,Z996,Z996⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5788 u62 62) u126 126),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z7318 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4092 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1159,(R Z5390 u102 102),Z1159,Z1159⟩,⟨(R Z1966 u6 6),Z6304,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2787,Z7428,Z2787,Z2787⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z4584 u62 62) u126 126),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R Z1381 u28 28),(R (R Z5543 u87 87) u102 102),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2178,(R Z6819 u28 28),Z2178,Z2178⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7643 u28 28),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4994 u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1547,Z5712,Z1547,Z1547⟩,⟨(R u109 Z2319 109),Z7190,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3399,Z7794,Z3399,Z3399⟩⟩,⟨⟨Z1026,(R Z5265 u124 124),Z1026,Z1026⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5829 u102 102) u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z7337 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3682⟩⟩,⟨⟨⟨Z182,Z4250,Z182,Z182⟩,⟨(R u8 Z1209 8),(R (R (R Z5415 u62 62) u124 124) u126 126),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2035,Z6518,Z2035,Z2035⟩,⟨Z2819,Z7456,Z2819,Z2819⟩⟩,⟨⟨(R u107 Z545 107),Z4680,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1401,(R Z5567 u87 87),Z1401,Z1401⟩,⟨(R u43 Z2225 43),Z6858,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3073 u64 64),Z7663,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5026 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1583,(R Z5747 u124 124),Z1583,Z1583⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7249 u28 28),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3491⟩,⟨⟨Z1042,(R Z5285 u102 102),Z1042,Z1042⟩,⟨(R u107 Z1815 107),Z5856,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2617 113),(R (R (R Z7357 u16 16) u28 28) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,(R (R Z5296 u62 62) u126 126),Z1076,Z1076⟩,⟨Z1833,(R (R Z5862 u62 62) u126 126),Z1833,Z1833⟩,⟨Z2646,(R (R Z7363 u16 16) u80 80),Z2646,Z2646⟩⟩,⟨⟨(R Z192 u72 72),Z4270,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1214,(R Z5426 u87 87),Z1214,Z1214⟩,⟨Z2046,(R Z6564 u28 28),Z2046,Z2046⟩,⟨(R Z2835 u87 87),Z7475,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u107 Z556 107),Z4696,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1411,(R (R Z5574 u87 87) u124 124),Z1411,Z1411⟩,⟨(R u107 Z2230 107),(R (R Z7054 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3105,Z7675,Z3105,Z3105⟩⟩,⟨⟨Z921,(R (R Z5033 u102 102) u124 124),Z921,Z921⟩,⟨Z1588,(R Z5753 u102 102),Z1588,Z1588⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7267,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1110,(R Z5334 u87 87),Z1110,Z1110⟩,⟨Z1870,(R (R Z6172 u16 16) u80 80),Z1870,Z1870⟩,⟨(R Z2679 u124 124),(R (R Z7383 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u8 Z305 8),Z4366,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5491 u124 124),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2063,(R (R Z6767 u16 16) u80 80),Z2063,Z2063⟩,⟨(R Z2864 u64 64),Z7567,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z607,Z4927,Z607,Z607⟩,⟨Z1477,(R Z5660 u124 124),Z1477,Z1477⟩,⟨(R u43 Z2247 43),Z7086,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u128 Z3241 128),(R Z7736 u28 28),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨Z982,(R Z5194 u87 87),Z982,Z982⟩,⟨(R Z1619 u87 87),(R (R Z5772 u62 62) u126 126),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2509 113),(R (R Z7307 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3575⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨(R u70 Z1140 70),(R Z5374 u102 102),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1889,(R (R Z6260 u16 16) u80 80),Z1889,Z1889⟩,⟨Z2750,(R Z7413 u28 28),Z2750,Z2750⟩⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R Z4508 u62 62) u126 126),(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨(R u26 Z1315 26),(R Z5528 u87 87),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6788,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u113 Z2921 113),Z7601,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4958 u102 102),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1513,Z5693,Z1513,Z1513⟩,⟨(R u45 Z2305 45),(R (R Z7175 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3325,Z7776,Z3325,Z3325⟩⟩,⟨⟨Z1008,(R Z5229 u87 87),Z1008,Z1008⟩,⟨(R u128 Z1658 128),(R (R Z5805 u62 62) u126 126),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u49 Z2526 49),(R (R Z7324 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3635⟩⟩,⟨⟨⟨Z141,(R (R Z4116 u62 62) u126 126),Z141,Z141⟩,⟨Z1164,(R Z5396 u102 102),Z1164,Z1164⟩,⟨Z2017,Z6330,Z2017,Z2017⟩,⟨Z2797,Z7435,Z2797,Z2797⟩⟩,⟨⟨(R u78 Z492 78),(R Z4624 u102 102),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1388,(R (R (R Z5549 u62 62) u87 87) u126 126),Z1388,Z1388⟩,⟨Z2202,(R Z6841 u28 28),Z2202,Z2202⟩,⟨(R u43 Z3005 43),(R Z7649 u28 28),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z767,(R Z5009 u124 124),Z767,Z767⟩,⟨Z1572,Z5721,Z1572,Z1572⟩,⟨(R u109 Z2324 109),Z7200,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3434,Z7810,Z3434,Z3434⟩⟩,⟨⟨Z1031,Z5270,Z1031,Z1031⟩,⟨Z1756,(R (R (R Z5837 u62 62) u102 102) u126 126),Z1756,Z1756⟩,⟨Z2574,(R (R (R Z7343 u16 16) u28 28) u80 80),Z2574,Z2574⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3793,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1091 u87 87),Z5302,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1847,(R (R Z5868 u62 62) u126 126),Z1847,Z1847⟩,⟨Z2651,(R (R Z7367 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4296,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1219,(R (R Z5452 u62 62) u126 126),Z1219,Z1219⟩,⟨Z2050,(R (R Z6732 u16 16) u80 80),Z2050,Z2050⟩,⟨(R Z2839 u87 87),Z7497,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z565,(R (R Z4704 u62 62) u126 126),Z565,Z565⟩,⟨Z1447,(R (R (R Z5579 u62 62) u87 87) u126 126),Z1447,Z1447⟩,⟨(R u107 Z2235 107),(R (R (R Z7058 u16 16) u28 28) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3147 109),Z7682,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z932,(R (R Z5040 u62 62) u126 126),Z932,Z932⟩,⟨Z1592,(R Z5758 u124 124),Z1592,Z1592⟩,⟨Z2435,(R (R Z7294 u16 16) u80 80),Z2435,Z2435⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3828,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1125,(R (R (R Z5338 u62 62) u87 87) u126 126),Z1125,Z1125⟩,⟨Z1877,Z6218,Z1877,Z1877⟩,⟨(R u49 Z2694 49),(R (R Z7388 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z314,(R Z4404 u87 87),Z314,Z314⟩,⟨Z1270,(R (R Z5501 u62 62) u126 126),Z1270,Z1270⟩,⟨(R u8 Z2067 8),(R (R Z6771 u16 16) u80 80),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2869,Z7572,Z2869,Z2869⟩⟩,⟨⟨(R Z614 u80 80),Z4932,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1493,Z5666,Z1493,Z1493⟩,⟨(R u43 Z2251 43),Z7112,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3263,(R Z7743 u28 28),Z3263,Z3263⟩⟩,⟨⟨Z986,(R Z5200 u102 102),Z986,Z986⟩,⟨(R Z1623 u87 87),Z5779,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2513 113),(R (R Z7311 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1150,(R (R Z5380 u62 62) u126 126),Z1150,Z1150⟩,⟨(R u45 Z1899 45),(R (R Z6278 u16 16) u80 80),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2773,Z7418,Z2773,Z2773⟩⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),Z4550,(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨(R u26 Z1325 26),(R Z5533 u87 87),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6797,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2937 113),Z7619,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R Z4970 u87 87),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1517,(R Z5699 u124 124),Z1517,Z1517⟩,⟨(R u45 Z2310 45),(R (R Z7179 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3339,Z7782,Z3339,Z3339⟩⟩,⟨⟨Z1018,(R Z5234 u87 87),Z1018,Z1018⟩,⟨(R u128 Z1666 128),(R (R (R Z5814 u62 62) u124 124) u126 126),(R u128 Z1666 128),(R u128 Z1666 128)⟩,⟨(R u49 Z2530 49),(R (R Z7328 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3652⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4208,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1168,Z5404,Z1168,Z1168⟩,⟨Z2022,Z6356,Z2022,Z2022⟩,⟨Z2809,(R Z7448 u28 28),Z2809,Z2809⟩⟩,⟨⟨(R u78 Z503 78),(R (R (R Z4642 u62 62) u102 102) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1392,(R (R (R Z5557 u62 62) u87 87) u126 126),Z1392,Z1392⟩,⟨(R u43 Z2212 43),Z6849,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3018 43),Z7654,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z775 u80 80),(R Z5013 u102 102),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1576,(R Z5735 u124 124),Z1576,Z1576⟩,⟨(R u109 Z2328 109),Z7229,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3460,Z7834,Z3460,Z3460⟩⟩,⟨⟨Z1035,(R Z5274 u124 124),Z1035,Z1035⟩,⟨(R Z1778 u102 102),(R (R Z5845 u62 62) u126 126),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2602 113),(R (R Z7348 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3800,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1096,(R (R Z5312 u62 62) u126 126),Z1096,Z1096⟩,⟨Z1856,Z5970,Z1856,Z1856⟩,⟨Z2664,(R (R Z7372 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z233 65),(R Z4338 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1238,(R (R Z5471 u62 62) u126 126),Z1238,Z1238⟩,⟨Z2054,Z6742,Z2054,Z2054⟩,⟨Z2844,Z7514,Z2844,Z2844⟩⟩,⟨⟨(R Z589 u28 28),Z4720,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R (R (R Z5584 u62 62) u87 87) u124 124) u126 126),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2239 107),(R (R Z7062 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3211,(R Z7692 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z957,(R (R Z5045 u62 62) u126 126),Z957,Z957⟩,⟨Z1602,(R Z5762 u102 102),Z1602,Z1602⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7298 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u70 Z1129 70),Z5362,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1881,(R (R Z6244 u16 16) u80 80),Z1881,Z1881⟩,⟨(R u113 Z2714 113),(R (R Z7393 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z348 u72 72),(R (R (R Z4416 u62 62) u87 87) u126 126),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1301 u90 90),(R (R (R Z5506 u62 62) u124 124) u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2081,(R (R Z6775 u16 16) u80 80),Z2081,Z2081⟩,⟨Z2876,Z7584,Z2876,Z2876⟩⟩,⟨⟨Z618,(R Z4938 u87 87),Z618,Z618⟩,⟨Z1499,Z5671,Z1499,Z1499⟩,⟨(R u107 Z2272 107),Z7139,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u128 Z3310 128),(R Z7757 u28 28),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨Z992,Z5215,Z992,Z992⟩,⟨(R (R Z1647 u28 28) u64 64),Z5785,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z7315 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1154,(R Z5387 u124 124),Z1154,Z1154⟩,⟨Z1949,(R (R Z6288 u16 16) u80 80),Z1949,Z1949⟩,⟨(R (R Z2784 u102 102) u126 126),Z7423,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4574,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u26 Z1331 26) u28 28),(R (R (R Z5540 u62 62) u87 87) u126 126),(R (R u26 Z1331 26) u28 28),(R (R u26 Z1331 26) u28 28)⟩,⟨Z2175,Z6810,Z2175,Z2175⟩,⟨(R (R Z2993 u124 124) u126 126),Z7635,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R (R Z4977 u62 62) u87 87) u126 126),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u26 Z1524 26),(R (R (R Z5705 u62 62) u124 124) u126 126),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2315 109),(R (R Z7184 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3393,Z7788,Z3393,Z3393⟩⟩,⟨⟨Z1023,(R (R Z5256 u62 62) u126 126),Z1023,Z1023⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z5821 u62 62) u102 102) u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2551 113),(R (R Z7334 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3672⟩⟩,⟨⟨⟨Z176,(R (R Z4246 u62 62) u126 126),Z176,Z176⟩,⟨Z1206,(R (R Z5410 u62 62) u126 126),Z1206,Z1206⟩,⟨Z2029,Z6478,Z2029,Z2029⟩,⟨Z2815,Z7453,Z2815,Z2815⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4668 u62 62) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1397,(R (R (R Z5563 u87 87) u102 102) u124 124),Z1397,Z1397⟩,⟨(R u43 Z2222 43),Z6853,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3044 107),Z7658,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5020,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1580,(R (R Z5741 u62 62) u126 126),Z1580,Z1580⟩,⟨(R u45 Z2334 45),Z7239,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3467⟩,⟨⟨Z1039,(R Z5282 u124 124),Z1039,Z1039⟩,⟨Z1784,(R (R Z5852 u62 62) u126 126),Z1784,Z1784⟩,⟨(R u113 Z2613 113),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3817,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1102,(R Z5330 u87 87),Z1102,Z1102⟩,⟨Z1863,Z6006,Z1863,Z1863⟩,⟨Z2673,(R (R Z7377 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4354,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R (R Z1248 u72 72) u87 87),(R (R Z5485 u102 102) u124 124),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u8 Z2059 8),Z6755,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2852,Z7532,Z2852,Z2852⟩⟩,⟨⟨Z594,(R (R Z4732 u62 62) u126 126),Z594,Z594⟩,⟨Z1466,(R Z5655 u102 102),Z1466,Z1466⟩,⟨(R u43 Z2243 43),(R (R Z7066 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3236 u64 64),Z7703,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z962,(R (R Z5052 u62 62) u126 126),Z962,Z962⟩,⟨Z1610,(R (R (R Z5766 u62 62) u102 102) u126 126),Z1610,Z1610⟩,⟨(R u49 Z2505 49),(R (R Z7302 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3861,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1134,(R Z5370 u124 124),Z1134,Z1134⟩,⟨Z1885,(R (R Z6252 u16 16) u80 80),Z1885,Z1885⟩,⟨(R u113 Z2725 113),Z7402,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u8 Z359 8),Z4492,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1306,(R Z5522 u87 87),Z1306,Z1306⟩,⟨(R (R Z2098 u72 72) u102 102),Z6780,(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨(R u128 Z2883 128),Z7597,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4947,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1505,(R (R (R Z5685 u62 62) u102 102) u126 126),Z1505,Z1505⟩,⟨(R Z2294 u124 124),Z7156,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u128 (R Z3315 u124 124) 128),(R Z7764 u28 28),(R u128 (R Z3315 u124 124) 128),(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨Z999,(R Z5223 u87 87),Z999,Z999⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z5792 u102 102),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨Z2522,(R (R Z7320 u16 16) u80 80),Z2522,Z2522⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4104,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1160,(R Z5392 u102 102),Z1160,Z1160⟩,⟨(R Z1967 u6 6),Z6306,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2790,Z7429,Z2790,Z2790⟩⟩,⟨⟨Z463,(R Z4592 u102 102),Z463,Z463⟩,⟨(R Z1382 u28 28),(R Z5544 u87 87),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2179,Z6820,Z2179,Z2179⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7644 u28 28),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z748 u16 16),Z4998,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u78 Z1548 78),Z5713,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2320 109),Z7191,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3401,Z7797,Z3401,Z3401⟩⟩,⟨⟨Z1027,(R (R Z5266 u62 62) u126 126),Z1027,Z1027⟩,⟨Z1731,(R (R (R Z5830 u62 62) u102 102) u126 126),Z1731,Z1731⟩,⟨(R u113 Z2555 113),(R (R Z7338 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3683⟩⟩,⟨⟨⟨Z187,Z4252,Z187,Z187⟩,⟨Z1210,(R (R Z5417 u62 62) u126 126),Z1210,Z1210⟩,⟨Z2038,Z6526,Z2038,Z2038⟩,⟨Z2821,Z7457,Z2821,Z2821⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4686 u62 62) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1407,(R (R Z5569 u87 87) u124 124),Z1407,Z1407⟩,⟨(R u107 Z2226 107),Z6860,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7664,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5027 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1584,(R (R Z5748 u62 62) u126 126),Z1584,Z1584⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7255 u28 28),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3493⟩,⟨⟨Z1045,(R Z5287 u102 102),Z1045,Z1045⟩,⟨(R u107 Z1818 107),(R (R Z5858 u62 62) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2626,(R (R (R Z7358 u16 16) u28 28) u80 80),Z2626,Z2626⟩,Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33533 ok33533)
