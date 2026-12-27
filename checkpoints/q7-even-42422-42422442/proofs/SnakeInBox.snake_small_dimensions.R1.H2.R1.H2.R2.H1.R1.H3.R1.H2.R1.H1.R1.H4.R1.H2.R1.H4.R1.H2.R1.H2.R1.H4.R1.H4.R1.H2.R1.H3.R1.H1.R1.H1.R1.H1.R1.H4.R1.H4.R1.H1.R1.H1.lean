import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s12729 : Store4 := (node (node (node (node (node (lf 1106053) (lf 1531963) (lf 1080994218402152652) (lf 113262583201856)) (node (lf 113810124972175) (lf 12101532535097922191368) (lf 16846250171) (lf 801728703729385480)) (node (lf 10671579283) (lf 2023641) (lf 3260771) (lf 1044928582776586282)) (node (lf 59926403964941) (lf 8302034753247350751392) (lf 113260301500446) (lf 59926403964941))) (node (node (lf 11074183301) (lf 532525) (lf 1144046262788341966) (lf 1004399483054063624)) (node (lf 88520417976457) (lf 8707800064226900869260) (lf 3375385) (lf 96766150443016)) (node (lf 8191210140627843104910) (lf 729113) (lf 3408255) (lf 8707628904894762926116)) (node (lf 792728653582860428) (lf 15638241477) (lf 136350046027806) (lf 792728653582860428))) (node (node (lf 139273) (lf 140200551866551) (lf 9224480056519836713138) (lf 1004399484933111844)) (node (lf 14295408787) (lf 5436465169) (lf 3162419) (lf 90169349013516)) (node (lf 11611185285) (lf 1827037) (lf 131951059927056) (lf 8707746005082144538672)) (node (lf 131953275011216) (lf 16577781927) (lf 1523770) (lf 131953275011216))) (node (node (lf 13624500363) (lf 117111747289221) (lf 17114783927) (lf 14966833214)) (node (lf 1261021641035644936) (lf 102762974726248130400632900) (lf 3457359) (lf 738678309751390228)) (node (lf 7046733833) (lf 761941) (lf 105563317338136) (lf 7046733833)) (node (lf 1499191) (lf 16040960235) (lf 136354475212896) (lf 1499191)))) (node (node (node (lf 1204359) (lf 34638576115755) (lf 1080994217999302828) (lf 131955086458956)) (node (lf 927820697673220230) (lf 13893214411) (lf 14093884494345342271550) (lf 6125057697579801018376)) (node (lf 12550627467) (lf 2023623) (lf 3178869) (lf 11812470832)) (node (lf 59926672416781) (lf 1594336947366314084) (lf 139648580960286) (lf 59926672416781))) (node (node (lf 9597689991) (lf 35738356211743) (lf 132507192107241) (lf 14966390792)) (node (lf 114910844559501) (lf 61028331806795) (lf 3490073) (lf 6493920523659648335884)) (node (lf 106113677910161) (lf 14564368537) (lf 83572547584016) (lf 96768029491236)) (node (lf 1062946280693858444) (lf 15906676901) (lf 105565330604086) (lf 1062946280693858444))) (node (node (lf 684626317392527492) (lf 1144019871287689374) (lf 16443662549) (lf 14966620196)) (node (lf 954846693886673028) (lf 132506252353743) (lf 3506487) (lf 7231916387398939181068)) (node (lf 15436529831) (lf 1810587) (lf 102264245534736) (lf 127555160834096)) (node (lf 12550856883) (lf 8121098345) (lf 139650862661696) (lf 12550856883))) (node (node (lf 5167751181) (lf 125358017388676) (lf 1693419988264484952) (lf 16376389748)) (node (lf 1261056275853262856) (lf 9003002018649834406084) (lf 3359063) (lf 93468420816916)) (node (lf 102266125508746) (lf 14832804045) (lf 102264782405656) (lf 102266125508746)) (node (lf 12819292327) (lf 16846282987) (lf 139654620758136) (lf 12819292327)))) (node (node (node (lf 2483200005) (lf 855786745484361882) (lf 140203907735783) (lf 139651802185806)) (node (lf 9346855575561) (lf 42336231399437) (lf 1148555360443547838) (lf 90169080578056)) (node (lf 1302559) (lf 1777753) (lf 3449251) (lf 13154648132)) (node (lf 7315234829) (lf 1925351) (lf 7600923336363444011038) (lf 7315234829))) (node (node (lf 10134610055) (lf 69823216705591) (lf 132507057856721) (lf 14966489108)) (node (lf 7674638256168252833928) (lf 131405532717199) (lf 3359007) (lf 747685508469276684)) (node (lf 123708011454617) (lf 1007709) (lf 83572547584016) (lf 8560081975002093977638)) (node (lf 7583834161) (lf 7449927719) (lf 131953610063926) (lf 7583834161))) (node (node (lf 83572548509830) (lf 175926223028272) (lf 1117027414004498644) (lf 14966636582)) (node (lf 3691241495) (lf 132505178579089) (lf 3547567) (lf 8707745985290935238668)) (node (lf 3288653861) (lf 2056395) (lf 9371873810140984098832) (lf 134152230699056)) (node (lf 1089973376620322962) (lf 136905372803301) (lf 123159127523406) (lf 1089973376620322962))) (node (node (lf 918813498284261508) (lf 647239) (lf 2056315) (lf 6051198663690790535176)) (node (lf 10805780629) (lf 729111) (lf 3440987) (lf 792723705108496420)) (node (lf 128655344099466) (lf 778271) (lf 112160387203096) (lf 128655344099466)) (node (lf 1499289) (lf 15772246187) (lf 113261912113206) (lf 1499289)))) (node (node (node (lf 13221568645) (lf 1126002723126591642) (lf 140203773452495) (lf 87970057805832)) (node (lf 88520417992845) (lf 114912724033677) (lf 3285391) (lf 8560054936911655288840)) (node (lf 105014166282391) (lf 5973385241) (lf 3187075) (lf 16375873652)) (node (lf 95119232770189) (lf 7852597349) (lf 9150503881753393463326) (lf 95119232770189))) (node (node (lf 13356032135) (lf 140200686117051) (lf 1085498367919390896) (lf 127558315409512)) (node (lf 1220629) (lf 1712209) (lf 3490079) (lf 1044923083876270092)) (node (lf 8265006124671624741008) (lf 1007691) (lf 102264245534736) (lf 107763548586026)) (node (lf 132504104607917) (lf 15638257863) (lf 105565599039546) (lf 132504104607917))) (node (node (lf 11476770955) (lf 106115624206496) (lf 17114800375) (lf 14966734898)) (node (lf 12282159251) (lf 1990867) (lf 3391821) (lf 129751768203276)) (node (lf 7046832167) (lf 1810525) (lf 7084261376612771282968) (lf 8781713156148537688168)) (node (lf 2007205) (lf 136355549880548) (lf 139651802185806) (lf 2007205))) (node (node (lf 1171471) (lf 7046995977) (lf 17114816755) (lf 738678308946083848)) (node (lf 1269787) (lf 103367511432038938879508502) (lf 3490145) (lf 11007164452)) (node (lf 3020251173) (lf 1826975) (lf 139648178307096) (lf 3020251173)) (node (lf 2040001) (lf 130307900154029) (lf 139650460008506) (lf 2040001))))) (node (node (node (node (lf 1138821) (lf 3959840811) (lf 1080994218402152620) (lf 8855392024062220468288)) (node (lf 113810124955787) (lf 12101532535098593296392) (lf 2089087) (lf 882793497022201864)) (node (lf 10671579275) (lf 1777815) (lf 3342691) (lf 1062942981286101034)) (node (lf 3288703013) (lf 1013431976714764448) (lf 116558836432926) (lf 3288703013))) (node (node (lf 13221666949) (lf 1564735) (lf 1144045712696983758) (lf 1004407179635572744)) (node (lf 97316510998665) (lf 8707854109071898132620) (lf 3408153) (lf 107761266884616)) (node (lf 8191210140627843072142) (lf 8120901657) (lf 3441023) (lf 93469494558756)) (node (lf 1062946280693907620) (lf 15638241445) (lf 139648580960286) (lf 1062946280693907620))) (node (node (lf 204809) (lf 140200551866527) (lf 2007157) (lf 1004407181514620964)) (node (lf 10268876933) (lf 7583965261) (lf 3277107) (lf 6494019602851450667020)) (node (lf 15369347237) (lf 1810643) (lf 1179664) (lf 107763951239216)) (node (lf 131954281685136) (lf 15503777959) (lf 139650460008506) (lf 131954281685136))) (node (node (lf 1155085) (lf 125908377182341) (lf 16577781943) (lf 15571083368)) (node (lf 10330573011789929414664) (lf 102762089264516544363790356) (lf 3375445) (lf 747685509006147604)) (node (lf 7046832137) (lf 761933) (lf 131951596797976) (lf 7046832137)) (node (lf 11437512784544503578646) (lf 16846266603) (lf 1835104) (lf 11437512784544503578646)))) (node (node (node (lf 1204363) (lf 105015911276715) (lf 1957999) (lf 136353133035596)) (node (lf 927828394321764490) (lf 15772262603) (lf 115457101795695841518534718) (lf 6493992579054663139336)) (node (lf 221197) (lf 1630359) (lf 3375481) (lf 11946688562)) (node (lf 3020201997) (lf 1892581) (lf 9150404802561591132190) (lf 3020201997))) (node (node (lf 10134560903) (lf 69823350956087) (lf 132507192074449) (lf 14966423564)) (node (lf 114910844559497) (lf 100949364644900102929465414) (lf 3522841) (lf 8707529812508821061644)) (node (lf 123705863954577) (lf 16711950553) (lf 6862873421732043227152) (lf 8707908128071660404772)) (node (lf 1450033) (lf 16443547845) (lf 112162400469046) (lf 1450033))) (node (node (lf 684626317392527492) (lf 1144019871287656606) (lf 16712114405) (lf 1004399485067329574)) (node (lf 1237015) (lf 123709085573265) (lf 3375425) (lf 8707655913298387664908)) (node (lf 15436406918) (lf 2056415) (lf 105562780467216) (lf 9003074054247129382960)) (node (lf 12282388627) (lf 925801) (lf 116561923440716) (lf 12282388627))) (node (node (lf 112709673787525) (lf 125358554259588) (lf 1693419988130267224) (lf 720652915320127496)) (node (lf 1261056275853246472) (lf 8117540287063797563540) (lf 3424599) (lf 8707655917696434176020)) (node (lf 128655344107691) (lf 794719) (lf 7527136356769936703512) (lf 128655344107691)) (node (lf 12819292311) (lf 16040943819) (lf 2080894) (lf 12819292311)))) (node (node (node (lf 9463472261) (lf 1126004372998078634) (lf 132507192058063) (lf 136355548954736)) (node (lf 26939175854093) (lf 100344827939109294114947140) (lf 1148555359906676926) (lf 6494001586253917896712)) (node (lf 10551960965571011592206) (lf 6510288981) (lf 3473785) (lf 15570567272)) (node (lf 97318390292645) (lf 1990887) (lf 7822284265248361283614) (lf 97318390292645))) (node (node (lf 11208351879) (lf 69823216705567) (lf 132507057856689) (lf 122606553661476)) (node (lf 3422724115) (lf 131405532684431) (lf 3408159) (lf 765699906978791436)) (node (lf 123708011454609) (lf 761883) (lf 86871082516496) (lf 96768163708966)) (node (lf 7583703057) (lf 6912794663) (lf 136351656640566) (lf 7583703057))) (node (node (lf 83572548509828) (lf 12953575601) (lf 8523817079) (lf 1044957720908464176)) (node (lf 10268893331) (lf 132506252353681) (lf 3408201) (lf 107761535320076)) (node (lf 2617548809) (lf 1663131) (lf 116557896908816) (lf 130854635290686)) (node (lf 1466533) (lf 1117024664621465828) (lf 131955220676686) (lf 1466533))) (node (node (lf 918828891648401546) (lf 15503843527) (lf 8523833459) (lf 6124985639985762959368)) (node (lf 10268876937) (lf 974919) (lf 3375457) (lf 936838893184614436)) (node (lf 1417261) (lf 1843423) (lf 113259898847256) (lf 1417261)) (node (lf 2039991) (lf 1941613) (lf 136351656640566) (lf 2039991)))) (node (node (node (lf 10000375941) (lf 9224227823600260169882) (lf 1144046262788374758) (lf 950349690455752712)) (node (lf 88520417992841) (lf 130306155323533) (lf 3350935) (lf 7010555456314998652936)) (node (lf 105014032031887) (lf 8120967257) (lf 3416479) (lf 6494001601647080685604)) (node (lf 130303739125925) (lf 7315693605) (lf 112160789856286) (lf 130303739125925))) (node (node (lf 7305658333200028598407) (lf 106115691372703) (lf 1085498367650955440) (lf 130856850292846)) (node (lf 1677893651) (lf 5436465229) (lf 3522847) (lf 10738565132)) (node (lf 1008911880453030032) (lf 614427) (lf 112159850332176) (lf 8781695107665167712298)) (node (lf 132503030833297) (lf 15638257831) (lf 112162668904506) (lf 132503030833297))) (node (node (lf 11476787339) (lf 1613893) (lf 16712130791) (lf 1004410481794383934)) (node (lf 10671546503) (lf 1728659) (lf 3457357) (lf 134149814779916)) (node (lf 7046750217) (lf 6510321749) (lf 86871619387416) (lf 7046750217)) (node (lf 2007189) (lf 7449976939) (lf 123159530176596) (lf 2007189))) (node (node (lf 43432789811215) (lf 7047094281) (lf 17114816747) (lf 747685508200841224)) (node (lf 253979) (lf 1777875) (lf 3514795) (lf 11141382182)) (node (lf 59926403964965) (lf 1585320401457348696) (lf 100066161770526) (lf 59926403964965)) (node (lf 2039961) (lf 132507057823917) (lf 7600977398250670227520) (lf 2039961))))) (node (node (node (node (lf 1204357) (lf 3959840795) (lf 1080994218401956012) (lf 116561118134336)) (node (lf 113810124955783) (lf 12101532535098593280008) (lf 14093884496544902529118) (lf 1071944681372106760)) (node (lf 12550660251) (lf 2023635) (lf 3375473) (lf 11409817642)) (node (lf 3288702989) (lf 1013431976714698912) (lf 131951999451166) (lf 3288702989))) (node (node (lf 13221798021) (lf 35738356244511) (lf 62129856946281) (lf 1044951121154342920)) (node (lf 97317584773261) (lf 8707854107422429315212) (lf 3424537) (lf 8707908112678497615880)) (node (lf 8191210140077751713934) (lf 15101272277) (lf 3473791) (lf 8560081973902582349860)) (node (lf 1062946280693907596) (lf 16443613413) (lf 1409068) (lf 1062946280693907596))) (node (node (lf 84122371432583) (lf 864796144299327646) (lf 1675405039932162148) (lf 1044951123033391140)) (node (lf 14295441557) (lf 7583965201) (lf 3359031) (lf 8707628891700623392780)) (node (lf 125355869642884) (lf 1810635) (lf 139647641436176) (lf 114361021104176)) (node (lf 1378133375436873746) (lf 1908841) (lf 116561118134336) (lf 1378133375436873746))) (node (node (lf 3020038157) (lf 125358554316997) (lf 2039929) (lf 15839518828)) (node (lf 1261056275853262868) (lf 102762974726248130400632852) (lf 3391829) (lf 792721505279934484)) (node (lf 102815948431499) (lf 15101305045) (lf 1245208) (lf 102815948431499)) (node (lf 11437512784544503480342) (lf 15906726091) (lf 1966192) (lf 11437512784544503480342)))) (node (node (node (lf 80273610948740) (lf 105015911211163) (lf 69826572574799) (lf 139651667968076)) (node (lf 927828394321764486) (lf 13758980235) (lf 140204578824383) (lf 8560027915313891016712)) (node (lf 172045) (lf 2023575) (lf 3408249) (lf 12751994942)) (node (lf 7315234853) (lf 1925349) (lf 100066161770526) (lf 7315234853))) (node (node (lf 11208302727) (lf 69823350956063) (lf 132507192074417) (lf 122606285078542)) (node (lf 114910844690577) (lf 100948774286038799349235726) (lf 3391773) (lf 81373255860236)) (node (lf 123708011454623) (lf 15101272217) (lf 7822104113566684741648) (lf 8781695104366632828964)) (node (lf 7583703085) (lf 16443547813) (lf 113261912113206) (lf 7583703085))) (node (node (lf 79174032212100) (lf 1581121) (lf 16712114389) (lf 1004407181648838694)) (node (lf 2080579607) (lf 132506252353741) (lf 3440961) (lf 9002803818478277361676)) (node (lf 126456052375686) (lf 1826971) (lf 9150503874056812068880) (lf 129754184122416)) (node (lf 12550824083) (lf 991337) (lf 131955086458956) (lf 12550824083))) (node (node (lf 112711552868493) (lf 1026937276964839556) (lf 16712114409) (lf 720654014831771656)) (node (lf 10268893321) (lf 9003002018649834406036) (lf 3359067) (lf 96766955749396)) (node (lf 128654404575370) (lf 778319) (lf 7600923333064909127704) (lf 128654404575370)) (node (lf 9076653868811560468630) (lf 16040943787) (lf 102266795671606) (lf 9076653868811560468630)))) (node (node (node (lf 10000343173) (lf 1126004372998078618) (lf 140203907735759) (lf 139654083887216)) (node (lf 10035244958226898321416) (lf 100344237589254090412032012) (lf 1148553160883421374) (lf 8560036922513145774088)) (node (lf 10551960982613777399830) (lf 729173) (lf 3506553) (lf 1071986464424575084)) (node (lf 97318390292621) (lf 1990891) (lf 8855301933377975222302) (lf 97318390292621))) (node (node (lf 13355835527) (lf 69823216672799) (lf 132507057660081) (lf 122606687879206)) (node (lf 3422773267) (lf 8781650092566125297862) (lf 3440927) (lf 792721504743063564)) (node (lf 864779649745617040) (lf 680011) (lf 86871082516496) (lf 8707655929791062081578)) (node (lf 62126769446929) (lf 16040927463) (lf 1490998) (lf 62126769446929))) (node (node (lf 9597722763) (lf 12953575585) (lf 8121147447) (lf 11811840048)) (node (lf 10671562903) (lf 696403) (lf 3457353) (lf 8781713105571002810380)) (node (lf 7046750245) (lf 2056347) (lf 136349106503696) (lf 8707908152260916215888)) (node (lf 1466517) (lf 131957033582820) (lf 136353267253326) (lf 1466517))) (node (node (lf 918828891447050372) (lf 126457663250566) (lf 8523833451) (lf 6493920521460625080328)) (node (lf 10805780617) (lf 581655) (lf 3408225) (lf 1044925284241702948)) (node (lf 3288703019) (lf 1827023) (lf 131951596797976) (lf 3288703019)) (node (lf 16711606425) (lf 62129722466349) (lf 139650191573046) (lf 16711606425)))) (node (node (node (lf 11074117765) (lf 532539) (lf 1080995317913796814) (lf 1004392885984198664)) (node (lf 97317584773263) (lf 8707854109071898132676) (lf 3547567) (lf 8560081958509419560968)) (node (lf 8191075032088930599054) (lf 6510288921) (lf 3359103) (lf 8560036937906308562980)) (node (lf 130303739125901) (lf 7852564549) (lf 113260301500446) (lf 130303739125901))) (node (node (lf 1677860873) (lf 140200686117023) (lf 1085497268139327664) (lf 1826976)) (node (lf 5704458261) (lf 62127843434573) (lf 3178789) (lf 6272631652368769122316)) (node (lf 1351717) (lf 1007643) (lf 113259361976336) (lf 129753781469226)) (node (lf 132504104607889) (lf 16040911047) (lf 116560715481146) (lf 132504104607889))) (node (node (lf 13624270987) (lf 5704884293) (lf 17114783987) (lf 1044957721847988286)) (node (lf 12282224791) (lf 1744981) (lf 3359055) (lf 96766553096206)) (node (lf 3288637449) (lf 794717) (lf 100065759117336) (lf 3288637449)) (node (lf 16443023509) (lf 8255299691) (lf 1736788) (lf 16443023509))) (node (node (lf 87420906365067) (lf 12101532535098593296452) (lf 17114816699) (lf 765699906710355976)) (node (lf 483355) (lf 1827033) (lf 3539297) (lf 792727003643379754)) (node (lf 3020251149) (lf 123709622460577) (lf 102265185058846) (lf 3020251149)) (node (lf 16711688345) (lf 132507057627309) (lf 8855355995265201438784) (lf 16711688345))))) (node (node (node (node (lf 1138823) (lf 8254873651) (lf 1067481769849749676) (lf 113263388508236)) (node (lf 711647915559436422) (lf 5302231115) (lf 14093884496544902398014) (lf 10738532360)) (node (lf 12550627475) (lf 1728663) (lf 3482023) (lf 1062946279820984368)) (node (lf 7315267629) (lf 1013431976446263456) (lf 1294366) (lf 7315267629))) (node (node (lf 7231862348606289805445) (lf 69823350956091) (lf 13577312605488242360368) (lf 1044957718224109576)) (node (lf 114909770817677) (lf 8707854109071898083468) (lf 3473689) (lf 134149546344456)) (node (lf 123705863954585) (lf 16711885013) (lf 3506559) (lf 8707655926492527198244)) (node (lf 1062944631225090188) (lf 15906676933) (lf 102266795671606) (lf 1062944631225090188))) (node (node (lf 84122371432581) (lf 1144019871287689398) (lf 16712114419) (lf 1044957720103157796)) (node (lf 14295408773) (lf 123709085573325) (lf 3424567) (lf 93467883945996)) (node (lf 12215181446) (lf 2056413) (lf 100065222246416) (lf 8707908134668730171440)) (node (lf 1378164162030886930) (lf 8121098345) (lf 1572928) (lf 1378164162030886930))) (node (node (lf 5167521805) (lf 116561924366468) (lf 1693419988264583256) (lf 15973736558)) (node (lf 10330573011789929414664) (lf 134704738771141) (lf 3473749) (lf 10738630676)) (node (lf 129205167038635) (lf 15101305037) (lf 100065759117336) (lf 129205167038635)) (node (lf 12819292339) (lf 15906726059) (lf 2031736) (lf 12819292339)))) (node (node (node (lf 2483134469) (lf 138001528610987) (lf 140203907735787) (lf 131955220676686)) (node (lf 1187857) (lf 1053955576194228362) (lf 1148555360443678942) (lf 8707601867903835865096)) (node (lf 1279072873453092876) (lf 9076798002143725928598) (lf 3424633) (lf 936856485370658884)) (node (lf 59926403915789) (lf 1990885) (lf 7527136360068471586846) (lf 59926403915789))) (node (node (lf 13355786375) (lf 34638576148511) (lf 132507191877809) (lf 1004407180440879124)) (node (lf 7674638256168252850316) (lf 131405666967695) (lf 3440925) (lf 738678309214519308)) (node (lf 123705863905425) (lf 16711884953) (lf 9150269686876188377104) (lf 129753378816036)) (node (lf 4362477585) (lf 15369543845) (lf 123157516910646) (lf 4362477585))) (node (node (lf 83572078723204) (lf 4362592305) (lf 16443547861) (lf 1044957720237375526)) (node (lf 3691192343) (lf 123709085556881) (lf 3506497) (lf 96766418878476)) (node (lf 126456052375686) (lf 2056403) (lf 112159850332176) (lf 130853695766576)) (node (lf 16308986035) (lf 136905372803303) (lf 1671244) (lf 16308986035))) (node (node (lf 774698310208405636) (lf 1630279) (lf 1121531563521933528) (lf 720657313366704136)) (node (lf 88520954912905) (lf 974937) (lf 3391835) (lf 765702107344224292)) (node (lf 1053944578930204810) (lf 1040479) (lf 105563317338136) (lf 1053944578930204810)) (node (lf 1581239) (lf 16846250155) (lf 112162400469046) (lf 1581239)))) (node (node (node (lf 11074084997) (lf 1126004372998013082) (lf 140203773485263) (lf 87970057707528)) (node (lf 10035389090457605750792) (lf 130306155323589) (lf 9408965512754617893054) (lf 91268592222216)) (node (lf 10551960982613777367054) (lf 8120901717) (lf 3539321) (lf 15839002732)) (node (lf 130304007577771) (lf 133056612319460) (lf 105563719991326) (lf 130304007577771))) (node (node (lf 11208417415) (lf 106115691405471) (lf 132506789224625) (lf 122608298491966)) (node (lf 7748434236364146507923) (lf 8191291231262545068174) (lf 3473695) (lf 936836692819181580)) (node (lf 1008911880453079192) (lf 1007699) (lf 100065222246416) (lf 96768432144426)) (node (lf 106114751766673) (lf 16577798375) (lf 139650191573046) (lf 106114751766673))) (node (node (lf 10403029131) (lf 12953460897) (lf 8523800631) (lf 14966718512)) (node (lf 10671546515) (lf 1745107) (lf 3539273) (lf 9003074034455920082956)) (node (lf 3288653833) (lf 9224371956932425629850) (lf 139647641436176) (lf 8781713142954398154832)) (node (lf 1351829) (lf 136355549880550) (lf 1687630) (lf 1351829))) (node (node (lf 918828891648401540) (lf 7047012421) (lf 8523833403) (lf 81372987424776)) (node (lf 7969714099905612644488) (lf 974871) (lf 3440993) (lf 1062939682751217700)) (node (lf 26941055131661) (lf 2089183) (lf 136349643374616) (lf 26941055131661)) (node (lf 1581209) (lf 132507057873069) (lf 112162668904506) (lf 1581209)))) (node (node (node (lf 13221601413) (lf 483373) (lf 1144046262788374734) (lf 950356287525617672)) (node (lf 114909770817679) (lf 8117504253868195217548) (lf 3457297) (lf 8707655911099364409352)) (node (lf 8191210140627843104918) (lf 991321) (lf 3383707) (lf 6494019616045590200356)) (node (lf 130303739076749) (lf 15906709733) (lf 9150666011339979096094) (lf 130303739076749))) (node (node (lf 1677860873) (lf 105015911309471) (lf 7852679219) (lf 1004393987374891044)) (node (lf 10268876947) (lf 7583965263) (lf 3326245) (lf 8707601870102859120652)) (node (lf 1315106069726666756) (lf 104576584825608356753915930) (lf 116557896908816) (lf 134151828045866)) (node (lf 105564995944592) (lf 16040911015) (lf 123157785346106) (lf 105564995944592))) (node (node (lf 11476885643) (lf 125908377247941) (lf 17114783975) (lf 1099000917376532542)) (node (lf 1253401) (lf 64327135043605) (lf 3440975) (lf 114358739402766)) (node (lf 7046832165) (lf 6241820749) (lf 102264782405656) (lf 7046832165)) (node (lf 134152365310100) (lf 7449960523) (lf 139652204838996) (lf 134152365310100))) (node (node (lf 87420906365063) (lf 12101460473105837752328) (lf 16846315707) (lf 792721504474628104)) (node (lf 3959676955) (lf 1777863) (lf 3162467) (lf 882798996190953514)) (node (lf 7315234859) (lf 1013431976714764496) (lf 105563719991326) (lf 7315234859)) (node (lf 136352328237208) (lf 130307497500845) (lf 112163071557696) (lf 136352328237208))))))
set_option maxRecDepth 524288 in
private def p12729 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1d863d580e28d1b0a1c155451f8f921f2c06382688a37008c13445198f560b8a288c40d0555143e1d08264805f00bc187450786ca0dfa089c36d022514061b587d888970dac22544ff86d61f8a27ec1570d190ab61b682ac85cb0b5417242e185aa0b82243c36f090d045e1b88116890b0dbc242448b86de122a155c36d0555136e28384da893f141c24f42f98a220be2278c5110a1d13ae28d84ea89db147c27644ef8a3213ba1c4c501071113be27f8388867f13c419f44ed89da0cfa275c4ef067d0be627582f881ff11dc07f87f689f7034408ac371022912261b78488895311543b0444186ee12a2023c133008d0b6e1bb876a85b30b6422040b785b602da1c2c37307090e0e1b9838287030dcc1c0437f86e60dfa175c2d705d513e602b875a856f0dd415b438786e60e1a15ac3750569125e1bb8496891f0ddc247449386ee124a091c379024504761bc811c823f0de408f412186f20482248c377092112561bb849489b308fc3fa44d588ba1f3219dc3790ec904961bc81248227044c19d82ac89a70a2415144a988be1e92140c3cd050112961bc87bc852b0dcc3ee427f84e20a5413f84d309b111ae272827c85ef0dac3d884f909ee13ec2888515094a2032174c36b09f90a0616b804306461e6c17b82f301d2129c254850709f6135428a828108d6096c22182e8902f01f403f800c901b0c8c02183cd1019205606a876286f70dac1bd479b85ae0c8c1e6879b08d20bd428985150a0e13ec26a84a90502038412d80b905d51e6e1918043079a03a43cd84689027049c230481186e2033408a479f8f3e0942407c0b90f951f5e3eb80e0901b200c074480b88d2142c28ec51f06de147424347a988ee0dbc1188457090d0bbe1ae847701fa08cc3d482f105de1d9a3f0c37302561f82404c45508d10b8e16a82e2900f0dcc1c1837f100b0b4c09a47ad817a1eb23d0c3710f41200e17b84688efb0f343be480184e20a0a3f9c3630fe51fe60d88250896308b42298371019a0c8c3fc84b08fff0d7407d84bb86e212ea3fec0cd01c91d761b882350eb909061bb824089bb167c253445b8a3e1372075c373024e0cb41c140e181d60bc407043cf88b60f3c23747fb86ee116424847e786321f9a3fcc51f0996142c250825108d2058c07442ed85ae0bb23fbc2330ecf0dbc3b344af86c6019c25284af021d030606380c100191fd61bc80dd020a04923f9c067021d1fc61448356896312c428e8115067a121a3b3c76702291ece1a38349042911861bc87b28483090423047a1822a1e8412842af855e022a023c3730fc1011602380450019131628f84c48fdf1ee428547ed84e213a628f84e905f11fae22e845f072d1ed619e87b489c3141c27047e9807e03a23f3c0bd01c91f9611c82588fc70c6c1ae837a8fc30b4c1c2476386f2090c3b142ed818a0bb23efc31f078e11a231dc41f0c751f761b382cd06fd1f6e01f80e28f2b0de411b876289fb0d743d8444b8996133c28f84fb096213e4225811489a30b5c3ca44bb8f62033427e811509a212ea263c511098d1f661ae831d0f6203943ebc4f70fab1444252479f8f3e14723e9c377047a047c1aa84908fa311ec23c83968f9f002c03a47cd85b211e422047cb85ae0bb23e4c2d705d11f1e27d84f88f8b12b425140538ed20392028c0510002014a3d1c3d10f4505361da839f0299112e178837a888f111c22583968f87072410847c1839208523dfc40f08220e5a3d4c36f06f613cc28f84b10a3a1ea23dec10300fa04723d6c31905aa1eb23ddc4f30f73147c28e47b786de115c11584868f6b0dbc22b8235090d1ece11f80dd0ec51ec618e837a8f5f0dc411280ff02290a1614284e589ca134e28d84d28f5b0b9407287ab89ca146c25147a9822a0bdc24347a786ee08e424847a5876a123a3d1c45906ee0f3c1cb847b081e123a25cc4fb097112b628d84ac8f4312c43cfc51f099510261b984088f3b0c8c07443c387860f04187446188fa11842484039878600e23cdc5150f3313ec25444bd80b201ba03bc4c10979017e02f835680e701cc00180768f2f0f9c0b5477985fe0c043bc479586ca0bb23c9c1950f2301640b4478f84a6070a0a6c42907a900e601c814c8f1b0f84201478b8212041c0064789820e08523c3c3a90805130628c84c0895703a424ec49d0955140e1a882a289370ed41ea42b38712126c2814275806a0acc1de8274898710041f2c3e307ca0d5a0e2c3e702d902ce05981c4893312642614785804a0ebc13442a7804a0ebc13542a1854e0d141504783804a0ebc0a240118736004409f478187e201840b7477f87da05b2204c365064a0e02202c405071a1022046c51f0961022e045800701191df622984690ef70944287851109991de61b9837d091e0d4415a459f8a0e13521ecc3cb079a167a1ebc3d907160f5a3bbc37305ae0c94187468d82b20544346477586e60cac1c1477386e60b1c14482b68ee30fb420e476f890211fc1cb43eb820600321f4c3eb07d20d5a3b6c51b09c912be28884ae852b0a1c14a476b88fa124a210c3ed02e1107e2108391083d1da6258851f09411d9e24384b909f6149a109c3f106ad0846109835504211d9606b810102491d7e1b880fb0ebd1d8e082811e8ec30c8c233475f84521d721adc36b06260d6c1bd475d81a204523adc01b00e1) (ReplayFast.packedGroup 6 0x29431e40198cae01dc0f981fb0272065c078864902ba18a4009802d0092028400c40778272065c0a5824d0372072403b81fe816703d405941b9869a0d2c1bb837910b608520cbc14b01e2003c1a6834b003a074c0a28829043104e600786510cae05440ab81590c9218a409c8662829709341bb83790492052c330414f803a20620a5c24d044904fe1d1801d028904de1dd814881e318f4126837306f204dc31580f1021a18c209cc3a3002e051207ac0f50c4e057432340f582be04fa00cc63302a2057c31a80190c7102ce320862102c2194a03bc6570c7a192407a815d0c5100661dd802d029d003e059800f00ee04e41a6834b06ee0dcc1bc834105fa074c0ec81d70f96052c10a87c10c9a197c317815702b2188c32e80190cb60b7c2c185bd0bbe0bbc2ed414b86ee0de40a5413986ee0de40a48147077600b40e98139029721841254139869a0d2c11340b383de215a03bc00f00ee003c32880b30292051c1dd802d0272191c09fc1630c3904e60af815d0c9d02ce0f781e901660894321815f02ba19740a58622801f06e432b837506ee0de4007841f085a06ec09c824b10aa07a40c9886282730dcc1bc813f03e202cc09c82250c6d04fe1df85410cba19340ad885c802310342eb400f8cce003c330822501661502007c17306ee0de4125824910aa081c0f081e90402064c0cb81950ca2192433280110cb218ac1d8800f07b60e6c0ed813f0cd212fc21f82b283730dd41bb82330cae06e412b863a877f0efc0a4454186ee0de42f58587066b08d42da423383de07e432b837506f206dc0dc8257011618b41ba837306f215042ec840d0b0217442d683350ba900ce0198146844f08543e0862302c61972112c22506ee0de42e482330166089a2a0c37506f215042c2807b0ba5089e113857f045615ea113c22d046a16a2112c37706f208942e1822d0af908961bb8379044a089c2c447c186ee0de4422858910b216da059c34d06961f0203bc1510c91004632c86650c62004403b80b290c7194432481550cc5193e0a48147077600b4313464b805a051a0a5c02d0776052a31fc64b10c618fc0af864e90c705640a886468c97190432981550c95218612a863c840f0ddc1bc820b04910816102820690bf08a42db485786e618f41bc885684670ddc1bc85b90afe08cc2e4485d86e60de431b862301ea04e242dc1e9049521561bb837910aa092a42cc22f0b85215e0f8813690ab215412445d986ea0ddc1bc85890bb201ec2a2484586f221121fcc3f9072d21561a6834b03920862349c32d0705104e1f0840084e7104c13982b480330e8400c826a8d130e7c1d2846e82e305ac0b88059035112de25b815f02b2058c34444b7896e05840aa86928d831b0442a44b7896e1a2a42ac72903161b3a360c183030a1b02429c54100ce1732428c015009d213e35d818b0df11afe35f817d03161c8235fc6c502f21afa41cc00300160322416c00100120322077c0ef009120661d481448e5f0b1c1bf46b38d6605e435741898e521b040c4872e83031aec38b81810e09082610487048e370fb40b544b782b61c6a259c493092a117c3e844a980b201c21b8c38d08390cd60688455063608d441c882d06f5039627887d501c90ab625b84e1096a0dc403d827105f20cd415643e9903212ca19cc32506ca0e0a072c32301ca12a2155c339055503961f480e4902f0d1c1a4821687d7006c00f82ea81b7040440b81010246048406d83ea909b1fac24a47a788fa1e9a407c23704b11f4e1a8829c8203040406b811e8f63004c038458b819e162a288c0db0f611096161828704e21442149c2c3050e109414944fb86ce13ea029c0bd063203ec02945518aa20e0c18083030fa515461a48347047a203c11e849086db0dbc1b685508fdb0db43f6483786ce20da3d6c361019e1eb2425c0fb102113ee167838480a7034402984fa81c709c4071484988aa114c2fa484786060e0a422c8450af608cc2d34845846208d42be43b9819a014c40840e3807e038a1dbc3b9076e0c3a421c17903061cda420c0cf01c920fe12e82e2907b000c0b6458b819a162a41dc2c9070906760ce81c490530164414483986660cc43b34837859a0e1241ac303023d1fbe3f787a8906700f4070404b8006012a418c01d00dd1e1e1f387868a0302f4280482f80b205b2416c7dd09e520ae186812489930fc4030816c8973132426384b90f6b148c3da4829871a05b23a1c74305be1bb2413c3a704d11d7607d875c904b03ec08a48238f8e0dea410c05500dd1a36138868c903f09ac1d382a2903b0f34404481b88b2123a136c3af04d92066256810e850b033c3f3411384ba0d7c14282e281c7033403d80e30faa044a407c30d023d20361a882a49007090c3fbc47d09211fd614e801f04d51f8e3d580e08fbb02343dc87b58f6a1d72283c3250a0d139622984848727041409242e1872611420e5c4e505c1036606c81ca89bf016c3bf4113896a137c08947d988a6121a1f4c443101d0ac61f482b1051d1f3606780e88f7b0e9420144e786560e1a26dc32b06fd0a4e12e82e30526136c273446b86be097423582e28f63035c00647a5823a041412341cb839602da1d5c3ab04d11e6e14482b4840f081c276451986c602f43f3825d0a311dae1d08268884b109415547658faa13c419188030fcd)) (q (ReplayFast.packedGroup 6 0xca61b3832887430b2c07641cb862a097415d82710395008e28384cd03720e84011876b059a0f52109c2130435170e02a875a8a831f143f343f386ee0efc1d5834f1035099e0118266877303ec18c854082f7033c3f44113808602f408940ed825e170a051c0fb0771013619c88050a0d005e0bf817b0dde0fcc0b980170e0204fc0c04017802e19f40bd86ef02e61e0c13c86fe802f005c0c386fc802f05ec3778173002e0fcc0c080a3009900ae01580ed00910136026806e82f705ec382463d8dde05fc37b463b85be1c4231cc18d02f21c0a31bc17d03161bba31ac17d0e09153603280690a9918ce03986bb0e1205dc3824631872a101a039c17300e5041e0978106844b0894235462f82561182072c0cf01c90c6e18d823280a708a402942e3817a0b8a271c22d0ffd0c6e271845b063518b622c87f68c5704cc3ba45df86ca0c9422681b90bbe147a172c36105c918a60038070821f0d8405e810e8c4f11644014623889a0bb2310c3b707a9187603c8094896f1f5425b45df874211ba2edc4590a421dd224bc149077e125a185c0bd00860c2a1bdc7d706f5147607d851c80af015c03845d9885a1ef22eac243020a11f410b41db83b606e21fbc05101a50cbe3c583f684eb0cbc22c80d506f2049c3498343068e0d24187881b04ea04722e9c459092909b6021826c8ba30e8413545c3865a0e1a21bc43707ad0a861fe82a0809b001c001804c8b13162437286e102a21b8a2c4c589021a1aba2c4c10d0d6a0544358404b800e012a2c1c6bf032205fc35e446b86421fa21c8c08f007e11aa194c1310d250c2e3f1823284930b2c12442098e1a0824385415382a6057439940098012002c04442f1872206a2016c02d07550a0e001808883130c2c0c4405d80ba20aa112c2f105ea0a0a10cc22502c60862176c32905d90fbe0f881348617060c0c6818b0d95079622b81e482d70fbc0b54123824e03543d2812284930204124812b068a0d2415b830b0239048e06a81270245160623e848e84ff082c210406780ce09fa2bfc2d309cd0926095824884670c5411945198632146213fc2bb04fd03d615e80f48afb03442be4499893211122bec4570ecd1216242840b08750dd61ba87f084c30984175457b87ae052a2a9c28b02d90b9605e82e4837f06fc24844cf9046133a2a8c4531015150605e83b88a5b08742af40d38d0e1be40a986fa817f02fc0694521868e1242286c10d0d7513761fe81bb0351078624781e10f7d12fe1d383a50f9112ee07384dd100112c600d80c8882b0d1c2654107820e171a1f8c7b30f950c7e16184be84970c7c40e4117819a03442b341118aa609742a7410787e2045c241824d022208b412540d3820e034a1f8c11703e212c42b241b1903e0a7a0adc4bb0a85045e10e84150a1a03ec0ad81170a3a16d208bc1b1065a0fc41c382b9059216d42a181170bad147611480d10f41056e2da85650ebe056c25a41b183621792286c5c109df09042f5449989de142220ac5e3082a1262125c24b0e19126627f84f3011a1d7c2da4455855a1ffa20ac1f10bd6159427f84f3011a03343d782410b8101ee2eb807b0a85056e066815a87d70cb41f8434d87d601c2199c499082a0b241a28347056a0c24247431b85761a32050c31b045a114c066834d014213cc199876685630d9c16382b10f35097e12f81b886670ccc1bd42ad845216d208bc07b063e115411480d1055a045a27ec7090d0e057437c44eb848216d21f8c2d3070d056e22a822902b50cf6116833c81231b3c35080910db90cf6229833d05e20fc2132c3a704c9132e122849084d31e14265826887e31dec233428f87e20a3a268c3c70449133619284d089970e9c0d144bf86be0f1c41f80ef0eda0bcc28687de87130c941f58388897706d42f244b7899a094224cc415059220ec3bc837e82b713c43ea84c7044a1e740ad81e4892f117c24b40878052021a136c0410a590096012826c88d70144343427d84fa1482228c28704e20be419f43ab828e052401b83c287130c9426883ab01e108e611c838907050f4e1f3840087230e7c1e98391080110b61c6839508a1104e1bb878100b20d5c23d816e87ef059410b43e3874a1142177c1e303ca071c1d982ee87b712d43da43bb8e6e060c39140ff88a603fa1d8c23905b50e6e1fb839687130c043fb40ff819a03fa1c0c0010006021a1a6c08d0f720d3219ec453045a09443d084cb067a14721a6c22d0fb20cf4408434b864611a21a0c72702f21cd2069c1cd01a50bf636682df0d51034e06980b684fb0b541af84ea8397072c13e42ef89320e22159c12102460d2442342b185fe0e02149c36f0f7213a419b87d884930b2c1c082ff06060adc1a9811c84670d7c41f422786461fa2089c315022503be18a846a802b005407742258646202210cc3230f9908361b3872e840f016c0b440f1864a03c20f4c12d0aa107860e784d4837f117c22e87d10f7e124a02ec35700ba0ac20dcc32506ca1f220cec32b06ce0e0a0a5c4b7029613f438e815d0d2904f609e818d0d7d065e1068356829712dc34e872502a61cc209cc41308020f8c24740f584e20d8c190825d017a0b8c23584e308b60a4a078c36505d502ce17487bb0f510286198833d097501de19187ef101100b609b80b2803301640ce400f803203c4126800f037e) (ReplayFast.packedGroup 6 0xecc21f831906de0d8416a82e5088a11d4284848b09820f7c0e380b5067d014e2b28053077617ac0fa81b50b6a08ac25b828483eb0dbc1b082d50a62151c18c8285019e1eb4115845706b5014e1cd805303ea0eec2f583130c921592189c31300a618bc2c341298c1a080c2bc405383f60eec2f585b50bca0eec18983dd0252014c2b243dd88ae08ac12480110912148c3ea82850ac904a622b822b06de0d8416a855b0632033c3d6812906b7128425184c50f7213a43b681e503c6121c24483b3087e0f74172431383e6178c189835b09ee1f540fd85b5025215921fcc3ff07f1116e093881487770eec2f3445186c21f9c3d582928853020422f877085b7090c16d44259006090c186839288431f4440d43bb83f60eea20dc441069e0eda1f5c37107a90eee1dd83d38c4e0e6a1e4c21d0b7d0f0e16780928777161c1cd856500a613aa1cdc21d0b8100fe115803e871304ac1104353843a16f209ec13d008612ac26b43318952068a17ec0010c5104e622c8689027105ee3ea817a85c70d441a9821485470aac21c82a305120cc2160c2c10dbd0a8e21e829d05fa0a8a0dfc2e3037d0dee1e4807686db04cc27d43318516108a14cc29903510946115831d06da094419884ce844308843b1405d88fa04141bc82431006017416d436d8f3e1eda1b4c1a9034212fc1e9435f80c2065a1a0c79103110c7e3c281dc827b0c84021813c802300442f540f7865a049c06a80f681e303c414c850682fb0c741bd407580ea05f439b43158776210c0ba872886230c4418a8175030e1c8218ac72702fe1c7a188c183031a0d020e6c1cd0f1105be02c816e856b0ad426f84c9056d0c1e41e8144855710e41da843c821f03ec0668541021d05f60be86ce80eb05d40c286c680170aac0ba8187030a1b12002c00b000a01d200bc0170e0501be005800500dd0bf600f85d085c30e2c17042d983ee01420e7c1cf05b10bd605e84af0fcd0bbe23e821a80bb0c1402e40898372146c266405b80b60222175c44f0f950b8e23c847b0f7e21320f6c3c303d90b1e1a38382850f0464122416380860f2c143415f858e0a243fa84d282bb058c0af815d0c49058e30d81630c890b461cf843107a90b16056837e85570aac0c8817f0d850aae365817d0e69083e1c5838d0835065e107819685430bf436441cb86be072a071c32101c50a4e18c82e2851f066c3c3408388b2020a0a7c19f029d0186030828e85230bd417741e188fa0782143c32109750a0e18b831e84fb114c149427380da1372136c365071109861b48260840f1d0c3a84121869220d2081c2070242040c0b44267825e0faa071c2c101c508f619681348477116c3dc82aa846710d41c34221861a200a0eec7c903ba0baa10cc2df0d59081600b87068407033c28c41fd86ce04ac3ba41db88b2160209ec3cb100104a605e8840823b08842d2411b82660ce2086c1db01e10386168806d0541035e07881dd0371032609e8582816f0cac14a40b38c7218f2049c36706fd02161fd839a81070cac237405584aa02cc11e85eb047616d402a85e501061ea404980cf0a461f5404281290c86150a049c0830f52148c27884570fbe15940fe85e6810b0ce42ee4083846e170202ac055046e0864094823700aa14e413e812d00820ce42de88370b7608ec2d380cf017a015e18a87610465015613e812d106e04a411b823b04a607dc028805510760b241a28349070e09cc17f830302920adc15a8083010a108431985a500ae024c0e98141016e0032049c1a30852052a02bc1d70eb6068202ac27d025a04a40fb805104a60ce441b823b047a01541a4810302360e0c1368311050e015c33f866d09f2024c335405784da014408680570002051c162405584fa04b409481f700a2094c19c8837047608f41bc8055023a0c0c18380d707060eac136835901920b14028867f0cf6043402c820303a60a0a064c0b904ce03240ea801b0aca173c33586170c320384341868109420a4410242c584da01440868071003a09b4028867f0cf60a0e0a8867880ab09f4096812903ee014419c8837047608f41368283058a015408642c5858a0222141c009105a0a0c06442c586720004028882d00e209b4086c66b021a19ba101c67d04061a02136c04104da14a418c82878a6e1514294853f0a760db429e80cf08ee115c07e82d506c2114213ec255016708dc05985c0843307dc2af40b383ee07e411d823d0bc6159410c80b30b6908662db85e904a60862094c23d0bd608dc2e081f908ee139416281290476088c13e85af0bc2094c06787a90646148c2a884c703ca0564384427d88ee0dbc094823b0492109441b83390b6a175c2e785dd0f520a1c07e827c884b092423b84e5025208ec2f385e504461f64291852509e2138427d8513084a13442d5451389a216b2272c1f70ac90b160fc85e704a60b140fb81290aca086617484f70e1213c43ea8218858b08ec16281f90b650b160fb823b0aba08f42db82370b4e11dc11187d90a4e1f1c174403f819e00fc19084b701d10aae13882bf081a0aac2724225807e0f1c16287df0a2614542cf87990449126620f874e85cb0b94171839d0931190e05e86428c9f0b4c20440d181a212e40f2464d80361f3c0644649845a0ee2323c2c9070d15fe095857e8c870c843ed446b8ed211aa320c0cd0a31))) (q (q (ReplayFast.packedGroup 6 0x20c2068c257038503161a3850281830d1c40640bf8746126a04dc09b07621e4a05ac48f0b0205aa03dc07b0b0d0286053834706fd027e16583ea813b0c141a7848e81370fb40ca882e812b03cc4284081870e04841c2407f871e0e54201407d871e18c202ec57507ea15c2026c2350af9011600485b8804f00242e3400f80121722006c5610013047405a80950012035405f800f0bd609041cd4009873602d404a800d0012093402e84f30f7203541ae836b017e037c02281c9047e041426c8461042a04ec238809d013e020404c841f004e093c3ec875300221852013c6cf0caa12643a2810b002213b4154860e801b0e6c00682410169003604a80d5017e00342f5800f8142161a006c21d016a0254004824d00ba13dc27884f30f72035405f80df001a114c1a583c50b82072411f810509b2118410a813b08e206ec04f8484801b087405a8095001e0024126805d09ea1db427b80d506ba02fc06f85f9001a177405e8765018a09e40be400d81ba0b5c0e4810509b2118411f8215027602743d987c308fe027c040807f00fa026c04c80db01820fec0cd80d9009a077c00682e7004d02fe2b281f1016b025402e84f709e2035412585b4812b00242f140458442109440182db0baa10a409d403f857e0f1c0724009807e011411680eb077200240f88564801300fc022822d01aa00241268095020e17741dc85670a3a03441ed84f108a60c5c0ac8468812b16d4022851d035e150a00ac82d0029011601f8483049a025405f812f0b0e07c4091807f008a02d408040bf812a150c2c380bf10260e6a05fc0d50012177418b803f0b6a08ac0d7877c816b02fc1234095812a00242ee80d5062e00fc2c38565049204ac10e85d70b8211842da822b050a033c250827104f9025600485dd01ee150c2c3856501ba02f410e85c109b208fc0e48079035e1ecc1718833007a128c25384ad0eda127c06280b5012e025412d87f30572018c14f85ce81ef035400485dd062e00fc22985650b6a08ac14280cf0942127413e84510a2e09dc23440618772159201fc39b01aa00fc07b824d020e03e201fc03f09de03ec07582ad022e045425a87d50aca035418b80bd0ff900fe093803f00c1049e01f85570b4618bc01f80eb0aae168c09584fb025103e601f854281ef00fc2f580618a860e242c3403f835e0e6c01f85eb0482018201fc5eb0736161c120845b007e09340ff40eb80121772072c40d084e08ec28240d1846a0342063c47f039d03161b0829280bb13fc06a403f88ca00fa029c2f3052100d61b283250352068c02c834c80130ce4029800901d6150c02e805306ca0bb422180d5006a06bc19e405d80a6049c2c3405381aa15941b28325050100d601a85ea809b014c23181ec806b00241b2832505ae093414a831f009a049c17680c5089e1124136803503e21efc1228333052a0dcc1af858108be047404281a6809b00241998325052a0934026805d073500d6192836505d606fa004c5e50012049c0978035018e06d40308586818f14d42a3815b0a39018628e85b4806b00241268127025e0fba004c39b006a00242f2856501aa17ac229822480bb041423e824300c100d62a1850706ca0c941e180ad014e0c7c01a84050312169201ac365064a0da2004c365049a031c09a805d0486041423e836505ae00d41ba8008818f04ac275856506ca0c9406a80e5096a1d7c2c3406186ca0b5c1b9835700c2085a01ac37306ca0b5c082847d06ae0a2c1468243064a031c288800d072600d43bb87eb089e097a075c12f0c9d031e063826081b70aac21c842307da120410d40d5807e179a033c1eb0c41014e3b78213072d00fe02980d5007e0d94311403f81aa014c01f844d099a031c0dc83650656093419c8507026a0f0c05380ad063e209c0d4811c80a707cc0fd80d5007e014c07585e300ce036c2b2406780ce03ae1268459064e11340f9846f079e0f443e881e1099503a63c5800d02ca0bba029c1fb00a5036e271885f0ffd019e2ad858d01d2168a029c03f0bc6161c0f980fb06ba11542ba85670452112c3fc403f80a6036c07b839b0bba0d9407585dd01f20d9422681b904b600fc05b84db0592150c2b285cf0bae0104190836300cd00fe0f9856502b6150c01f85b48013002419d40f782ae03dc0e381e303f603a429641c78792055e0fd80db049a04ec23085b501ee178c074856481f3189c2f540db80a6055c06d812b01f1036e2ee812b06f215fc1958365020a07f4092840905ae0924226831f0a3e06e413180db06be047413480a9034d055e0e381fb0ac903a617484f70faa13cc262831d0456033c12881e502ae03a20e3c0f70bc607cc0e380cf0b69071e2da82e909ee1f5418e80e909e61314115825102ae0792092c2d7097e130a07cc33906a503de1e985ea81ab014c2ee40c387ca100a05ac0f9021618740924045825e03542528045001a030c07b40538bce07ec0e381f50a5a07cc1dd8053040202dc10e80b4840302dc09441f58aca07cc1008053038e02dc1dd8129016b02d418585ee816b0dbc18c82d5016904a609485f4838f071c0f1c1f30b69071e2b280cf0a02178a029c39b03f6014a0afc36702bd014e0f9820107760b5402986150aea16c41b78319016b08ac22b8285019e1eb425084a30faa114426287b909d21db41ce81e303ca) (ReplayFast.packedGroup 6 0x11d4239850b01760be423384690732014a008c01100aa06f42f2401180aa06f40998001002213ec202401180aa06f4046841f0002169402e83d7007e0b3c1b3801107961d640c6817f0e5a1cec3c184c902ad00fe02e8055037a023420f81ab026600042d2801100d21c541fa860b007e181a02ec05d00aa06f4046841f0266139c055801100861a1202ec055037a023420f81ab026607dc00085a50ae600442bc803f0aee0674202805d012101a6308860d00220fd4034409180d215c2046c00100aa06f409982cb0236023420284e7049217740fb85a507ae02442e685630c821612048c5cf07960b0c1fa8754811b0ac4107878d02bd0156272811b0bba04cc12c8223077201542c3408787960f343094085810a060c0c68746810b1cac0c3872481030004417407980021b042d2402f800200bc2d240778012163a038c20700e205dc36d82190da501c639f86e905be1ce2036c0eb0bb9018637c81790e09015e00080290b49013e0d183110b4901261c58370807b0d1c3e9400b801606942d24037806e1cdc0bf874c8077069c06485a4807304cc3f2403782ea061c39e4017840a05d400b40358d6a060c3574033831212f4188402f86820c42016c78303b900ae31b86b280531be438b818f0d75007e07d83e91095001e16183cb022500060fc8007023a046c2ee8133036e00040f7801f005202f41b6825904460ee402a858b00ae1662014c01f03ee15da00fc31703de04cc08d81b709ca02f400f804706da0b4c12c834701e60e1c1118301077200a4424802b0bde163407b82490be100ae16a80cf00ae166c021824901ce181c3f684a0805302f40f48333091e102c07c859a803f139405e81ef03ee04cc0db801f005200ac2d882830bdd00ae0678057005500a6167806d015e02c40148095009e05040198588805718341bd8608803f02f409981e909f6096411183b90b1a166c06780568003001c08e811b0bba07bc0fb800106da15a405e85ed019e015c2fb401587ae01c2003c001023a001c0d5825304ae0ce42ee81f703de07e400a81e90566007c03c8565017a00f441984a7093e025c15c8080802b17042c3813d00c1001e0fc81ef002a047400081f7003e170407e85eb000e17cc2bb80cf0056184c016812d0b4211ac3ae402d867220dc2ee82f50c1500ae0fb8577007a08c40d9802b04aa0b6434d402b85b219fa003c1f70bd600ac19180ff000e163409680de8057159c3d4852309e2092a003c0070f51007e2ab85470aaa14c42a483cd00ed00560f7811d000207dc2e081e90b0e04f42a18117104a12d43ea8565044e179a003c17b0a450006000811d025a1e541818237000e0e0c3d98817032a0754093400780020474096880e800307bc08e80010236177427281b702661f942f58587066a0ee2000c1ef03f2005408e80370262095c12a83730002177416b83250a0e04ec1d58295006a0144218814a80030054003811d006e04c412b82dd003e00bc00081d703b200940288039007a1a9c35182df0ced0006017811d006e095c003801505ba007c09882d9007200f40168149077e04dc0a383c1087600ec000837d005500b6016869102a21a5a01cc53305ba03340888450805f047401b81310ac900b635081530e51007e16683fd06ce0a8a00ac037023a04c400f85dd000e095c12a8039009200f405e802d005e1a8400a86ec805f06cc2c28853021d00b61b3805107ae00b40a5802f0ced012608e8131003e177412b8049010a0234043864b028e00cc17e8090811b075c0ec8025040d021e399872902a60554350874900961ec417840858262095c12a836700a20f5c01686a1022a01c2024c1b30ac500ee0ae861e807300e4294401f84ae095408e8373064a0d94283810d027600ec00f80350212049201dc297053100e605e83190a6a1ff4250808d0a8a1d7429b402d83a60a9c171802d0421001e08e80370262095412b847d0fee125c00381cd0602117c22e8039052a06fc0428143035200d403184b10f62177401d8565017a00f4338867502a219ca01dc531021e14d201cc03704aa047409882570fee0c0423e849308be0c2418681cd000e125c01c82af00a20f5c01d814b03a60504074403986fe0d143d9881703a61dc415b80870af500de0fc811d006e075c0ec83390bba0a9c0754037806e094c16c84fc806f04740fb8259007200dc01783f68073074c0c98210806f047419c85dd006e051c000833902920b841c5826b01d500de16c80d2805f05240a38039078220b401b8776805b066c0cc82a4805700b40a5863f005600bc024402d8c9600b209dc1d703b2074c1f84007800e000c197411d823a178a038c71304ae1d2200fc07104c6007c0ac407180e204ec1d38159834206a40b3840082af0a7400c829e827b08bc2da411d823a009a09dc331035104a610f8548824f1434373411d83ee0472091c0090c09048600485fe808b087c022411d804e07e42b285e706ba0bda08ac1610e51042e1468552820f0c8409e40df81be0e42082c6eb0e820b7c3a540f58796072a072c0090ab2165407280f50b21040600485a881f30c6c2ce40f784ba0aec38740f38a1e099421e40eb8dce18ec38c40e58012164a02bc04300ad01a603482bd0eae02a436a40dd8082010c29740db8752067c20340d982e605b206ac0590332)) (q (ReplayFast.packedGroup 6 0x172003c4590a0e0cac1e1837f068e206c3fd82230686139c095813301da01e41bb83bd08320c3c065801f0012001c011405d89ce029401d83ed088d001e004805d000e0b0c2b5405d8586172a022c00d00f20b2c0568775068e206c19c83430bb602a415c845906560ddc12981d900761dc41de830f0196007e0fd800900f20034221832b0786007c02285fd0a320172022c079001a110c19583c3003e01142e585fb017a058a022c5190b89007e2b185dd0ad603d42b6400d80f20cac0418067003e0d1c40d8441001a027c1c3400d803e0d1c00687fb04a6088c1b28067065601e41e1812f02560112045c3b90b89011600480230ade1814003c3b9000e01da00fc00d00ce0cac1628774801b020c033832b00f20f0c09c845906ee007c24a881b013a088c1a381fb0eea0dfc31585df0256029c165802707460f541db80cb0012180400680238b2a158c1dc805c801b0114006401f8106019c1958079078604e400f80bf009d007e0418079017e0cac03c8067078604e4013801f0bb602843fd401f81060cac03c8067078604e4013805900c600c41f683b500460f14111848d04fe028c20e824307420b2c273837f03be022c1a2835901720adc1378009012a165400f8562812b025403b85dd000e156204ac0950b96043c2b540958bba0b0c077408f87da0f840274067811e020c03c832b00ce1fec40d84410146126c0a680bf071a009c027841d00b2082c106875b03bd019e047808300f211f423d809506560d1c1bf877508f611f41aa834f011e020c03c8377091a0954061809700cd030e12a837702720e7c06182d101fe0a1c1db40a380f2206c24d814d017e0e340484067812209141d18066812f0ddc08c8091076e0e8c21040958ba6053405f8090811f01e4044c089068e03443ba40898f1e1fea03cc4590112002403c81f303f2152c22c82d30afe105426d408983b6104420780c7088e1e8c0414079801e01e404481e904ea07cc00681210246080c0804089811e07e4195808910360d1c0fd8806811310442078089085604542734089888e020a03cc00f08b2177a03ac09504ae0004044807500f20f9c051800080f3025412b808900f1025604b800107ce02541d48089109d02de0578000812f000404486350d75022600c8001011201cc0de814f0629022604b8000810301cc000407d8d4a05fc34c40658302000202fc6f503161ae202dc3a9004202ba023c387070a0c042904041892a124c18082c68063000401c8097005d00a6074819700b5001606f8339001e0004014803105a600440238267037a0e1c0f787e5068e0c0424780cd081e017c00281030082077c0e8807d009d010606d80cf087900c6018804101be0ce400785dd0a6a153c32081f70a6100c606f8029001e00040f4801100e60194129803101020c0c11981808103037c0f480110052003c000807300ca094c018811f06920e1421a8180806303e40184065801e0964044823701b202da020c1f701be023c028800f000201cc02080650cd500a606f8339001e07642328001085a038407180810051038e000803b009e06f403940e180fa0f8a06fc00f000204cc039825701be076436040df8266003c000807304ae022436080d9800200b42ee802503ae013405dc3e701470ea404a402d80020c941b2802c8113003c01f800b07520764044805f807e00042ee802503ae01c202dc0e901d6017c051403180020acc07b87950062016a05bc00101be00ba04cc717031a1be2048c171009d02360828000811702642e140398072004203dc0d90001011615f8106807f01d4046402783120242007c07b016e009c2aa8027001e002408b807b0a96022c29a803f03de151a013c367008e009a007c07b008a0d9c2ab8047001d01ee03d8027011704b441b407b811e0d9c166807b051202ec00082950a0e0bfc3b98381011502ee04780e6811702ec0d8407b80f6023c04582cd0582175a03dc08f00f5011600482cd0a0e0ccc2ee8117017a046c02281e90bae038c2c34045824a0a5416680e106020d9c08988030089049600085c68237038408d80010a95046e14a80e10602152c3d38128822f0a54196856481cf0a541968135106d03861668507052a0cb400485dd06ce03843f08047060215bc2cb80450fee088c1dc40e181c20a9c07340f98592000409680e90c8e0bfc07c411583f604d2089c37f047a0e12063c447018d04460888187031a1a2a088c69f03061a3a01ac111030a00d2088c03503161bc2086c6b703161bca07fc37703ce07ac26a841b01fd042e0b9816e821305cc3c6407d82e601f2016c173005900ce0b98032800300042d240b582e602d2082c173021501fe0b9807e820705cc32640ff87f21692061c173018503f60b981c481f705cc183400582e6001207cc173056901be0b9806e81ef05cc08140e181c21692079c1730bb103ae0b9816a81d305cc26440e784e6169206fc1730f2d034e0b98412819f05cc09f40cd82e61c6a064c1730efd02ee0b98820816305cc3c140af82e60512055c1730381028e0b98168812f05cc202409582e6101a048c1a90b4902360d085a480d305cc201405d8012180a02ac0410a55014e2ee804d809a06140c386d10dae0b7c355404d820a0644150403f81fe03ec066832308a60dbc11a804d0fba0f6c25c80a3066e) (q (ReplayFast.packedGroup 5 0xe0fc811d0026047400080b101ae17740028003001a02c4005805b01e601c2001c01d023a04c400080b101ae001400a80ab0bba00040588003009a008441c80af071a007a001c001075a10b40578003003d003600080ab000b047400e8001001e00142a6807500e6095c006401f80f6002a00ec0010162047406b81d703b201b200dc0130239003600686ce802f095c03040158176003c1474013800201cc000800f0bca06b40fc8087002900360c281870db1001e000800704a6095c0208013085e003405480aa801b0004003825704a601040118017001a0fb40c040178002001c12b82530082004c21780aa801b00340008013000e095c1298041037a0b2c02480fb0046001c12b80648027001c12b8253008d001e000800d005a075c003802503b2008c029800d000e008c00e838d010204cc0008039002d00360038023001a009c0408039005d0036011800104a6095c020802b00760034180845f070e10bc3b882cb0155001e01181e9000e00a400f801d0062004c00d40318052007c00e802b8046000412b809b0165006e1b68029003e007401180330001004e031800f0652000403580130036044407885dd07ae037404283d9021e0f1c2b1401d803a02da014c367004600a4013800b005a0a9c04682a480530d9c011800104a6095c020838304720334180803b092202c4060401f80520b3c1b380230002001c015825304ae026c11c843701660ca4028800f000200c40e98209003d00ae0148023006e00aa00bc10b002d00de00082cf01aa00da015c38d00460004027810b00b203241d8402986ce008c0008093070a0bec180825704aa1e9c2488355007a03141d780d3009d008e00080750652003c1b3804500fe008c099825704aa010c0f783a70752097c014809306021e9c2488351053e01bc0e884b103bd00a6000807505361b02011c075001e00041b3838304720e1417d83010536008c1d48029092a0334015402980020ddc1298029007d011603a800f0002001c1d28043067203ca021c00104aa04242594031810e01f2011c069021211ec247400d8f4e000406680b4800f01e400380890019007e0218054801b07ec195800d003e001c028846d03e60fcc0a5401f83b20032003c00d00f20cac1e180070046007c0ec803080471134006401f865601e41e18139000e003400f862702561dd41a3881b03b2023c048401f8656003400f82cb06fe0d1c40d8419082e111a00fc1fb065601e41e1801f01ca01da00fc009003e088c0458560803f0cac03c83c30272001c00687fb0c5a11ec0ec8090800f0cac1e1807902720cac022837f068e206c006800703b2) (ReplayFast.packedGroup 2 0x242e3811d0002001c0084001800a095c001800100361b02002c005001a000c00080ab006900160028001001603f40068003006a10d4219810d00be07dc025827b0d0d002e005800d800a000c00080190131002e0018056800b000c00080170629)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12729 : (runProg 6 (evenMask 217) (s12729,get4 s12729 0) p12729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h36 h62 h64 h78 h84 h87 h90 h92 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u100 := (R u36 Z1837 36)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4413 u23 23) u62 62) u87 87) u126 126)
  have u81 := (R (R (R (R Z4414 u23 23) u62 62) u87 87) u126 126)
  have u33 := (R (R (R (R Z4415 u23 23) u62 62) u87 87) u126 126)
  have u97 := (R (R (R (R Z4416 u23 23) u62 62) u87 87) u126 126)
  have u14 := (R (R (R (R (R Z5113 u23 23) u62 62) u78 78) u87 87) u126 126)
  have u20 := (R (R (R (R (R Z5338 u23 23) u62 62) u84 84) u87 87) u126 126)
  have good : Claims4 f s12729 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z1466,(R Z2781 u126 126),(R (R Z5772 u62 62) u126 126)⟩,⟨Z335,(R u36 Z1861 36),(R u109 Z3151 109),(R Z6768 u16 16)⟩,⟨(R u109 Z657 109),(R u107 Z2229 107),Z3771,(R Z7327 u16 16)⟩,⟨Z1105,Z2483,(R (R Z5228 u23 23) u87 87),Z1105⟩⟩,⟨⟨(R u65 Z69 65),(R u30 (R u14 Z1533 14) 30),(R Z2838 u87 87),Z5984⟩,⟨Z390,Z1992,Z3432,(R (R Z6828 u64 64) u128 128)⟩,⟨Z774,(R u43 (R u36 Z2251 36) 43),Z3882,Z7419⟩,⟨(R Z1142 u94 94),(R u113 Z2551 113),(R (R Z5310 u62 62) u126 126),(R Z1142 u94 94)⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),Z1611,Z2942,Z6304⟩,⟨(R u90 Z495 90),(R u36 Z2056 36),Z3553,(R (R Z6945 u64 64) u128 128)⟩,⟨(R u90 Z926 90),(R u109 Z2313 109),(R (R Z4822 u23 23) u87 87),Z7669⟩,⟨(R (R Z1250 u84 84) u87 87),(R u113 Z2616 113),(R (R (R (R Z5540 u23 23) u62 62) u87 87) u126 126),(R (R Z1250 u84 84) u87 87)⟩⟩,⟨⟨(R u65 Z239 65),Z1775,(R u107 Z3044 107),(R (R Z6628 u64 64) u128 128)⟩,⟨(R (R Z586 u16 16) u28 28),Z2176,Z3684,(R Z7173 u16 16)⟩,⟨(R u20 Z1005 20),(R u45 (R u14 Z2336 14) 45),(R (R Z4969 u23 23) u87 87),(R u20 Z1005 20)⟩,⟨Z1360,(R u113 Z2708 113),(R (R Z5578 u23 23) u87 87),Z1360⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1477,(R Z2786 u126 126),(R (R Z5833 u62 62) u126 126)⟩,⟨(R Z349 u87 87),(R u109 Z1918 109),(R Z3236 u64 64),Z6779⟩,⟨(R u109 Z664 109),(R u107 Z2238 107),Z3842,(R (R (R Z7342 u16 16) u64 64) u128 128)⟩,⟨Z1111,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z5234 u23 23) u87 87),Z1111⟩⟩,⟨⟨(R u65 Z115 65),Z1578,Z2867,(R (R Z6028 u64 64) u128 128)⟩,⟨Z395,Z1999,Z3437,Z6905⟩,⟨Z811,(R u107 Z2272 107),(R (R Z4737 u23 23) u87 87),(R (R Z7433 u64 64) u128 128)⟩,⟨(R Z1147 u94 94),(R u113 Z2555 113),(R (R Z5522 u23 23) u87 87),(R Z1147 u94 94)⟩⟩,⟨⟨(R Z188 u84 84),(R Z1622 u87 87),(R u90 Z2982 90),(R (R Z6348 u64 64) u128 128)⟩,⟨(R Z507 u78 78),Z2083,Z3578,Z6975⟩,⟨(R (R (R Z984 u81 81) u84 84) u87 87),(R u109 Z2317 109),(R (R Z4857 u62 62) u126 126),(R (R Z7681 u64 64) u128 128)⟩,⟨(R u90 Z1281 90),(R u20 Z2646 20),(R (R Z5550 u23 23) u87 87),(R u90 Z1281 90)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z1780 u97 97) u100 100),(R (R Z3077 u28 28) u64 64),(R (R Z6712 u64 64) u128 128)⟩,⟨(R (R Z590 u16 16) u28 28),Z2202,Z3716,(R (R Z7226 u64 64) u128 128)⟩,⟨(R (R Z1089 u81 81) u87 87),(R u109 Z2360 109),(R (R Z5010 u62 62) u126 126),(R (R Z1089 u81 81) u87 87)⟩,⟨(R u92 Z1391 92),(R u113 Z2718 113),(R (R Z5585 u23 23) u87 87),(R u92 Z1391 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1513 u94 94),Z2818,(R (R Z5852 u62 62) u126 126)⟩,⟨Z354,Z1950,(R Z3260 u128 128),(R (R Z6792 u64 64) u128 128)⟩,⟨Z724,Z2242,Z3861,(R (R (R Z7382 u16 16) u64 64) u128 128)⟩,⟨(R u30 Z1115 30),(R u113 Z2511 113),Z5270,(R u30 Z1115 30)⟩⟩,⟨⟨(R u65 Z125 65),Z1585,Z2878,(R (R Z6232 u64 64) u128 128)⟩,⟨Z405,Z2038,Z3460,(R Z6918 u16 16)⟩,⟨Z822,(R u45 Z2300 45),(R (R Z4749 u62 62) u126 126),Z7507⟩,⟨(R u20 Z1219 20),(R u49 Z2588 49),(R (R Z5528 u23 23) u87 87),(R u20 Z1219 20)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z2993 u126 126),(R (R Z6400 u64 64) u128 128)⟩,⟨(R u43 Z531 43),Z2091,Z3620,Z7018⟩,⟨(R u20 Z990 20),(R u109 Z2325 109),Z4888,(R (R Z7687 u64 64) u128 128)⟩,⟨(R Z1306 u81 81),Z2665,(R (R Z5567 u23 23) u87 87),(R Z1306 u81 81)⟩⟩,⟨⟨(R Z295 u78 78),(R u43 (R u36 Z1789 36) 43),Z3105,Z6749⟩,⟨(R u92 Z603 92),(R u43 Z2214 43),Z3737,(R Z7295 u16 16)⟩,⟨(R (R Z1094 u81 81) u87 87),(R u45 (R u43 Z2395 43) 45),(R (R Z5034 u62 62) u126 126),(R (R Z1094 u81 81) u87 87)⟩,⟨(R u92 (R u90 Z1442 90) 92),(R u113 Z2726 113),(R (R Z5691 u62 62) u126 126),(R u92 (R u90 Z1442 90) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1517 u94 94),Z2830,(R Z5967 u16 16)⟩,⟨Z381,Z1982,Z3324,Z6813⟩,⟨Z756,(R u43 Z2246 43),Z3866,(R (R (R Z7397 u16 16) u64 64) u128 128)⟩,⟨Z1127,(R u49 Z2524 49),Z5289,Z1127⟩⟩,⟨⟨(R u65 Z130 65),Z1602,(R Z2890 u128 128),(R Z6276 u16 16)⟩,⟨Z459,Z2049,Z3465,(R Z6927 u16 16)⟩,⟨Z828,(R u45 Z2309 45),(R (R Z4815 u23 23) u87 87),(R (R Z7617 u64 64) u128 128)⟩,⟨Z1242,(R u113 Z2604 113),(R (R Z5532 u23 23) u87 87),Z1242⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1675 u94 94) u128 128),(R u107 Z3031 107),(R (R Z6532 u64 64) u128 128)⟩,⟨(R u107 Z554 107),(R u109 (R u107 Z2140 107) 109),Z3672,(R (R Z7033 u64 64) u128 128)⟩,⟨(R u20 Z996 20),Z2329,Z4927,Z7843⟩,⟨(R u92 (R u90 Z1348 90) 92),(R (R Z2680 u84 84) u100 100),(R (R Z5571 u23 23) u87 87),(R u92 (R u90 Z1348 90) 92)⟩⟩,⟨⟨Z300,(R u36 Z1853 36),(R u109 Z3143 109),(R Z6764 u16 16)⟩,⟨Z618,(R u43 Z2225 43),Z3762,(R (R (R Z7306 u16 16) u64 64) u128 128)⟩,⟨(R u30 Z1100 30),(R u109 (R u107 Z2421 107) 109),(R (R Z5056 u62 62) u126 126),(R u30 Z1100 30)⟩,⟨(R u92 (R u90 Z1452 90) 92),Z2770,(R (R Z5752 u62 62) u126 126),(R u92 (R u90 Z1452 90) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u30 Z1471 30),(R Z2782 u126 126),Z5775⟩,⟨Z341,(R u36 Z1862 36),Z3211,(R Z6772 u16 16)⟩,⟨(R u109 Z659 109),(R u107 Z2230 107),Z3774,(R Z7328 u16 16)⟩,⟨(R u30 Z1106 30),(R Z2484 u128 128),(R (R Z5229 u23 23) u87 87),(R u30 Z1106 30)⟩⟩,⟨⟨(R u65 Z70 65),Z1572,(R Z2839 u87 87),Z6000⟩,⟨Z391,Z1993,Z3433,(R (R Z6868 u64 64) u128 128)⟩,⟨Z775,(R u43 Z2252 43),Z3883,(R (R Z7422 u64 64) u128 128)⟩,⟨(R Z1143 u94 94),(R u113 Z2552 113),(R (R Z5312 u62 62) u126 126),(R Z1143 u94 94)⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),Z1614,Z2946,Z6320⟩,⟨(R u90 Z499 90),(R u36 Z2061 36),Z3559,Z6959⟩,⟨(R u90 Z927 90),(R u109 Z2314 109),(R (R (R (R Z4824 u23 23) u62 62) u87 87) u126 126),(R (R Z7672 u64 64) u128 128)⟩,⟨(R (R Z1252 u84 84) u87 87),(R u113 Z2617 113),(R (R Z5541 u23 23) u87 87),(R (R Z1252 u84 84) u87 87)⟩⟩,⟨⟨Z247,Z1777,(R u107 Z3045 107),(R (R Z6688 u64 64) u128 128)⟩,⟨(R Z587 u16 16),Z2177,Z3707,(R Z7174 u16 16)⟩,⟨(R u20 Z1008 20),(R u45 (R u14 Z2338 14) 45),(R (R Z4975 u23 23) u87 87),(R u20 Z1008 20)⟩,⟨(R Z1383 u28 28),(R u113 Z2712 113),(R (R (R (R Z5579 u23 23) u62 62) u87 87) u126 126),(R Z1383 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1503,Z2787,(R (R Z5835 u62 62) u126 126)⟩,⟨(R Z350 u87 87),(R u109 Z1924 109),Z3237,Z6781⟩,⟨(R u30 (R u14 Z679 14) 30),(R u107 Z2239 107),Z3858,(R (R (R Z7352 u16 16) u64 64) u128 128)⟩,⟨(R u30 Z1112 30),(R u113 Z2506 113),Z5255,(R u30 Z1112 30)⟩⟩,⟨⟨(R u65 Z116 65),Z1579,Z2872,(R (R Z6100 u64 64) u128 128)⟩,⟨Z398,Z2017,Z3439,Z6913⟩,⟨Z812,(R u107 Z2274 107),Z4740,Z7479⟩,⟨Z1201,(R u113 Z2556 113),(R (R Z5524 u23 23) u87 87),Z1201⟩⟩,⟨⟨(R Z189 u100 100),(R Z1623 u87 87),(R u90 Z2987 90),Z6356⟩,⟨Z512,Z2084,Z3614,Z6978⟩,⟨(R (R (R Z985 u81 81) u84 84) u87 87),(R u109 Z2320 109),(R (R Z4866 u62 62) u126 126),Z7683⟩,⟨(R u90 Z1283 90),(R u36 (R u20 Z2647 20) 36),(R (R Z5560 u23 23) u87 87),(R u90 Z1283 90)⟩⟩,⟨⟨Z286,(R (R Z1781 u97 97) u100 100),(R (R Z3078 u28 28) u64 64),(R Z6715 u16 16)⟩,⟨(R (R Z591 u16 16) u28 28),Z2203,Z3719,Z7234⟩,⟨(R (R Z1090 u81 81) u87 87),(R u45 (R u43 Z2383 43) 45),Z5013,(R (R Z1090 u81 81) u87 87)⟩,⟨(R u92 Z1392 92),(R u113 Z2719 113),(R (R (R (R Z5586 u23 23) u62 62) u87 87) u126 126),(R u92 Z1392 92)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1514 u94 94),Z2819,(R (R Z5869 u62 62) u126 126)⟩,⟨Z356,Z1964,(R Z3261 u128 128),Z6794⟩,⟨(R Z746 u16 16),(R u43 Z2243 43),Z3862,(R (R (R Z7391 u16 16) u64 64) u128 128)⟩,⟨Z1122,(R u113 Z2512 113),Z5271,Z1122⟩⟩,⟨⟨(R u65 Z126 65),Z1588,Z2879,(R Z6236 u16 16)⟩,⟨(R u1 Z414 1),Z2041,Z3462,(R Z6919 u16 16)⟩,⟨Z823,(R u45 Z2301 45),(R (R Z4770 u23 23) u87 87),(R (R Z7511 u64 64) u128 128)⟩,⟨(R u20 Z1220 20),(R u49 Z2591 49),(R (R Z5529 u23 23) u87 87),(R u20 Z1220 20)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R u92 Z1656 92),(R u43 Z3005 43),Z6476⟩,⟨(R u107 Z542 107),Z2095,Z3653,(R (R Z7021 u64 64) u128 128)⟩,⟨(R u20 Z992 20),(R u109 Z2326 109),(R (R Z4892 u62 62) u126 126),(R (R Z7816 u64 64) u128 128)⟩,⟨(R u92 (R u90 Z1335 90) 92),(R Z2675 u100 100),(R (R Z5568 u23 23) u87 87),(R u92 (R u90 Z1335 90) 92)⟩⟩,⟨⟨(R Z297 u78 78),(R u107 Z1827 107),(R u45 Z3117 45),Z6750⟩,⟨(R u92 Z605 92),(R u43 Z2222 43),Z3758,(R Z7301 u16 16)⟩,⟨Z1095,(R u109 (R u107 Z2409 107) 109),(R (R Z5040 u62 62) u126 126),Z1095⟩,⟨(R u92 (R u90 Z1443 90) 92),Z2734,(R (R Z5705 u62 62) u126 126),(R u92 (R u90 Z1443 90) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1518,(R Z2835 u87 87),Z5970⟩,⟨Z384,Z1985,Z3328,Z6821⟩,⟨Z764,(R u43 Z2248 43),Z3875,Z7399⟩,⟨Z1128,(R u49 Z2529 49),(R (R Z5290 u62 62) u126 126),Z1128⟩⟩,⟨⟨Z139,Z1604,(R Z2891 u128 128),(R Z6284 u16 16)⟩,⟨(R u14 Z460 14),(R u36 Z2050 36),Z3467,(R (R (R Z6931 u16 16) u64 64) u128 128)⟩,⟨(R Z829 u78 78),(R u45 Z2310 45),(R (R Z4818 u23 23) u87 87),Z7624⟩,⟨Z1243,(R u113 Z2605 113),(R (R Z5534 u23 23) u87 87),Z1243⟩⟩,⟨⟨(R u65 Z232 65),Z1731,(R u107 Z3033 107),Z6604⟩,⟨(R u107 Z556 107),(R u109 (R u107 Z2141 107) 109),Z3675,(R (R Z7036 u64 64) u128 128)⟩,⟨(R u20 Z999 20),(R u45 Z2330 45),(R (R Z4935 u62 62) u126 126),(R u20 Z999 20)⟩,⟨(R u92 (R u90 Z1349 90) 92),(R u49 Z2682 49),(R (R Z5572 u23 23) u87 87),(R u92 (R u90 Z1349 90) 92)⟩⟩,⟨⟨Z309,(R u36 Z1856 36),(R u109 Z3145 109),(R Z6765 u16 16)⟩,⟨(R u45 (R u14 Z622 14) 45),(R u107 Z2226 107),Z3763,(R (R (R Z7319 u16 16) u64 64) u128 128)⟩,⟨Z1102,(R (R Z2458 u16 16) u64 64),(R (R Z5223 u23 23) u87 87),Z1102⟩,⟨(R u92 (R u90 Z1455 90) 92),Z2773,Z5761,(R u92 (R u90 Z1455 90) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u30 Z1472 30),(R Z2784 u126 126),(R (R Z5777 u62 62) u126 126)⟩,⟨Z344,(R u36 Z1863 36),(R Z3232 u64 64),(R Z6776 u16 16)⟩,⟨(R u109 Z660 109),(R u107 Z2233 107),Z3826,(R (R (R Z7331 u16 16) u64 64) u128 128)⟩,⟨(R u30 Z1109 30),(R Z2485 u128 128),(R (R Z5231 u23 23) u87 87),(R u30 Z1109 30)⟩⟩,⟨⟨(R u65 Z71 65),Z1575,Z2841,Z6010⟩,⟨Z393,Z1994,Z3434,Z6874⟩,⟨Z776,(R u107 Z2269 107),Z3884,Z7429⟩,⟨(R Z1145 u94 94),(R u113 Z2553 113),(R (R (R (R Z5429 u23 23) u62 62) u87 87) u126 126),(R Z1145 u94 94)⟩⟩,⟨⟨Z172,(R Z1619 u87 87),(R (R Z2968 u26 26) u62 62),Z6330⟩,⟨(R u90 Z501 90),(R u36 Z2068 36),Z3572,Z6967⟩,⟨(R (R Z932 u81 81) u84 84),(R u109 Z2315 109),(R (R Z4825 u23 23) u87 87),(R (R Z7677 u64 64) u128 128)⟩,⟨(R (R Z1275 u17 17) u26 26),Z2628,(R (R Z5545 u23 23) u87 87),(R (R Z1275 u17 17) u26 26)⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z1778 u97 97) u100 100),Z3052,(R (R Z6700 u64 64) u128 128)⟩,⟨(R (R Z588 u16 16) u28 28),Z2178,Z3708,(R Z7176 u16 16)⟩,⟨Z1076,(R u109 Z2356 109),(R (R (R (R Z4977 u23 23) u62 62) u87 87) u126 126),Z1076⟩,⟨(R Z1385 u28 28),(R u113 Z2713 113),(R (R (R (R Z5582 u23 23) u62 62) u87 87) u126 126),(R Z1385 u28 28)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z1506,Z2795,(R (R Z5837 u62 62) u126 126)⟩,⟨(R Z351 u87 87),(R u109 Z1925 109),Z3252,Z6788⟩,⟨(R u30 (R u14 Z688 14) 30),(R u107 Z2240 107),Z3859,(R (R (R Z7376 u16 16) u64 64) u128 128)⟩,⟨(R u30 Z1113 30),(R u113 Z2507 113),(R (R Z5256 u62 62) u126 126),(R u30 Z1113 30)⟩⟩,⟨⟨(R u65 Z117 65),Z1582,Z2873,(R Z6108 u16 16)⟩,⟨Z399,Z2018,Z3452,(R (R Z6916 u64 64) u128 128)⟩,⟨Z813,(R u107 Z2275 107),Z4745,Z7480⟩,⟨(R u20 Z1214 20),(R u113 Z2557 113),(R (R Z5525 u23 23) u87 87),(R u20 Z1214 20)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z1625,(R u90 Z2988 90),Z6372⟩,⟨(R u43 Z519 43),Z2089,Z3616,Z6980⟩,⟨(R (R Z986 u81 81) u84 84),(R u109 Z2321 109),Z4880,(R (R Z7684 u64 64) u128 128)⟩,⟨(R u90 Z1286 90),(R u36 (R u20 Z2648 20) 36),(R (R Z5562 u23 23) u87 87),(R u90 Z1286 90)⟩⟩,⟨⟨Z289,(R Z1782 u97 97),(R u92 Z3093 92),(R Z6732 u16 16)⟩,⟨(R u92 Z599 92),Z2204,Z3733,(R (R Z7237 u64 64) u128 128)⟩,⟨(R (R Z1091 u81 81) u87 87),(R u45 (R u43 Z2393 43) 45),Z5014,(R (R Z1091 u81 81) u87 87)⟩,⟨Z1412,(R u113 Z2720 113),(R (R Z5661 u62 62) u126 126),Z1412⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1515 u94 94),Z2821,(R (R Z5871 u62 62) u126 126)⟩,⟨(R Z374 u16 16),Z1965,(R Z3262 u128 128),Z6801⟩,⟨(R Z747 u16 16),(R u43 (R u36 Z2244 36) 43),Z3863,(R Z7392 u16 16)⟩,⟨Z1124,(R u113 Z2515 113),Z5273,Z1124⟩⟩,⟨⟨(R u65 Z127 65),Z1591,Z2882,(R Z6240 u16 16)⟩,⟨(R u1 Z423 1),Z2043,Z3463,(R Z6920 u16 16)⟩,⟨(R Z824 u78 78),(R u45 Z2306 45),(R (R Z4782 u62 62) u126 126),Z7574⟩,⟨Z1221,(R u113 Z2602 113),(R (R (R (R Z5530 u23 23) u62 62) u87 87) u126 126),Z1221⟩⟩,⟨⟨(R u65 Z221 65),(R u92 Z1657 92),(R u43 Z3009 43),(R (R Z6489 u64 64) u128 128)⟩,⟨(R u107 Z545 107),(R u45 (R u43 Z2103 43) 45),Z3656,Z7031⟩,⟨(R u20 Z993 20),(R u109 Z2327 109),(R (R Z4901 u62 62) u126 126),Z7833⟩,⟨(R u92 (R u90 Z1336 90) 92),(R (R Z2677 u84 84) u100 100),(R (R Z5569 u23 23) u87 87),(R u92 (R u90 Z1336 90) 92)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z1833 u97 97) u100 100),(R u45 Z3119 45),Z6752⟩,⟨(R u92 Z608 92),(R u43 Z2223 43),Z3759,(R Z7302 u16 16)⟩,⟨(R u30 Z1097 30),(R u109 (R u107 Z2419 107) 109),(R (R Z5052 u62 62) u126 126),(R u30 Z1097 30)⟩,⟨(R u92 Z1449 92),Z2750,(R (R Z5707 u62 62) u126 126),(R u92 Z1449 92)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u30 (R u14 Z1522 14) 30),(R Z2836 u87 87),Z5972⟩,⟨Z387,Z1990,Z3339,Z6824⟩,⟨Z772,(R u43 Z2249 43),Z3880,Z7406⟩,⟨Z1131,(R u49 Z2530 49),(R (R Z5296 u62 62) u126 126),Z1131⟩⟩,⟨⟨(R u20 Z158 20),Z1608,(R Z2892 u128 128),(R (R (R Z6292 u16 16) u64 64) u128 128)⟩,⟨(R u14 Z472 14),Z2052,Z3488,Z6933⟩,⟨Z883,(R u45 Z2311 45),(R (R Z4819 u23 23) u87 87),(R (R Z7629 u64 64) u128 128)⟩,⟨Z1247,(R u113 Z2613 113),(R (R Z5536 u23 23) u87 87),Z1247⟩⟩,⟨⟨(R u65 Z233 65),(R u36 Z1742 36),(R u107 Z3037 107),Z6612⟩,⟨(R u107 Z557 107),Z2155,Z3680,(R (R Z7117 u64 64) u128 128)⟩,⟨(R u20 Z1001 20),(R u45 (R u14 Z2333 14) 45),(R (R Z4967 u23 23) u87 87),(R u20 Z1001 20)⟩,⟨(R u90 Z1353 90),(R u49 Z2692 49),(R (R (R (R Z5575 u23 23) u62 62) u87 87) u126 126),(R u90 Z1353 90)⟩⟩,⟨⟨Z328,(R u36 Z1858 36),(R u109 Z3147 109),(R Z6766 u16 16)⟩,⟨(R u45 (R u14 Z628 14) 45),(R u107 Z2227 107),Z3764,(R Z7320 u16 16)⟩,⟨(R u30 Z1103 30),Z2479,(R (R Z5224 u23 23) u87 87),(R u30 Z1103 30)⟩,⟨(R u92 Z1458 92),Z2776,Z5764,(R u92 Z1458 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u30 Z1473 30),(R Z2785 u126 126),(R (R Z5821 u62 62) u126 126)⟩,⟨(R Z347 u87 87),(R u45 Z1892 45),(R Z3234 u64 64),(R (R (R Z6778 u16 16) u64 64) u128 128)⟩,⟨(R u109 Z663 109),(R u107 Z2234 107),Z3830,(R Z7339 u16 16)⟩,⟨(R u30 Z1110 30),(R Z2486 u128 128),(R (R (R (R Z5233 u23 23) u62 62) u87 87) u126 126),(R u30 Z1110 30)⟩⟩,⟨⟨Z87,Z1576,(R Z2865 u64 64),Z6012⟩,⟨Z394,Z1995,Z3436,(R (R Z6883 u64 64) u128 128)⟩,⟨Z810,(R u107 Z2271 107),Z3885,Z7430⟩,⟨(R Z1146 u94 94),(R u113 Z2554 113),(R (R Z5521 u23 23) u87 87),(R Z1146 u94 94)⟩⟩,⟨⟨Z178,(R Z1620 u87 87),(R u90 Z2976 90),Z6332⟩,⟨(R u90 Z505 90),Z2077,Z3575,(R (R Z6970 u64 64) u128 128)⟩,⟨(R (R (R Z983 u81 81) u84 84) u87 87),(R u109 Z2316 109),(R (R Z4847 u62 62) u126 126),Z7678⟩,⟨(R (R Z1279 u17 17) u26 26),(R u36 Z2645 36),(R (R (R (R Z5549 u23 23) u62 62) u87 87) u126 126),(R (R Z1279 u17 17) u26 26)⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z1779 u97 97) u100 100),(R (R Z3075 u28 28) u64 64),(R (R Z6708 u64 64) u128 128)⟩,⟨(R Z589 u28 28),Z2195,Z3712,(R (R (R Z7187 u16 16) u64 64) u128 128)⟩,⟨Z1077,(R u109 Z2357 109),(R (R Z5000 u62 62) u126 126),Z1077⟩,⟨(R u92 Z1387 92),(R u113 Z2714 113),(R (R (R (R Z5584 u23 23) u62 62) u87 87) u126 126),(R u92 Z1387 92)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1507,Z2815,(R (R Z5848 u62 62) u126 126)⟩,⟨Z353,(R Z1939 u97 97),(R Z3258 u128 128),Z6789⟩,⟨(R (R u14 Z693 14) u16 16),(R u107 Z2241 107),Z3860,(R Z7377 u16 16)⟩,⟨Z1114,(R u113 Z2508 113),Z5269,Z1114⟩⟩,⟨⟨(R u65 Z118 65),Z1584,Z2876,Z6204⟩,⟨Z403,Z2032,Z3454,(R Z6917 u16 16)⟩,⟨Z821,(R u107 Z2278 107),Z4748,(R (R Z7485 u64 64) u128 128)⟩,⟨(R u20 Z1218 20),(R u113 Z2558 113),(R (R Z5527 u23 23) u87 87),(R u20 Z1218 20)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R u30 Z1627 30),(R u90 Z2992 90),Z6384⟩,⟨(R u43 Z522 43),Z2090,Z3618,(R (R Z6981 u64 64) u128 128)⟩,⟨(R (R Z988 u81 81) u87 87),(R u109 Z2323 109),(R (R Z4881 u62 62) u126 126),(R (R Z7686 u64 64) u128 128)⟩,⟨(R u90 Z1287 90),Z2659,(R (R (R (R Z5564 u23 23) u62 62) u87 87) u126 126),(R u90 Z1287 90)⟩⟩,⟨⟨(R Z294 u78 78),Z1784,(R Z3099 u128 128),(R Z6748 u16 16)⟩,⟨Z602,(R u43 Z2213 43),Z3735,(R Z7294 u16 16)⟩,⟨(R Z1093 u81 81),(R u45 (R u43 Z2394 43) 45),(R (R Z5019 u62 62) u126 126),(R Z1093 u81 81)⟩,⟨(R u92 (R u90 Z1440 90) 92),(R u113 Z2725 113),(R (R Z5685 u62 62) u126 126),(R u92 (R u90 Z1440 90) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1516 u94 94),Z2827,(R Z5965 u16 16)⟩,⟨(R Z378 u16 16),Z1981,Z3263,(R (R Z6805 u64 64) u128 128)⟩,⟨(R Z749 u16 16),(R u43 Z2245 43),Z3864,(R (R (R Z7394 u16 16) u64 64) u128 128)⟩,⟨Z1125,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z5275 u62 62) u126 126),Z1125⟩⟩,⟨⟨(R u65 Z128 65),Z1601,Z2885,(R Z6264 u16 16)⟩,⟨Z455,Z2044,Z3464,(R Z6926 u16 16)⟩,⟨(R Z826 u78 78),(R u45 Z2307 45),(R (R Z4814 u23 23) u87 87),(R (R Z7577 u64 64) u128 128)⟩,⟨Z1241,(R u113 Z2603 113),(R (R Z5531 u23 23) u87 87),Z1241⟩⟩,⟨⟨(R u65 Z225 65),(R u92 Z1668 92),(R u43 Z3018 43),(R (R Z6492 u64 64) u128 128)⟩,⟨(R u107 Z551 107),(R u109 (R u107 Z2129 107) 109),Z3660,Z7032⟩,⟨(R u20 Z995 20),(R u109 Z2328 109),(R (R Z4903 u62 62) u126 126),Z7837⟩,⟨(R u92 (R u90 Z1347 90) 92),(R (R Z2679 u84 84) u100 100),(R (R (R (R Z5570 u23 23) u62 62) u87 87) u126 126),(R u92 (R u90 Z1347 90) 92)⟩⟩,⟨⟨(R Z299 u78 78),(R u36 Z1840 36),(R u45 Z3121 45),(R (R Z6763 u64 64) u128 128)⟩,⟨Z613,(R u43 Z2224 43),Z3760,(R Z7303 u16 16)⟩,⟨Z1098,(R u109 (R u107 Z2420 107) 109),(R (R Z5054 u62 62) u126 126),Z1098⟩,⟨(R u92 (R u90 Z1451 90) 92),Z2764,(R (R Z5730 u62 62) u126 126),(R u92 (R u90 Z1451 90) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u30 (R u14 Z1527 14) 30),(R Z2837 u87 87),Z5982⟩,⟨Z388,Z1991,Z3395,Z6825⟩,⟨Z773,(R u43 (R u36 Z2250 36) 43),Z3881,Z7411⟩,⟨Z1140,(R u113 Z2549 113),Z5307,Z1140⟩⟩,⟨⟨(R u36 Z159 36),Z1610,(R u49 Z2902 49),Z6296⟩,⟨(R u90 Z488 90),(R u36 Z2055 36),Z3496,Z6942⟩,⟨(R (R Z908 u17 17) u26 26),(R u45 Z2312 45),(R (R Z4820 u23 23) u87 87),(R (R Z7632 u64 64) u128 128)⟩,⟨(R (R Z1248 u84 84) u87 87),(R u113 Z2614 113),(R (R Z5537 u23 23) u87 87),(R (R Z1248 u84 84) u87 87)⟩⟩,⟨⟨(R u65 Z237 65),Z1774,(R u107 Z3042 107),Z6624⟩,⟨Z565,Z2175,Z3683,(R (R Z7162 u64 64) u128 128)⟩,⟨(R u20 Z1002 20),(R u45 Z2334 45),(R (R Z4968 u23 23) u87 87),(R u20 Z1002 20)⟩,⟨(R (R u90 Z1358 90) u94 94),(R u49 Z2693 49),(R (R Z5576 u23 23) u87 87),(R (R u90 Z1358 90) u94 94)⟩⟩,⟨⟨Z331,(R u36 Z1859 36),(R u109 Z3150 109),(R Z6767 u16 16)⟩,⟨(R u45 Z634 45),(R u107 Z2228 107),Z3765,(R Z7325 u16 16)⟩,⟨(R u30 Z1104 30),(R Z2482 u128 128),(R (R Z5225 u23 23) u87 87),(R u30 Z1104 30)⟩,⟨(R u92 (R Z1464 u84 84) 92),Z2779,(R (R Z5766 u62 62) u126 126),(R u92 (R Z1464 u84 84) 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12729 ok12729)
