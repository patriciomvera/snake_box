import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s35961 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162383) (lf 140750240481342) (lf 57349)) (node (lf 130303739076749) (lf 918844288233209928) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455598217) (lf 1116994970222805038) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751488355205353373736) (lf 936830095480487944) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 83572078723204) (lf 3490125) (lf 1153051260133146692) (lf 83572078723204)) (node (lf 34638441930791) (lf 112160387203118) (lf 34638441930791) (lf 34638441930791)) (node (lf 131405532717199) (lf 7379562422871689527354) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449960527) (lf 140749300662284) (lf 7449960527) (lf 7449960527))) (node (node (lf 10268893331) (lf 3375485) (lf 10268893331) (lf 10268893331)) (node (lf 1126004373065261234) (lf 102266124582952) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8120901705) (lf 9150512914241415659596) (lf 8120901705) (lf 8120901705)) (node (lf 13724936101522781798484) (lf 846770199171924010) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1368227) (lf 109964250415176) (lf 1368227) (lf 1368227)) (node (lf 141300197630113) (lf 123156845821998) (lf 141300197630113) (lf 141300197630113)) (node (lf 106994141370981130044981282) (lf 1062965521677123622) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007675) (lf 8781478931584518651940) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1204363) (lf 3326245) (lf 8707691962986127622194) (lf 1204363)) (node (lf 11142112669538808283150) (lf 1117004870861127756) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13893214411) (lf 954875276826345518) (lf 13893214411) (lf 13893214411)) (node (lf 7449960491) (lf 936839991085285384) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624500363) (lf 3408225) (lf 13624500363) (lf 13624500363)) (node (lf 105015642841239) (lf 1135007171857055798) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008921229322191048) (lf 8265069188806141919290) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 202317723713644) (lf 1153055654421626892) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 101715631349897) (lf 13087637656) (lf 101715631349897) (lf 101715631349897)) (node (lf 12685107373) (lf 131948911902760) (lf 12685107373) (lf 12685107373)) (node (lf 12765696388744587329562) (lf 9298239993616737894484) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 9298276040563618513108) (lf 846774597218435122) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 88859811084653856798556166) (lf 113262784528430) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734412128261) (lf 927843789363068986) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876069) (lf 116010826203192) (lf 1876069) (lf 1876069)) (node (lf 141304224719085) (lf 855780697364217894) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9463472261) (lf 3227955) (lf 936856486981173304) (lf 9463472261)) (node (lf 12550824083) (lf 1135039058432458864) (lf 12550824083) (lf 12550824083)) (node (lf 114912724082885) (lf 1135039055815114798) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930637) (lf 936849886690082824) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9961593105863866925062) (lf 3178861) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 66524816023593) (lf 1116998270905679936) (lf 66524816023593) (lf 66524816023593)) (node (lf 134704738771141) (lf 7822338327135587500096) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419347153) (lf 6936804512115580141582) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14832607393) (lf 123156242301024) (lf 14832607393) (lf 14832607393)) (node (lf 4362592315) (lf 918839882200645672) (lf 4362592315) (lf 4362592315)) (node (lf 15101305037) (lf 950357387305697292) (lf 15101305037) (lf 15101305037)) (node (lf 66528440393833) (lf 1044939577892864062) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 57728185999397) (lf 927848737836482614) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670170696942895236) (lf 1117002670294368328) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 1062965522885083192) (lf 15906676933) (lf 15906676933)) (node (lf 141304224751809) (lf 1153049059096592422) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 1071971073140834364) (lf 10134560903)) (node (lf 12685090965) (lf 11543969838) (lf 12685090965) (lf 12685090965)) (node (lf 8117504253868195217548) (lf 8855337975369133785142) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091565) (lf 1098992667415445512) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 151734014066692) (lf 3178869) (lf 151734014066692) (lf 151734014066692)) (node (lf 34638710399019) (lf 1008919576429985870) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777863) (lf 9298276011418640646208) (lf 1777863) (lf 1777863)) (node (lf 111830139851395719213236274) (lf 140748226986004) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12751913102) (lf 102265520603176) (lf 12751913102) (lf 12751913102)) (node (lf 175926223028284) (lf 1117005965339246632) (lf 175926223028284) (lf 175926223028284)) (node (lf 123709890896033) (lf 14161412256) (lf 123709890896033) (lf 123709890896033)) (node (lf 136905641238713) (lf 140753461575790) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8633913990596238000266) (lf 900825483422728227) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729259986953) (lf 1117024660526923888) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 129756533751916) (lf 16577781927) (lf 16577781927)) (node (lf 3219847) (lf 1044949474168602666) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155655) (lf 3490065) (lf 127557308907624) (lf 155655)) (node (lf 8707709974640019669132) (lf 1117002666804314147) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668971721) (lf 927847081589604398) (lf 128107668971721) (lf 128107668971721)) (node (lf 136905372803301) (lf 1071944681372106760) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 109961364447364) (lf 3490127) (lf 140753059315816) (lf 109961364447364)) (node (lf 93696104730989123407855638) (lf 131951596797998) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1071971074416623758) (lf 8855301948771138011194) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7449731119) (lf 936849886958518284) (lf 7449731119) (lf 7449731119))) (node (node (lf 1237139) (lf 3539325) (lf 1237139) (lf 1237139)) (node (lf 68723839311931) (lf 113261241024552) (lf 68723839311931) (lf 68723839311931)) (node (lf 14564368537) (lf 9298113888429124780108) (lf 14564368537) (lf 14564368537)) (node (lf 139104664576213) (lf 97868347342898) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1315073083908046852) (lf 116561320181844) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 9445602264933595480224) (lf 837769597792239670) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1876163) (lf 950357389318963242) (lf 1876163) (lf 1876163)) (node (lf 16846315707) (lf 1153025969217847332) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 7158066364012550996100) (lf 3326247) (lf 140751448457266) (lf 7158066364012550996100)) (node (lf 131954281685164) (lf 1117005970372755534) (lf 131954281685164) (lf 131954281685164)) (node (lf 13893197963) (lf 954876376337989678) (lf 13893197963) (lf 13893197963)) (node (lf 15906726059) (lf 936842190108573704) (lf 15906726059) (lf 15906726059))) (node (node (lf 5167489029) (lf 3514795) (lf 5167489029) (lf 5167489029)) (node (lf 105015642742935) (lf 927843788020891706) (lf 105015642742935) (lf 105015642742935)) (node (lf 1080987069898653896) (lf 9150593969139103825978) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419363565) (lf 140748226936846) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7969822190145161576596) (lf 102264782405667) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1581245) (lf 900819985864507432) (lf 1581245) (lf 1581245)) (node (lf 1728715) (lf 9298276029010826690656) (lf 1728715) (lf 1728715)) (node (lf 8121147495) (lf 846777895753318456) (lf 8121147495) (lf 8121147495))) (node (node (lf 100066766635142) (lf 131952334995502) (lf 100066766635142) (lf 100066766635142)) (node (lf 117111747322053) (lf 1116994973712973882) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 127557510234216) (lf 7047258149) (lf 7047258149)) (node (lf 9445872513900345131196) (lf 8560090982201348735014) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10000375941) (lf 3178809) (lf 1098992670636671032) (lf 10000375941)) (node (lf 8929061901273685835922) (lf 11543969832) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 112713566560397) (lf 7527109351664846848054) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429734148749317144652) (lf 7231970428395444469768) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1006739465) (lf 3309933) (lf 1006739465) (lf 1006739465)) (node (lf 1405189058732695592) (lf 954873082366558280) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 9003002018649834406084) (lf 7822347334334842257472) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419314353) (lf 936852086116024334) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 120957017686156) (lf 131951596798019) (lf 120957017686156) (lf 120957017686156)) (node (lf 34638576148527) (lf 1135012667535654952) (lf 34638576148527) (lf 34638576148527)) (node (lf 16980353237) (lf 116012436520972) (lf 16980353237) (lf 16980353237)) (node (lf 13872496543863466033208) (lf 140750240350270) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10920940896786378440712) (lf 1116992774085738550) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 4899528711) (lf 1008918478260535372) (lf 4899528711) (lf 4899528711)) (node (lf 15369543845) (lf 1044951124644003900) (lf 15369543845) (lf 15369543845)) (node (lf 141303956250849) (lf 140749300908074) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 1153052359107919932) (lf 11208351879)) (node (lf 16443187349) (lf 109962706747464) (lf 16443187349) (lf 16443187349)) (node (lf 8707854109071898083468) (lf 8265060179407863906358) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127393965) (lf 1153052355618258952) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10268876947) (lf 3309941) (lf 10268876947) (lf 10268876947)) (node (lf 67624059232299) (lf 1008922874964869204) (lf 67624059232299) (lf 67624059232299)) (node (lf 2023635) (lf 7822347338732888768584) (lf 2023635) (lf 2023635)) (node (lf 16846348531) (lf 1153024868632461332) (lf 16846348531) (lf 16846348531))) (node (node (lf 12953329817) (lf 116559171977256) (lf 12953329817) (lf 12953329817)) (node (lf 141300197744829) (lf 1117009263874179112) (lf 141300197744829) (lf 141300197744829)) (node (lf 141302345375905) (lf 17181597856) (lf 141302345375905) (lf 141302345375905)) (node (lf 141303956054201) (lf 6789149506826970382372) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 97318390292621) (lf 918839882200645667) (lf 97318390292621) (lf 97318390292621)) (node (lf 12101532535098123534404) (lf 900819985864507438) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 62129454243913) (lf 1062977069569114216) (lf 62129454243913) (lf 62129454243913)) (node (lf 3293443) (lf 1071954579661111346) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 17181573296) (lf 1138821)) (node (lf 61026049810471) (lf 1135017068199903304) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262142083443769540) (lf 1135012667535654958) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117024664621465828) (lf 6789140484234552836104) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 2885787659) (lf 3490133) (lf 1153051262549065832) (lf 2885787659)) (node (lf 101717107957911) (lf 864791194214334518) (lf 101717107957911) (lf 101717107957911)) (node (lf 132505178595533) (lf 7822320309438543102010) (lf 132505178595533) (lf 132505178595533)) (node (lf 1080995317913796814) (lf 1153025967607234572) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12282159239) (lf 3441023) (lf 12282159239) (lf 12282159239)) (node (lf 173731159187514) (lf 136350985551912) (lf 173731159187514) (lf 173731159187514)) (node (lf 16711885001) (lf 9298239989218691383372) (lf 16711885001) (lf 16711885001)) (node (lf 139104933028053) (lf 107763951992900) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1315106069256880132) (lf 136352529481848) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 614467) (lf 927841590339813430) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 950367284923760682) (lf 1892547) (lf 1892547)) (node (lf 68727732084845) (lf 1153049058962374692) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 2483101701) (lf 3195179) (lf 936852088934596664) (lf 2483101701)) (node (lf 131954281685164) (lf 1117009268907638868) (lf 131954281685164) (lf 131954281685164)) (node (lf 59928551710733) (lf 1008922871206674478) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250155) (lf 882802293115224072) (lf 16846250155) (lf 16846250155))) (node (node (lf 11610988677) (lf 3228003) (lf 11610988677) (lf 11610988677)) (node (lf 9076653869361651925142) (lf 1116994972370796602) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728707) (lf 7527172407557188288576) (lf 1728707) (lf 1728707)) (node (lf 132507192074449) (lf 855780695753605134) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3959644179) (lf 107215269855296) (lf 3959644179) (lf 3959644179)) (node (lf 16980123837) (lf 1116992771199516712) (lf 16980123837) (lf 16980123837)) (node (lf 1810525) (lf 114358336774152) (lf 1810525) (lf 1810525)) (node (lf 974903) (lf 1044936279357980728) (lf 974903) (lf 974903))) (node (node (lf 1035927981061849222) (lf 138549404860462) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111478853765) (lf 954868685662224448) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 17181597872) (lf 7852564549) (lf 7852564549)) (node (lf 9445872510601273245884) (lf 8781478932684030279718) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13221666949) (lf 3178813) (lf 1153052358839484472) (lf 13221666949)) (node (lf 16443187379) (lf 105563317338152) (lf 16443187379) (lf 16443187379)) (node (lf 114912724033677) (lf 9150422830154240180278) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091627) (lf 1153025967338799112) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 18253709320) (lf 3375473) (lf 18253709320) (lf 18253709320)) (node (lf 136901614297241) (lf 1135017067461705800) (lf 136901614297241) (lf 136901614297241)) (node (lf 9003002017000365523092) (lf 8265096213702441074752) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445818464107210014896) (lf 1153029266276384782) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10805764239) (lf 136349643374659) (lf 10805764239) (lf 10805764239)) (node (lf 12953575611) (lf 954875276826345512) (lf 12953575611) (lf 12953575611)) (node (lf 2072797) (lf 140751649472524) (lf 2072797) (lf 2072797)) (node (lf 136905775554793) (lf 127557308776552) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10994736874783047434250) (lf 864793393975787578) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13893181639) (lf 1117005968829251662) (lf 13893181639) (lf 13893181639)) (node (lf 7047274535) (lf 140750105501756) (lf 7047274535) (lf 7047274535)) (node (lf 1157563659344281824) (lf 7010591503803715354666) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 7305658333200028598407) (lf 3342661) (lf 1044949475510779966) (lf 7305658333200028598407)) (node (lf 846777896962130068) (lf 123156846280800) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1504262753983479822) (lf 8265096208204882935862) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 9298240007368015970476) (lf 855771899526365196) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1253525) (lf 3408249) (lf 1253525) (lf 1253525)) (node (lf 94905178124558541550600218) (lf 1080987066072694880) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023575) (lf 8265096218100487585864) (lf 2023575) (lf 2023575)) (node (lf 2007157) (lf 114360216453156) (lf 2007157) (lf 2007157))) (node (node (lf 15100813465) (lf 136350381572136) (lf 15100813465) (lf 15100813465)) (node (lf 106115691323553) (lf 1117024657037197352) (lf 106115691323553) (lf 106115691323553)) (node (lf 1153045214430625952) (lf 116012436717604) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 9445854497302812229816) (lf 8781397866791225835556) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 130303739125901) (lf 1008911880586788928) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455614661) (lf 1116992771199516718) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642281) (lf 140753327775852) (lf 66528037642281) (lf 66528037642281)) (node (lf 3449251) (lf 882808892869345340) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 140753461706862) (lf 1138823)) (node (lf 34637770711055) (lf 1008918477656555596) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560262142083443769480) (lf 1008916274136809518) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117024664621449416) (lf 1153011673687425032) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 11476770955) (lf 3359067) (lf 1153055660864077932) (lf 11476770955)) (node (lf 135802505339063) (lf 954863186761908278) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709085556937) (lf 9298059835337991585850) (lf 123709085556937) (lf 123709085556937)) (node (lf 131957436235982) (lf 140751448145932) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 88520954912905) (lf 10939990056) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953559227) (lf 105557411610664) (lf 12953559227) (lf 12953559227)) (node (lf 761931) (lf 9298113889528636407886) (lf 761931) (lf 761931)) (node (lf 139104664461525) (lf 130853696176238) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1368103) (lf 107214866432046) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 1116992774689718326) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 1071972721200316458) (lf 1925283) (lf 1925283)) (node (lf 14020088513050138345532) (lf 792727004045983782) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4630618117) (lf 3326251) (lf 1153024871048380472) (lf 4630618117)) (node (lf 11289920815357025861650) (lf 1117015863829921888) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12249052438445024641036) (lf 1080987063388209198) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68727060930667) (lf 140749300629512) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1171471) (lf 3228009) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 927847086555775040) (lf 1515577) (lf 1515577)) (node (lf 64327135043605) (lf 8855337980866691924032) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507191877809) (lf 140749300678670) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12684894357) (lf 112163273506892) (lf 12684894357) (lf 12684894357)) (node (lf 16980091053) (lf 1008908577555300392) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 140751649439752) (lf 6241820749) (lf 6241820749)) (node (lf 16577880247) (lf 114361827065916) (lf 16577880247) (lf 16577880247))) (node (node (lf 31338833174537) (lf 878307492667850806) (lf 31338833174537) (lf 31338833174537)) (node (lf 125908377182341) (lf 918844286689706056) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443580645) (lf 1098994319501459506) (lf 16443580645) (lf 16443580645)) (node (lf 210014640652350) (lf 1153024869840420902) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1006706695) (lf 3326269) (lf 936856487249608764) (lf 1006706695)) (node (lf 12013838485) (lf 123155503644712) (lf 12013838485) (lf 12013838485)) (node (lf 121509793800333) (lf 8855301946572114755638) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307900154029) (lf 1153029265873731592) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184537) (lf 1080976070956417100) (lf 136902151184537) (lf 136902151184537)) (node (lf 974919) (lf 8855446067257749012544) (lf 974919) (lf 974919)) (node (lf 9445818463007429755056) (lf 1153052356020912142) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10738647182) (lf 11544059944) (lf 10738647182) (lf 10738647182)) (node (lf 1581121) (lf 1135019264605519912) (lf 1581121) (lf 1581121)) (node (lf 193520556802136) (lf 950352989795991572) (lf 193520556802136) (lf 193520556802136)) (node (lf 136905775456441) (lf 17181573280) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 129204227498123) (lf 1008913531397734458) (lf 129204227498123) (lf 129204227498123)) (node (lf 13893165191) (lf 1135023665873649748) (lf 13893165191) (lf 13893165191)) (node (lf 15638257863) (lf 1044951125180874820) (lf 15638257863) (lf 15638257863)) (node (lf 1157561459784024256) (lf 1153024870108856362) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 4899282953) (lf 3457353) (lf 1153052359242137662) (lf 4899282953)) (node (lf 1098981675520786580) (lf 100065759117358) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 131405666967755) (lf 9298167919530025418806) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211047) (lf 1153011673955860492) (lf 7584211047) (lf 7584211047))) (node (node (lf 14295408773) (lf 3506553) (lf 14295408773) (lf 14295408773)) (node (lf 138001528610995) (lf 1135039057694261360) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973385289) (lf 9298167929425630068808) (lf 5973385289) (lf 5973385289)) (node (lf 66528306045013) (lf 114360350670886) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 319523) (lf 13087637550) (lf 319523) (lf 319523)) (node (lf 141300197728433) (lf 109962706092078) (lf 141300197728433) (lf 141300197728433)) (node (lf 942181) (lf 116010289250342) (lf 942181) (lf 942181)) (node (lf 2056315) (lf 1044931881579905060) (lf 2056315) (lf 2056315))) (node (node (lf 103915728511117) (lf 1116999922857476160) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455614601) (lf 927843783054671918) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751488355205487820840) (lf 936825697433911304) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178765) (lf 140750106263612) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 90117) (lf 3375377) (lf 114362364067908) (lf 90117)) (node (lf 6936768500368374268044) (lf 954873085252239432) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107668906181) (lf 1135009369000722478) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803303) (lf 96767761776648) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 900803497552822404) (lf 3359055) (lf 1153052359644790852) (lf 900803497552822404)) (node (lf 31339772698647) (lf 113259898847278) (lf 31339772698647) (lf 31339772698647)) (node (lf 1071971074416656582) (lf 7527136375461634375738) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7449960495) (lf 6789203536828359393292) (lf 7449960495) (lf 7449960495))) (node (node (lf 1253527) (lf 3391869) (lf 1253527) (lf 1253527)) (node (lf 1126004373065261226) (lf 105564659515432) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 15101272277) (lf 8265096220299510841420) (lf 15101272277) (lf 15101272277)) (node (lf 13724936103172250566740) (lf 855777398426681386) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1400995) (lf 112161730093132) (lf 1400995) (lf 1400995)) (node (lf 7121298999747529801888) (lf 131952938975278) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1892581) (lf 1098994318696153126) (lf 1892581) (lf 1892581)) (node (lf 16980599027) (lf 1153022670682914852) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1335435) (lf 3162407) (lf 1153022671622438962) (lf 1335435)) (node (lf 11142328850567594819598) (lf 1135019269370642508) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15772262603) (lf 1008918473160097838) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 8560036922513145774088) (lf 16040960235) (lf 16040960235))) (node (node (lf 909820592747806859) (lf 3440993) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 135802505322675) (lf 864793393237590074) (lf 135802505322675) (lf 135802505322675)) (node (lf 1080978823360118984) (lf 8855392020763685584954) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 202317723713640) (lf 96767761825806) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 119309428007049) (lf 10939990062) (lf 119309428007049) (lf 119309428007049)) (node (lf 139100906021037) (lf 138546786975784) (lf 139100906021037) (lf 139100906021037)) (node (lf 1810643) (lf 9298276022413756923988) (lf 1810643) (lf 1810643)) (node (lf 2023543) (lf 855781796473192498) (lf 2023543) (lf 2023543))) (node (node (lf 88859811120682653817520134) (lf 116559171977262) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 954865387127341114) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 116011094638652) (lf 7315726437) (lf 7315726437)) (node (lf 141304224653533) (lf 114361021808678) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 10000343173) (lf 3277107) (lf 1153029269094957112) (lf 10000343173)) (node (lf 16308986035) (lf 1135039060579942512) (lf 16308986035) (lf 16308986035)) (node (lf 130306155323595) (lf 1135043453861691438) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792429645) (lf 8560117987306438590472) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 13892706443) (lf 3195245) (lf 13892706443) (lf 13892706443)) (node (lf 1405158271937331240) (lf 1135012669415194688) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 119311307415701) (lf 8265060184905422045248) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419347121) (lf 7231952417295469838350) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12684796045) (lf 123158389784672) (lf 12684796045) (lf 12684796045)) (node (lf 35738356211759) (lf 927847081589604392) (lf 35738356211759) (lf 35738356211759)) (node (lf 16980386013) (lf 950360685840629772) (lf 16980386013) (lf 16980386013)) (node (lf 66528306077753) (lf 1062953976402378814) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 57727112224777) (lf 1008913531129298998) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172895966150788) (lf 1135017068803883080) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 140751649833016) (lf 15906676901) (lf 15906676901)) (node (lf 141304224686305) (lf 1153052357631524902) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 11208302727) (lf 3506497) (lf 140751448539196) (lf 11208302727)) (node (lf 16443220153) (lf 100067102097462) (lf 16443220153) (lf 16443220153)) (node (lf 8707800064226900869260) (lf 9150485880549023481910) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057627309) (lf 140751448113160) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1243039678052057092) (lf 3195253) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 34638710399003) (lf 1080977170468044878) (lf 34638710399003) (lf 34638710399003)) (node (lf 2023641) (lf 7822338331533634011208) (lf 2023641) (lf 2023641)) (node (lf 16577896691) (lf 114361021661204) (lf 16577896691) (lf 16577896691))) (node (node (lf 1319065) (lf 107214866432040) (lf 1319065) (lf 1319065)) (node (lf 175926223028280) (lf 1135020364117164072) (lf 175926223028280) (lf 175926223028280)) (node (lf 141302345441489) (lf 14161674400) (lf 141302345441489) (lf 141302345441489)) (node (lf 136905641107641) (lf 140753864228980) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1053944578863022218) (lf 900825489529700416) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 57730333745221) (lf 1135043457082949752) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 134154580263028) (lf 15503777959) (lf 15503777959)) (node (lf 3227907) (lf 140751448391722) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 155659) (lf 3522833) (lf 129756332163180) (lf 155659)) (node (lf 8707709976289488437388) (lf 1117002669690388552) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311039013001) (lf 954868679756480558) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789388489) (lf 140748226887688) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1138699) (lf 3375445) (lf 140753327751276) (lf 1138699)) (node (lf 93696104730989123407757334) (lf 136349643374638) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1071970524325265550) (lf 9150449853951027707962) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 110620845065368920025317422) (lf 936852085981806604) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12282159251) (lf 3359103) (lf 12282159251) (lf 12282159251)) (node (lf 173727132655674) (lf 116559775957032) (lf 173727132655674) (lf 173727132655674)) (node (lf 15101272265) (lf 8855446073854818779212) (lf 15101272265) (lf 15101272265)) (node (lf 16980549875) (lf 101166882226232) (lf 16980549875) (lf 16980549875))) (node (node (lf 1315106069458231330) (lf 123158389948512) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 9445602263833815416992) (lf 864791195556511798) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1876131) (lf 950360687853895722) (lf 1876131) (lf 1876131)) (node (lf 16846250171) (lf 1153029267752779812) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1089541) (lf 3424553) (lf 1153052358436831282) (lf 1089541)) (node (lf 16107577516) (lf 1135020368882270286) (lf 16107577516) (lf 16107577516)) (node (lf 8634004080183119200394) (lf 1008919572671741998) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846282987) (lf 1153014972222357512) (lf 16846282987) (lf 16846282987))) (node (node (lf 1207006482449645572) (lf 3539297) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 135802505322663) (lf 954865385785163834) (lf 135802505322663) (lf 135802505322663)) (node (lf 696403) (lf 9298167921729048674362) (lf 696403) (lf 696403)) (node (lf 132507192107217) (lf 1153011674090078222) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7969822186296669536392) (lf 102265521373242) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16980123837) (lf 918834384642424872) (lf 16980123837) (lf 16980123837)) (node (lf 2056403) (lf 950352988990685192) (lf 2056403) (lf 2056403)) (node (lf 8121147447) (lf 855785095008075832) (lf 8121147447) (lf 8121147447))) (node (node (lf 126456052375714) (lf 131954482479150) (lf 126456052375714) (lf 126456052375714)) (node (lf 125907840344261) (lf 1135009372222488634) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852630117) (lf 129756533489772) (lf 7852630117) (lf 7852630117)) (node (lf 9445872513900345000124) (lf 6936804525309719674918) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074117765) (lf 3211577) (lf 140751448506424) (lf 11074117765)) (node (lf 12685090995) (lf 10200924200) (lf 12685090995) (lf 12685090995)) (node (lf 130305886871693) (lf 7822257256844736544822) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429788193594314408012) (lf 936852085713371144) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 149534520999944) (lf 3342701) (lf 149534520999944) (lf 149534520999944)) (node (lf 12953526455) (lf 1008916277895102536) (lf 12953526455) (lf 12953526455)) (node (lf 8117540287063797563540) (lf 8265069192104676802624) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132506789224625) (lf 1153024868229808142) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 120958896832660) (lf 131954482806896) (lf 120958896832660) (lf 120958896832660)) (node (lf 4228341815) (lf 1080973869248479272) (lf 4228341815) (lf 4228341815)) (node (lf 1810645) (lf 1044951121422778380) (lf 1810645) (lf 1810645)) (node (lf 13872496543862660726840) (lf 114362363936836) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1400875) (lf 1116999922186387510) (lf 1400875) (lf 1400875)) (node (lf 6912860231) (lf 1135019267827138636) (lf 6912860231) (lf 6912860231)) (node (lf 9003074085041038983332) (lf 1062965523153518652) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141303956250817) (lf 8560090984400371990570) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 1153055657642852412) (lf 13355835527)) (node (lf 12684927125) (lf 112161730003020) (lf 12684927125) (lf 12684927125)) (node (lf 1695823) (lf 8855355989767643299894) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167116) (lf 1153055654153191432) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1220755) (lf 3342709) (lf 1220755) (lf 1220755)) (node (lf 34638576115755) (lf 1080980469002928212) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728663) (lf 8265069196502723313736) (lf 1728663) (lf 1728663)) (node (lf 16577880243) (lf 1153049057888632852) (lf 16577880243) (lf 16577880243))) (node (node (lf 15100813465) (lf 123156241842216) (lf 15100813465) (lf 15100813465)) (node (lf 106115691389105) (lf 1135023662652096552) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214430691536) (lf 950352990869733412) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 136904835801273) (lf 7231871364596804927524) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 130304007577771) (lf 918841539252813888) (lf 130304007577771) (lf 130304007577771)) (node (lf 12101460469257547055112) (lf 918834384642424878) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 66528037642341) (lf 1099005866588143720) (lf 66528037642341) (lf 66528037642341)) (node (lf 3318163) (lf 140749435174962) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3293461) (lf 1062977067220303976) (lf 1204357)) (node (lf 34637770743823) (lf 1135017070347386952) (lf 34637770743823) (lf 34637770743823)) (node (lf 7969930299079227113608) (lf 918844280247222318) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1080992019110461640) (lf 936838891573641224) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 2885804043) (lf 3359063) (lf 1153052362060709992) (lf 2885804043)) (node (lf 135802102669491) (lf 900819991233364022) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709085573321) (lf 8265042167208377647162) (lf 123709085573321) (lf 123709085573321)) (node (lf 131957436268774) (lf 936856484028383244) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 88520954929289) (lf 3473791) (lf 88520954929289) (lf 88520954929289)) (node (lf 173731159212093) (lf 138550008840232) (lf 173731159212093) (lf 173731159212093)) (node (lf 14564270233) (lf 9298276018015710412876) (lf 14564270233) (lf 14564270233)) (node (lf 16980582645) (lf 13960085664) (lf 16980582645) (lf 16980582645))) (node (node (lf 11611185285) (lf 138550009159804) (lf 11611185285) (lf 11611185285)) (node (lf 1614019) (lf 954863188104085558) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 116012436766762) (lf 1892515) (lf 1892515)) (node (lf 68727329366077) (lf 1153051257985663012) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4630585349) (lf 3244331) (lf 8707709980683172020280) (lf 4630585349)) (node (lf 11289668611578869858322) (lf 1135023665269669972) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 59929625468997) (lf 1080980466318344238) (lf 59929625468997) (lf 59929625468997)) (node (lf 15772246187) (lf 114361021562888) (lf 15772246187) (lf 15772246187))) (node (node (lf 13758472325) (lf 3309923) (lf 13758472325) (lf 13758472325)) (node (lf 9076626847213796245654) (lf 1135009370880311354) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1990867) (lf 7600959383852160712768) (lf 1990867) (lf 1990867)) (node (lf 132507192074417) (lf 882802293517877262) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3959644171) (lf 109962102767688) (lf 3959644171) (lf 3959644171)) (node (lf 1548461) (lf 1135007169977434152) (lf 1548461) (lf 1548461)) (node (lf 6510321749) (lf 116012436488200) (lf 6510321749) (lf 6510321749)) (node (lf 16712130803) (lf 1098979474886524984) (lf 16712130803) (lf 16712130803))) (node (node (lf 31338833174565) (lf 138551552344110) (lf 31338833174565) (lf 31338833174565)) (node (lf 125907571875973) (lf 1008911881190768704) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564517) (lf 950362887414054962) (lf 7852564517) (lf 7852564517)) (node (lf 210014909153390) (lf 1153022670817132582) (lf 210014909153390) (lf 210014909153390)))) (node (node (node (lf 13221798021) (lf 3195197) (lf 1153055657374416952) (lf 13221798021)) (node (lf 12685041829) (lf 112160387203112) (lf 12685041829) (lf 12685041829)) (node (lf 130306960662733) (lf 9297996782744185028662) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057873101) (lf 936856483759947784) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1204243) (lf 3408241) (lf 1204243) (lf 1204243)) (node (lf 12953526425) (lf 927853683625541708) (lf 12953526425) (lf 12953526425)) (node (lf 729159) (lf 8855392024062220468288) (lf 729159) (lf 729159)) (node (lf 8892402629997261095088) (lf 140751448162318) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12819112087) (lf 136352529318008) (lf 12819112087) (lf 12819112087)) (node (lf 12953575607) (lf 1008918473160097832) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 950352989393338382) (lf 1843297) (lf 1843297)) (node (lf 136905775554745) (lf 129756332032108) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10994736881380117200906) (lf 878307492936286266) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15503794375) (lf 1135020367338766414) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 140751649865788) (lf 7449927719) (lf 7449927719)) (node (lf 1157563659344281792) (lf 8707691958588081111082) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 1122313) (lf 3162439) (lf 1071971073275052094) (lf 1122313)) (node (lf 1098981675520901284) (lf 131952939303024) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1504262753983447054) (lf 8855392018564662329398) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 9298240007367613317292) (lf 114359947853836) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14295441557) (lf 3424633) (lf 14295441557) (lf 14295441557)) (node (lf 94905178124557991190806554) (lf 1117015863091724384) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1108004269683425430) (lf 9150539933640156676168) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 68727597867123) (lf 140748495519780) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15101075617) (lf 136352529055784) (lf 15101075617) (lf 15101075617)) (node (lf 141300197744817) (lf 1135043453861691432) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214162190496) (lf 1044951123033391140) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 9187586568371679461560) (lf 1153012775078117412) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 103915728511141) (lf 1008913531800387648) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595147973) (lf 1135007169977434158) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 140753461993582) (lf 62129453998121) (lf 62129453998121)) (node (lf 3514795) (lf 114361827196988) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 140753864360052) (lf 1204359)) (node (lf 61027123585063) (lf 1008918479804039244) (lf 61027123585063) (lf 61027123585063)) (node (lf 8560262142083443753096) (lf 1080973869248479278) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1925227) (lf 792724803009429512) (lf 1925227) (lf 1925227))) (node (node (lf 13624254603) (lf 3391835) (lf 1153055660998295662) (lf 13624254603)) (node (lf 101717107859607) (lf 1008906382290452534) (lf 101717107859607) (lf 101717107859607)) (node (lf 132505178579145) (lf 7822338323837052616762) (lf 132505178579145) (lf 132505178579145)) (node (lf 131407344877774) (lf 1153049057351761932) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 101715631349909) (lf 13087473704) (lf 101715631349909) (lf 101715631349909)) (node (lf 12685107373) (lf 109955994992680) (lf 12685107373) (lf 12685107373)) (node (lf 1007709) (lf 9150593980134220103758) (lf 1007709) (lf 1007709)) (node (lf 16980549861) (lf 134152231059572) (lf 16980549861) (lf 16980549861))) (node (node (lf 30239724216359) (lf 107215269134382) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412161093) (lf 1135007173199233078) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 1098994318964588586) (lf 1990851) (lf 1990851)) (node (lf 141304224768245) (lf 801737501835673638) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 2483200005) (lf 3359023) (lf 7231979461982978293816) (lf 2483200005)) (node (lf 12550856883) (lf 1117015865977405536) (lf 12550856883) (lf 12550856883)) (node (lf 12249124496039062568972) (lf 1117015860944044078) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129722712141) (lf 936846588155150344) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 3154239495) (lf 3260777) (lf 3154239495) (lf 3154239495)) (node (lf 35737953558569) (lf 954868684320047168) (lf 35737953558569) (lf 35737953558569)) (node (lf 102762974726248130400632900) (lf 9150485886046581620800) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419347177) (lf 6789203537927871021070) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14832378005) (lf 113262785134670) (lf 14832378005) (lf 14832378005)) (node (lf 1564735) (lf 1080966172666970152) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 950350790235832332) (lf 8389369941) (lf 8389369941)) (node (lf 16577781943) (lf 1071960076145508412) (lf 16577781943) (lf 16577781943))) (node (node (lf 57728185999399) (lf 900827140072210486) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670172896167502018) (lf 927851485944463432) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 140751649783858) (lf 15638241477) (lf 15638241477)) (node (lf 1720442135784570942) (lf 1044949473900167206) (lf 1720442135784570942) (lf 1720442135784570942)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 1153029269363392572) (lf 2617319431)) (node (lf 16443138213) (lf 131951596797992) (lf 16443138213) (lf 16443138213)) (node (lf 130305886822541) (lf 9298023804341949300790) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823949) (lf 1044949471886901256) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12013707411) (lf 3506545) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120780440) (lf 1117004867975446604) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 581655) (lf 9150593972437638709312) (lf 581655) (lf 581655)) (node (lf 1990771) (lf 96767761874964) (lf 1990771) (lf 1990771))) (node (node (lf 12751995030) (lf 13087637544) (lf 12751995030) (lf 12751995030)) (node (lf 35738356260921) (lf 954876376337989672) (lf 35738356260921) (lf 35738356260921)) (node (lf 23623114844) (lf 116010289102868) (lf 23623114844) (lf 23623114844)) (node (lf 141303956283625) (lf 140753058922600) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 837764100167843978) (lf 1080971125435793466) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15503777927) (lf 1080987067414872160) (lf 15503777927) (lf 15503777927)) (node (lf 15638257831) (lf 1098994320709419076) (lf 15638257831) (lf 15638257831)) (node (lf 9482761497348356702400) (lf 1153025969620500522) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 9740205152082650513412) (lf 3293515) (lf 140751448604740) (lf 9740205152082650513412)) (node (lf 1499191) (lf 102264782405678) (lf 1499191) (lf 1499191)) (node (lf 114912858300559) (lf 9150666024534118629430) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211023) (lf 1153012773467504652) (lf 7584211023) (lf 7584211023))) (node (node (lf 1745045) (lf 3539321) (lf 1745045) (lf 1745045)) (node (lf 138001528610987) (lf 1135043455740772472) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901717) (lf 9298239987019668127816) (lf 8120901717) (lf 8120901717)) (node (lf 68727329300565) (lf 140748629737510) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 352291) (lf 102266125443130) (lf 352291) (lf 352291)) (node (lf 106115288670369) (lf 112161729380398) (lf 106115288670369) (lf 106115288670369)) (node (lf 876647) (lf 950362886608748582) (lf 876647) (lf 876647)) (node (lf 1024123) (lf 140749300858916) (lf 1024123) (lf 1024123))) (node (node (lf 130304812916909) (lf 1135012670153392192) (lf 130304812916909) (lf 130304812916909)) (node (lf 128106595147913) (lf 954865381221548078) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807456308923179341512744) (lf 1152998479547695112) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244301) (lf 882809992380973118) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155653) (lf 3408145) (lf 1062957276011003972) (lf 155653)) (node (lf 8707709976289488486564) (lf 1008916280780783688) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119310502109321) (lf 900825483422728238) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789404873) (lf 855771899257929736) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 109960357789828) (lf 3408207) (lf 1153055658179723332) (lf 109960357789828)) (node (lf 65424767508519) (lf 116558433779758) (lf 65424767508519) (lf 65424767508519)) (node (lf 936862535504150670) (lf 7822284280641524072506) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7449927759) (lf 1153019370537369612) (lf 7449927759) (lf 7449927759))) (node (node (lf 10268893319) (lf 3416479) (lf 10268893319) (lf 10268893319)) (node (lf 1126003273486450858) (lf 109962706092072) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 14564368585) (lf 8855392030659290234956) (lf 14564368585) (lf 14564368585)) (node (lf 139104933028083) (lf 114360619106346) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1466531) (lf 113262785298510) (lf 1466531) (lf 1466531)) (node (lf 9445602264933595545776) (lf 136350985551918) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925349) (lf 140751649685542) (lf 1925349) (lf 1925349)) (node (lf 16980599019) (lf 936852087592419364) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1597579) (lf 3211559) (lf 1153024870645727282) (lf 1597579)) (node (lf 132504104607917) (lf 954876383787122766) (lf 132504104607917) (lf 132504104607917)) (node (lf 13758980235) (lf 1117004865827602478) (lf 13758980235) (lf 13758980235)) (node (lf 16846266603) (lf 8781397851398063046664) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 3473761) (lf 1155085) (lf 1155085)) (node (lf 100617327796375) (lf 900822190256619578) (lf 100617327796375) (lf 100617327796375)) (node (lf 1080987069898670284) (lf 9298113878533520130106) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 202317723697256) (lf 855771899660582926) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 6789122479188201341064) (lf 13087473710) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16980091067) (lf 837769590141796392) (lf 16980091067) (lf 16980091067)) (node (lf 1810635) (lf 9150666047623862812768) (lf 1810635) (lf 1810635)) (node (lf 8121147507) (lf 114361155977266) (lf 8121147507) (lf 8121147507))) (node (node (lf 88859811120685952352403462) (lf 116561319460910) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115941660810297348) (lf 1008908582655885370) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 116011631509572) (lf 7852597349) (lf 7852597349)) (node (lf 141304224653501) (lf 1044931881714122790) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11074084997) (lf 3309875) (lf 1044949475108126776) (lf 11074084997)) (node (lf 16308920467) (lf 1135043456478969976) (lf 16308920467) (lf 16308920467)) (node (lf 114912724082829) (lf 7084387493895012302902) (lf 114912724082829) (lf 114912724082829)) (node (lf 110016824881924623630630988) (lf 8781478916191355863048) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13892706439) (lf 3244397) (lf 13892706439) (lf 13892706439)) (node (lf 11511308769138242404392) (lf 918844285347528776) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 134705007206597) (lf 9150503900445091135552) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507057660081) (lf 8781478919489890746382) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14832279693) (lf 131951596797987) (lf 14832279693) (lf 14832279693)) (node (lf 4362592311) (lf 1008911876090232872) (lf 4362592311) (lf 4362592311)) (node (lf 1843421) (lf 950362884863918092) (lf 1843421) (lf 1843421)) (node (lf 13872496543863466164312) (lf 1071961175657136190) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 57728185999369) (lf 1080963977066709046) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302198343) (lf 927853684967718988) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 950367286131720252) (lf 16443547845) (lf 16443547845)) (node (lf 141304224686273) (lf 855780697632653354) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 13355786375) (lf 3522881) (lf 1153049060572987452) (lf 13355786375)) (node (lf 12416491669) (lf 102266125353018) (lf 12416491669) (lf 12416491669)) (node (lf 8707854109071898132620) (lf 9298059833138968330294) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590573) (lf 1153049057083326472) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 151738241949700) (lf 3228021) (lf 151738241949700) (lf 151738241949700)) (node (lf 33539064487979) (lf 1117005967487074382) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777815) (lf 9150503904843137646664) (lf 1777815) (lf 1777815)) (node (lf 16846332147) (lf 140749300727828) (lf 16846332147) (lf 16846332147))) (node (node (lf 1581217) (lf 107215269134376) (lf 1581217) (lf 1581217)) (node (lf 106115691421881) (lf 1008922871206674472) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709622460577) (lf 127557510103144) (lf 123709622460577) (lf 123709622460577)) (node (lf 141303956185305) (lf 792724804888477732) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 97318390292645) (lf 900825483422752832) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259970569) (lf 837769590141796398) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 17181573203) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3252619) (lf 1153049059365027882) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 130855843790958) (lf 77978150488493595035746308)) (node (lf 34637770743847) (lf 1117002666804314179) (lf 34637770743847) (lf 34637770743847)) (node (lf 128107132035209) (lf 1008911876090232878) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803273) (lf 6125057697579801018376) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1006739467) (lf 3391829) (lf 140753461969006) (lf 1006739467)) (node (lf 105015777091763) (lf 138548666662958) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912858317001) (lf 9298023806540972556346) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192090831) (lf 1153024868095590412) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 1423205656265465914) (lf 123156845821992) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16711950553) (lf 9150593979034708475980) (lf 16711950553) (lf 16711950553)) (node (lf 16443662549) (lf 103365905481788) (lf 16443662549) (lf 16443662549))) (node (node (lf 10773348921001831055364) (lf 131954482970736) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 565315) (lf 900819992575541302) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 950362886877184042) (lf 1925351) (lf 1925351)) (node (lf 1135045111048913082) (lf 1044949473765949476) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 872488965) (lf 3457321) (lf 7010609525898806263864) (lf 872488965)) (node (lf 131954281685164) (lf 1008922877850550356) (lf 131954281685164) (lf 131954281685164)) (node (lf 1679437) (lf 1117005965339246638) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 828759097586679816) (lf 16040943819) (lf 16040943819))) (node (node (lf 11610988683) (lf 3162467) (lf 11610988683) (lf 11610988683)) (node (lf 7010591510958326464662) (lf 1008908581313708090) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942163) (lf 9298239979323086733370) (lf 942163) (lf 942163)) (node (lf 132507192107185) (lf 8781397854696597929998) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7969822190145161576584) (lf 102264782479418) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12953559213) (lf 1008906378532012072) (lf 12953559213) (lf 12953559213)) (node (lf 2056395) (lf 116010289004552) (lf 2056395) (lf 2056395)) (node (lf 974963) (lf 882806692772347960) (lf 974963) (lf 974963))) (node (node (lf 126455045701766) (lf 136350381572142) (lf 126455045701766) (lf 126455045701766)) (node (lf 112713432342661) (lf 900825490133680192) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 134154580000884) (lf 7315693637) (lf 7315693637)) (node (lf 9445872513899808129212) (lf 936849888703348774) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13221601413) (lf 3277113) (lf 1153049060304551992) (lf 13221601413)) (node (lf 12416606373) (lf 100065759117352) (lf 12416606373) (lf 12416606373)) (node (lf 121510062301381) (lf 8264979114614571089974) (lf 121510062301381) (lf 121510062301381)) (node (lf 13429788191944845590604) (lf 1153024867827154952) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 18253725708) (lf 3162479) (lf 18253725708) (lf 18253725708)) (node (lf 12416639129) (lf 1080973871933161544) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834406036) (lf 9150512907644345892928) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419117745) (lf 936853185627668494) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 120958896832652) (lf 136349643374627) (lf 120958896832652) (lf 120958896832652)) (node (lf 4228341807) (lf 1117002666804314152) (lf 4228341807) (lf 4228341807)) (node (lf 16980353229) (lf 1062965519932293132) (lf 16980353229) (lf 16980353229)) (node (lf 13872496542763149099064) (lf 1071964474192019524) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10994520702000933650442) (lf 1135007172595253302) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5302181895) (lf 954876382243618894) (lf 5302181895) (lf 5302181895)) (node (lf 1892455) (lf 1071972722408276028) (lf 1892455) (lf 1892455)) (node (lf 141303956119745) (lf 1153019372550635562) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 11208417415) (lf 3260741) (lf 936856487383826494) (lf 11208417415)) (node (lf 16443220133) (lf 113261241630798) (lf 16443220133) (lf 16443220133)) (node (lf 1504262753983479878) (lf 9298077847537477845046) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 9298240007368016167084) (lf 1152999579327774732) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14295408787) (lf 3252619) (lf 14295408787) (lf 14295408787)) (node (lf 94902964506261946789871642) (lf 1117009266021957716) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2023623) (lf 9150512912042392404040) (lf 2023623) (lf 2023623)) (node (lf 16846315699) (lf 96768030408740) (lf 16846315699) (lf 16846315699))) (node (node (lf 15101075617) (lf 123158389325864) (lf 15101075617) (lf 15101075617)) (node (lf 106115691389089) (lf 1080987063388209192) (lf 106115691389089) (lf 106115691389089)) (node (lf 1013430876934635680) (lf 116010289233956) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 9445854497302812360920) (lf 936839992964333604) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 95119232770189) (lf 954868685058244672) (lf 95119232770189) (lf 95119232770189)) (node (lf 12101532535098123534344) (lf 954863182198259758) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 62129454227529) (lf 140753059340392) (lf 62129454227529) (lf 62129454227529)) (node (lf 3326211) (lf 1044936280431722552) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335429) (lf 3293467) (lf 140753059053672) (lf 1335429)) (node (lf 61027123585067) (lf 954875282128011340) (lf 61027123585067) (lf 61027123585067)) (node (lf 8560226109437932765320) (lf 927851479636181038) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117020816129425608) (lf 8560027915313891016712) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5033517067) (lf 3424599) (lf 1153055660595642472) (lf 5033517067)) (node (lf 105015777091751) (lf 918834389742878774) (lf 105015777091751) (lf 105015777091751)) (node (lf 132505178595529) (lf 8855337977568157040698) (lf 132505178595529) (lf 132505178595529)) (node (lf 1080995317913796814) (lf 1153029266142167052) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 101715631349911) (lf 3506559) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953559227) (lf 100059182383144) (lf 12953559227) (lf 12953559227)) (node (lf 16711884953) (lf 8855392031758801862734) (lf 16711884953) (lf 16711884953)) (node (lf 16712114405) (lf 127555161292904) (lf 16712114405) (lf 16712114405))) (node (node (lf 15369347237) (lf 138551552737404) (lf 15369347237) (lf 15369347237)) (node (lf 1630403) (lf 1008906383632629814) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 1044951123436044330) (lf 1990891) (lf 1990891)) (node (lf 14020088513050675347548) (lf 1153052357497307172) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1409392645) (lf 3260715) (lf 8781496956978144444472) (lf 1409392645)) (node (lf 11289920815357227327522) (lf 1135023667417153620) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 59928551661581) (lf 1117009263874179118) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 1044931879700856840) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13758734477) (lf 3178857) (lf 13758734477) (lf 13758734477)) (node (lf 9076653869361651826838) (lf 900825488791502912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728659) (lf 7822320312737077985344) (lf 1728659) (lf 1728659)) (node (lf 141303419363537) (lf 114361021612046) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1270046982567772170) (lf 109964250251336) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 16980091053) (lf 864793387331960872) (lf 16980091053) (lf 16980091053)) (node (lf 6510321741) (lf 1062965519663857672) (lf 6510321741) (lf 6510321741)) (node (lf 16712130791) (lf 140749837697080) (lf 16712130791) (lf 16712130791))) (node (node (lf 22542605918217) (lf 878304194132918326) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377247941) (lf 1116998272247857216) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 950367285460631602) (lf 6778560549) (lf 6778560549)) (node (lf 210014909153342) (lf 936852087726637094) (lf 210014909153342) (lf 210014909153342)))) (node (node (node (lf 7231862348606289805445) (lf 3244349) (lf 936853188714676284) (lf 7231862348606289805445)) (node (lf 12685041813) (lf 113259898847272) (lf 12685041813) (lf 12685041813)) (node (lf 130306155323533) (lf 7379562420672666271798) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057873069) (lf 8560172030501967134728) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3422724115) (lf 3441009) (lf 3422724115) (lf 3422724115)) (node (lf 16711688377) (lf 954875281389813836) (lf 16711688377) (lf 16711688377)) (node (lf 974937) (lf 9150539929242110165056) (lf 974937) (lf 974937)) (node (lf 9445818464107209818288) (lf 1153049057485979662) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12819112079) (lf 138549405089916) (lf 12819112079) (lf 12819112079)) (node (lf 12819325111) (lf 1080976068271767592) (lf 12819325111) (lf 12819325111)) (node (lf 193520556802136) (lf 116010289053710) (lf 193520556802136) (lf 193520556802136)) (node (lf 141303956300009) (lf 130855843659886) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 102815948431499) (lf 918841538850160698) (lf 102815948431499) (lf 102815948431499)) (node (lf 13490512007) (lf 1008922876307046484) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 140751649882174) (lf 16040927463) (lf 16040927463)) (node (lf 1157563659344150720) (lf 1153022671085568042) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 4899020807) (lf 3408201) (lf 140751448555582) (lf 4899020807)) (node (lf 1098981675520901268) (lf 136350985814136) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 12322920480632667160590) (lf 8855446061760190873654) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1957999) (lf 140748226920460) (lf 1957999) (lf 1957999))) (node (node (lf 14295441557) (lf 3449251) (lf 14295441557) (lf 14295441557)) (node (lf 138001528627387) (lf 1135030261601239136) (lf 138001528627387) (lf 138001528627387)) (node (lf 1777753) (lf 9298113886230101524552) (lf 1777753) (lf 1777753)) (node (lf 68727329415253) (lf 96768164626470) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 123708011454617) (lf 138549404860456) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557171377) (lf 100067101294638) (lf 106115557171377) (lf 106115557171377)) (node (lf 843877) (lf 140751649669156) (lf 843877) (lf 843877)) (node (lf 9445854497302006923448) (lf 1153014974101405732) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 97318390243469) (lf 1080971125838446656) (lf 97318390243469) (lf 97318390243469)) (node (lf 110514274869385) (lf 900822184887795758) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500509225) (lf 140753864646772) (lf 66527500509225) (lf 66527500509225)) (node (lf 3383707) (lf 1062952877964492860) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335431) (lf 3260709) (lf 6936804531906789441586) (lf 1335431)) (node (lf 61026049777679) (lf 1080976073842098252) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302231115) (lf 1117002666804314158) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 6567788562548890320904) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476787339) (lf 3318163) (lf 11476787339) (lf 11476787339)) (node (lf 135802102669479) (lf 1080963976328511542) (lf 135802102669479) (lf 135802102669479)) (node (lf 132506252353741) (lf 9150503897146556252218) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 1153051256375050252) (lf 1974385) (lf 1974385))) (node (node (lf 119307817394325) (lf 11543969827) (lf 119307817394325) (lf 119307817394325)) (node (lf 1548475) (lf 113254932529192) (lf 1548475) (lf 1548475)) (node (lf 1007691) (lf 8855446078252865290324) (lf 1007691) (lf 1007691)) (node (lf 16980549845) (lf 17181311136) (lf 16980549845) (lf 16980549845))) (node (node (lf 88858040197222780681601030) (lf 109964249595950) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 46734143692805) (lf 864793394579767354) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990819) (lf 140751649718314) (lf 1990819) (lf 1990819)) (node (lf 141304224768237) (lf 828759099599945766) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 4630683653) (lf 3457327) (lf 9002866893062316474424) (lf 4630683653)) (node (lf 12282388627) (lf 1135030264486920288) (lf 12282388627) (lf 12282388627)) (node (lf 12249124504285601153036) (lf 1135030259721961518) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68726792478797) (lf 8560090965708674318344) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5301723143) (lf 3309929) (lf 5301723143) (lf 5301723143)) (node (lf 66524816023607) (lf 1008911879848591424) (lf 66524816023607) (lf 66524816023607)) (node (lf 102762089264516544363790356) (lf 9298059838636526469184) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856721) (lf 8781451897892126474254) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12684894349) (lf 116559172534356) (lf 12684894349) (lf 12684894349)) (node (lf 35738356244535) (lf 1116994970222805032) (lf 35738356244535) (lf 35738356244535)) (node (lf 8389369933) (lf 950352989259120652) (lf 8389369933) (lf 8389369933)) (node (lf 1117028513516142774) (lf 140750106132540) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 57727112241161) (lf 918834390481076278) (lf 57727112241161) (lf 57727112241161)) (node (lf 7822338331541218279556) (lf 954873083708735560) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 950362887816708152) (lf 15638241445) (lf 15638241445)) (node (lf 141304224751857) (lf 1062963872409681958) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 2617368583) (lf 3375425) (lf 1044949475376562236) (lf 2617368583)) (node (lf 16443138197) (lf 136349643374632) (lf 16443138197) (lf 16443138197)) (node (lf 130306960629901) (lf 7600959378354602573878) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057823917) (lf 1062963870396416008) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 945853788350218387) (lf 3539313) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1531963) (lf 1135019266484961356) (lf 1531963) (lf 1531963)) (node (lf 12618104419557378146326) (lf 9298167925027583557696) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 8255348851) (lf 855771900063236116) (lf 8255348851) (lf 8255348851))) (node (node (lf 12751995022) (lf 13086605352) (lf 12751995022) (lf 12751995022)) (node (lf 1441187619047702584) (lf 1008919572671741992) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 23623114840) (lf 140751649538068) (lf 23623114840) (lf 23623114840)) (node (lf 141303956283609) (lf 1071986464424575084) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1053944578930204834) (lf 1116999922454822970) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1646665) (lf 1117015864433901664) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 140751649931332) (lf 16577847527) (lf 16577847527)) (node (lf 3162371) (lf 936856486041649194) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110511187370119) (lf 3391821) (lf 1153049061109858372) (lf 110511187370119)) (node (lf 34638441930803) (lf 105563317338158) (lf 34638441930803) (lf 34638441930803)) (node (lf 114912858267791) (lf 9298239977124063477814) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584210991) (lf 936842190377009164) (lf 7584210991) (lf 7584210991))) (node (node (lf 14295408773) (lf 3187075) (lf 14295408773) (lf 14295408773)) (node (lf 138001260109995) (lf 11543101480) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288969) (lf 9298276015816687157320) (lf 6510288969) (lf 6510288969)) (node (lf 13724936103172250681444) (lf 96768433061930) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 417827) (lf 107214867365946) (lf 417827) (lf 417827)) (node (lf 141300197695665) (lf 113261241024558) (lf 141300197695665) (lf 141300197695665)) (node (lf 942183) (lf 950367284655325222) (lf 942183) (lf 942183)) (node (lf 8389615675) (lf 1153019372147982372) (lf 8389615675) (lf 8389615675))) (node (node (lf 130304007577741) (lf 1135014321366990912) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311039013061) (lf 1008908577555300398) (lf 119311039013061) (lf 119311039013061)) (node (lf 108807751456828358694338600) (lf 936826796945555464) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293453) (lf 114361961414718) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 90119) (lf 3457297) (lf 140750643134532) (lf 90119)) (node (lf 8707709976289488486540) (lf 1080973874818842696) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595131529) (lf 918839882200645678) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915977) (lf 114359947821064) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 109961364447366) (lf 3457359) (lf 1062977069367787624) (lf 109961364447366)) (node (lf 34638307680295) (lf 123155503644718) (lf 34638307680295) (lf 34638307680295)) (node (lf 1071971074416656526) (lf 8265006138411358617658) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7449927727) (lf 6936804511016068513804) (lf 7449927727) (lf 7449927727))) (node (node (lf 12282175639) (lf 3506557) (lf 12282175639) (lf 12282175639)) (node (lf 1548349) (lf 112161729380392) (lf 1548349) (lf 1548349)) (node (lf 16711885013) (lf 9150539935839179931724) (lf 16711885013) (lf 16711885013)) (node (lf 16712114419) (lf 140748898172970) (lf 16712114419) (lf 16712114419))) (node (node (lf 1351717) (lf 116559776604244) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595545760) (lf 138550008840238) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990885) (lf 116010289283114) (lf 1990885) (lf 1990885)) (node (lf 16980598971) (lf 1153024869706203172) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597587) (lf 3227943) (lf 1153025970157371442) (lf 1597587)) (node (lf 12886352044) (lf 1008919579315667022) (lf 12886352044) (lf 12886352044)) (node (lf 15772278987) (lf 1135019264605519918) (lf 15772278987) (lf 15772278987)) (node (lf 15906726091) (lf 1153012773199069192) (lf 15906726091) (lf 15906726091))) (node (node (lf 5167489035) (lf 3490145) (lf 5167489035) (lf 5167489035)) (node (lf 135801968418983) (lf 918836588766134330) (lf 135801968418983) (lf 135801968418983)) (node (lf 1080987069898670280) (lf 8855446063959214129210) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192107241) (lf 114359947870222) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7969714099905612644488) (lf 107214598766646) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953559213) (lf 864791188308672552) (lf 12953559213) (lf 12953559213)) (node (lf 2056413) (lf 9298240000213807661152) (lf 2056413) (lf 2056413)) (node (lf 991351) (lf 140749435043890) (lf 991351) (lf 991351))) (node (node (lf 127005875298439) (lf 123158389325870) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681115943859833552900) (lf 1080966176693944378) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 14161674416) (lf 7047258181) (lf 7047258181)) (node (lf 9445872513900345131228) (lf 140749300875302) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 1062963873617641528) (lf 13221568645)) (node (lf 102816619585683) (lf 1135043458626453624) (lf 102816619585683) (lf 102816619585683)) (node (lf 130305886871749) (lf 7379535399074901999670) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429788193594314408036) (lf 1153022668803866632) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 113259295359110) (lf 3260781) (lf 113259295359110) (lf 113259295359110)) (node (lf 1405189058262908968) (lf 927851484602286152) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 134704470204565) (lf 9298077853035035983936) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419314385) (lf 9002839848374808018958) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 103364831641740) (lf 131952335323248) (lf 103364831641740) (lf 103364831641740)) (node (lf 4362592303) (lf 1080969471201902632) (lf 4362592303) (lf 4362592303)) (node (lf 14832804045) (lf 950367282910494732) (lf 14832804045) (lf 14832804045)) (node (lf 13872496543863466164280) (lf 1098982773421408318) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10920940888539839889416) (lf 1080971125167358006) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 6912811079) (lf 954875282731991116) (lf 6912811079) (lf 6912811079)) (node (lf 16443547813) (lf 116012436914236) (lf 16443547813) (lf 16443547813)) (node (lf 141304224555201) (lf 114361021841450) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 10134610055) (lf 3547567) (lf 1153051259596275772) (lf 10134610055)) (node (lf 16443187365) (lf 105564660236352) (lf 16443187365) (lf 16443187365)) (node (lf 8707854107422429315212) (lf 7822338321638029361206) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307497500845) (lf 1153051256106614792) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10268876947) (lf 3277173) (lf 10268876947) (lf 10268876947)) (node (lf 33539064422427) (lf 1135020365996589134) (lf 33539064422427) (lf 33539064422427)) (node (lf 1728711) (lf 9298077857433082495048) (lf 1728711) (lf 1728711)) (node (lf 16443662515) (lf 1153022669609173012) (lf 16443662515) (lf 16443662515))) (node (node (lf 1843361) (lf 109964249595944) (lf 1843361) (lf 1843361)) (node (lf 106115691421873) (lf 1080980466318344232) (lf 106115691421873) (lf 106115691421873)) (node (lf 141302345441441) (lf 129756533358700) (lf 141302345441441) (lf 141302345441441)) (node (lf 141303956185273) (lf 6567788577942053109796) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 103915728511147) (lf 900827140743299136) (lf 103915728511147) (lf 103915728511147)) (node (lf 57730333745161) (lf 864791188308672558) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 17181597904) (lf 1908841) (lf 1908841)) (node (lf 3285391) (lf 855781797546934322) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3227925) (lf 134154378674292) (lf 1106053)) (node (lf 25841409253391) (lf 1117002671837872200) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668906121) (lf 1116998268757737518) (lf 128107668906121) (lf 128107668906121)) (node (lf 9150666052579048063176) (lf 792723703497785352) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1812045835) (lf 3473749) (lf 140753864622196) (lf 1812045835)) (node (lf 101717107957927) (lf 837769596450062390) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085573325) (lf 7600959380553625829434) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192058063) (lf 936853185493450764) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1499287) (lf 3408255) (lf 1499287) (lf 1499287)) (node (lf 1423205656265465914) (lf 131952938975272) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15101272217) (lf 9298167931624653324364) (lf 15101272217) (lf 15101272217)) (node (lf 139104933028069) (lf 104465417109566) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10773348921001831055364) (lf 136350985904248) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 581699) (lf 918834391085056054) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 950363986388828202) (lf 1990887) (lf 1990887)) (node (lf 2072701) (lf 140751448342564) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409359877) (lf 3162411) (lf 7231970454783723536440) (lf 1409359877)) (node (lf 16107700401) (lf 1080980471888609364) (lf 16107700401) (lf 16107700401)) (node (lf 59928551710789) (lf 1135020364117164078) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 846773496096194568) (lf 16040943787) (lf 16040943787))) (node (node (lf 13758472331) (lf 3195235) (lf 13758472331) (lf 13758472331)) (node (lf 9076653869361651925158) (lf 1080966175351767098) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1745107) (lf 9298276008120105762874) (lf 1745107) (lf 1745107)) (node (lf 141303419363561) (lf 936842190511226894) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7969822190145161560200) (lf 107214867202106) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 139101174472877) (lf 1080963973643681832) (lf 139101174472877) (lf 139101174472877)) (node (lf 137453719142602) (lf 950362884595482632) (lf 137453719142602) (lf 137453719142602)) (node (lf 974951) (lf 114361558630456) (lf 974951) (lf 974951))) (node (node (lf 1035927981061849222) (lf 136352529055790) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377215173) (lf 918839888643194944) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693605) (lf 17181311059) (lf 7315693605) (lf 7315693605)) (node (lf 9335178535360133824700) (lf 8560118003799113007142) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 1153051259327840312) (lf 11074183301)) (node (lf 12416606357) (lf 102264782405672) (lf 12416606357) (lf 12416606357)) (node (lf 130306155323589) (lf 8855274924974350483510) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429788193594314358860) (lf 936853185225015304) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 18253725704) (lf 3285391) (lf 18253725704) (lf 18253725704)) (node (lf 16711622839) (lf 1117002668952191048) (lf 16711622839) (lf 16711622839)) (node (lf 9002984002601856041108) (lf 9298086860234290741312) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445818464107210014928) (lf 1153025967741452302) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 120958896734348) (lf 136350381834360) (lf 120958896734348) (lf 120958896734348)) (node (lf 4228309039) (lf 1135017065582231592) (lf 4228309039) (lf 4228309039)) (node (lf 1810637) (lf 1098994316951322636) (lf 1810637) (lf 1810637)) (node (lf 141303956300021) (lf 140750643003460) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 10994736881380318601250) (lf 1135014320695902262) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 98531217785703672605851654) (lf 1080977171810222158) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449944167) (lf 1098994320172548156) (lf 7449944167) (lf 7449944167)) (node (lf 141303419248833) (lf 6936804527508742930474) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 1153029269497610302) (lf 13356032135)) (node (lf 16443023509) (lf 116559776514132) (lf 16443023509) (lf 16443023509)) (node (lf 1504245711217672206) (lf 9298086854736732602422) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 8855504637150434525356) (lf 96767761809420) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10268876933) (lf 3375481) (lf 10268876933) (lf 10268876933)) (node (lf 94905178124558541550665770) (lf 1135023664531472468) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1630359) (lf 9298086864632337252424) (lf 1630359) (lf 1630359)) (node (lf 9224480056519836713138) (lf 855774099891798052) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12953329817) (lf 131954482479144) (lf 12953329817) (lf 12953329817)) (node (lf 141300197744825) (lf 1135030259721961512) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214430691488) (lf 950357388916310052) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 9445854497302812360888) (lf 8560036937906308562980) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 130303739125925) (lf 954870336271843392) (lf 130303739125925) (lf 130303739125925)) (node (lf 12101532535098123517960) (lf 1008906378532012078) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 66528037642313) (lf 1099008065611399276) (lf 66528037642313) (lf 66528037642313)) (node (lf 3350935) (lf 140749837828152) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 140753327489132) (lf 1597573)) (node (lf 61026049810447) (lf 954875284275494988) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560262138234951729288) (lf 954873077803057198) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1117024664621465800) (lf 8781388844198808289288) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 9597722763) (lf 3473751) (lf 1153052362329145452) (lf 9597722763)) (node (lf 105015777091735) (lf 927841588997636150) (lf 105015777091735) (lf 105015777091735)) (node (lf 132506252353743) (lf 9150485882748046737466) (lf 132506252353743) (lf 132506252353743)) (node (lf 131957436268750) (lf 1044949472155336716) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 101715094462601) (lf 3539327) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115557187757) (lf 102258474074152) (lf 106115557187757) (lf 106115557187757)) (node (lf 9150593986187708924056) (lf 9150539936938691559502) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16712114389) (lf 129754184548460) (lf 16712114389) (lf 16712114389))) (node (node (lf 1026915284114751620) (lf 107214597963822) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 1080963977670688822) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 1062965521945559082) (lf 1925315) (lf 1925315)) (node (lf 14020088513050675216444) (lf 1153055656032239652) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2483134469) (lf 3309867) (lf 9002857885863061717048) (lf 2483134469)) (node (lf 11289920813158002606098) (lf 1080987068958376032) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12249124504285601153092) (lf 1135023662652096558) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1941613) (lf 1062946278210371592) (lf 1941613) (lf 1941613))) (node (node (lf 918828891447050372) (lf 3211625) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653868811560468630) (lf 918839887301017664) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1744981) (lf 8265042170506912530496) (lf 1744981) (lf 1744981)) (node (lf 141303419363505) (lf 1062946278613024782) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10805747853) (lf 112161126023244) (lf 10805747853) (lf 10805747853)) (node (lf 2072765) (lf 954865381221548072) (lf 2072765) (lf 2072765)) (node (lf 8389402717) (lf 1098994316682887176) (lf 8389402717) (lf 8389402717)) (node (lf 16712130743) (lf 855787294031331388) (lf 16712130743) (lf 16712130743))) (node (node (lf 57727112241189) (lf 864791194952532022) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747289221) (lf 1135012670757371968) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 1062965522482430002) (lf 15906709733) (lf 15906709733)) (node (lf 210014909087806) (lf 8560136018197622521894) (lf 210014909087806) (lf 210014909087806)))) (node (node (node (lf 1105927) (lf 3277117) (lf 1153025970828460092) (lf 1105927)) (node (lf 16443220147) (lf 116558433779752) (lf 16443220147) (lf 16443220147)) (node (lf 130306960629957) (lf 8265006136212335362102) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639725) (lf 8707745983091911983112) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1812127763) (lf 3457393) (lf 1812127763) (lf 1812127763)) (node (lf 16711622809) (lf 1008918476918358092) (lf 16711622809) (lf 16711622809)) (node (lf 729111) (lf 9298113881832055013440) (lf 729111) (lf 729111)) (node (lf 9445818464106941382832) (lf 1153051256509267982) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12819030159) (lf 138551552573564) (lf 12819030159) (lf 12819030159)) (node (lf 105565935583414) (lf 1117004865827602472) (lf 105565935583414) (lf 105565935583414)) (node (lf 193520556802136) (lf 140751649488910) (lf 193520556802136) (lf 193520556802136)) (node (lf 141303956299961) (lf 134154378543220) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 129205167038635) (lf 954870335869190202) (lf 129205167038635) (lf 129205167038635)) (node (lf 15503843527) (lf 1117009267364134996) (lf 15503843527) (lf 15503843527)) (node (lf 16577798375) (lf 116012436979780) (lf 16577798375) (lf 16577798375)) (node (lf 1157563658807279808) (lf 936852087995072554) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 4899020805) (lf 3424585) (lf 1153049060707205182) (lf 4899020805)) (node (lf 1098981675118133396) (lf 138550009069692) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 114912858300615) (lf 9150593966940080570422) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211051) (lf 6125057699778824273932) (lf 7584211051) (lf 7584211051))) (node (node (lf 1220741) (lf 3473785) (lf 1220741) (lf 1220741)) (node (lf 105015911276715) (lf 1117024659184746608) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288981) (lf 9150593976835685220424) (lf 6510288981) (lf 6510288981)) (node (lf 68727597867093) (lf 855775199403425830) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 303139) (lf 11544059950) (lf 303139) (lf 303139)) (node (lf 106115557105825) (lf 102266124582958) (lf 106115557105825) (lf 106115557105825)) (node (lf 876645) (lf 950352991003951142) (lf 876645) (lf 876645)) (node (lf 9445854496202495295672) (lf 828759099465728036) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 130304007577765) (lf 1116998271643877440) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035271) (lf 918836583665713198) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205487820872) (lf 6936606350433440595976) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3293449) (lf 1071960077219250236) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 7010591508201761865778) (lf 1597575)) (node (lf 61027123585039) (lf 1117004868713644108) (lf 61027123585039) (lf 61027123585039)) (node (lf 99740291179273090748661770) (lf 1135017065582231598) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742763) (lf 6789149491433807593480) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624270987) (lf 3375457) (lf 13624270987) (lf 13624270987)) (node (lf 105015642841255) (lf 1116992773347541046) (lf 105015642841255) (lf 105015642841255)) (node (lf 132506252353737) (lf 9298077849736501100602) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946281) (lf 1153052355886694412) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 101715094446217) (lf 11543969859) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980091067) (lf 123151745138728) (lf 16980091067) (lf 16980091067)) (node (lf 1007643) (lf 9150593983432754987092) (lf 1007643) (lf 1007643)) (node (lf 16443547861) (lf 828760198708920370) (lf 16443547861) (lf 16443547861))) (node (node (lf 88859811120685952419553314) (lf 112163272884270) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 55531042086981) (lf 900822191598796858) (lf 55531042086981) (lf 55531042086981)) (node (lf 8929278100447367282850) (lf 116010423550002) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 139105067245805) (lf 846773498109460518) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4630814725) (lf 3162419) (lf 1153025970560024632) (lf 4630814725)) (node (lf 16308953267) (lf 1117024662070427760) (lf 16308953267) (lf 16308953267)) (node (lf 12249124504285601103884) (lf 1117024657037197358) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 68727060930661) (lf 1153019370268934152) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5301985295) (lf 3342697) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136297) (lf 1080969473886650432) (lf 66524279136297) (lf 66524279136297)) (node (lf 102762974726248130400632852) (lf 7600977398250670227520) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856689) (lf 1153019370671587342) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14832377997) (lf 116561320018004) (lf 14832377997) (lf 14832377997)) (node (lf 35738356244527) (lf 1135009369000722472) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305045) (lf 116010289037324) (lf 15101305045) (lf 15101305045)) (node (lf 2039929) (lf 114361961283646) (lf 2039929) (lf 2039929))) (node (node (lf 31338833158153) (lf 918841538581725238) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412634141899923931268) (lf 1080973873275338824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 950367285863284792) (lf 16443613413) (lf 16443613413)) (node (lf 141304224751841) (lf 140751448358950) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 1062963873886076988) (lf 9597689991)) (node (lf 12685090981) (lf 138548666662952) (lf 12685090981) (lf 12685090981)) (node (lf 8707854109071898132676) (lf 8265042165009354391606) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091597) (lf 1071971069651173384) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1220629) (lf 3391859) (lf 1220629) (lf 1220629)) (node (lf 34638710399027) (lf 954876380901441614) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777875) (lf 9298239982621621616704) (lf 1777875) (lf 1777875)) (node (lf 7852679219) (lf 114359947919380) (lf 7852679219) (lf 7852679219))) (node (node (lf 104464343285902) (lf 100066497314856) (lf 104464343285902) (lf 104464343285902)) (node (lf 1441187619047702584) (lf 1080977167783411752) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345474257) (lf 116009886548010) (lf 141302345474257) (lf 141302345474257)) (node (lf 141303956283577) (lf 140753327358060) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1053936882281627786) (lf 1135014320964337722) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 57729259987013) (lf 1135030262943416416) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 127557510496360) (lf 16040911015) (lf 16040911015)) (node (lf 3187075) (lf 1153029268155433002) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110511187370117) (lf 3457357) (lf 9003074065242245660740) (lf 110511187370117)) (node (lf 31339772796967) (lf 109961363914798) (lf 31339772796967) (lf 31339772796967)) (node (lf 131405666967695) (lf 9298276005921082507318) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856700463) (lf 114361021595660) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3691175955) (lf 3219847) (lf 3691175955) (lf 3691175955)) (node (lf 855787295844221098) (lf 100067101294632) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8120967257) (lf 7822347340931912024140) (lf 8120967257) (lf 8120967257)) (node (lf 13724918087124272316500) (lf 801734202898137130) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1351843) (lf 109962706837576) (lf 1351843) (lf 1351843)) (node (lf 141300197695649) (lf 116559775957038) (lf 141300197695649) (lf 141300197695649)) (node (lf 942187) (lf 116012436733990) (lf 942187) (lf 942187)) (node (lf 1007731) (lf 8560118002699601379364) (lf 1007731) (lf 1007731))) (node (node (lf 103915460010125) (lf 918844280247222307) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035269) (lf 1080966172666970158) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487591464) (lf 1152999579059339272) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3326221) (lf 1071961176730878014) (lf 3326221) (lf 3326221)))))))
set_option maxRecDepth 524288 in
private def p35961 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5e40bf820d05c21fac6fc804b032d1fae048830b039a1b7688e885087bf0a147308e2102f2443470090f7220239041ef8e5d04da392c36e8e290fd600ac02580531bf2394c04885ad086a442c0558e3b0ff2035413f82e50fbe20fc11947eb850a39842e390f70fc305fc0cb46dd850a39841ef85c71c4243dc0bf81971cba05fc008804b00a6077c6fc8e5308c618bc21a89831cbd10ce1368e4a87bf398c87b83de850b38848868e0121ee4404720817f0de21fac1408e4f050a396c2de8bc5032e394c02584b9178e1afc5c74285a1ee446c71d91011c820a0472782531c960a143c98e5d1cc60f7e1b988ba850b43dc8808e41037617443a185a5221a38043f085fd07ba238c38188e10fbe43dc8808e410e8616948868e01037617443f085fd07ba238c38188e70fce21b42fc828505060a043788bcb07c60f7c72943e38726014c2e483be87bf443470083dd11c643dc8808e410e8616943788d311a660e341cc803d07c60f7c1d384dd112622543fa87f1113e2444694911f0dba3974219855517b2398c3df8bd48dbb22b434e85d10b4a05e42e1866f0c36160436e87b4a23f43dc5eb4d2989a2133c29885490a7e141c2ab8d2897974434700842d1796394c1c6803d074d2f2e87b91011c820a04727910d1a660e4c02985c90782151c26685070a061a7473183730fb1238e25b84b91ca6214e1c980530b920f023f0d0f7220239043a185a5223638ec8868e01116e1f8442988c311c61c0c37e84b7097215fc729839300a617241e1842d04a62f2c3268e5c9797392c18983591cc622ee361822c8fd71fac710481384a6392a3f5d0f7220239045e28e530b622f2c72d87431c8206ec2e8822b0d3a17e445d87e7109a0b141ac82268f471fac4094673a21a37e42e183071ca616c487b878f1cc61b0c3d186731c5210b4048910a9797443470090f7178a394c25c85b1223638ec378817f0b7a065c02582531bf22f2c7318bc70f46447c714878f012219cc216910a978f37e47298d331cba118c21a8bc70a96134288fd0f7178a394c8868e01097216f488d8e3b02fe094c0cb804b1bf22f2c73185b102f21e8c7148091221610b4337858d0c36188c3088e5f0e7e084438181d111c2447647e882e8f4718a433687a3029d2f2e7258df91ca61bc435f86c91cba118c3c9843517962f1c2a587b0a23705e48868e0121ee440472080d50dbe09fc11b883f0fbe21a44708bc51ca60e342d8803d09721bfc1d2873f0e860f7472d8e630d92185a886d0f702fe013c8868e5d0b86065a88ac27b035544368868df9026e381a886d10d1c52013c87b8bc5014a18dc87b817f1ca6118c21a819721ee4404720817f0b0616142de8e5b160e06ec710910f835a00640ef510d812244341358e4a88d3139415a446388d2149423150f7a1ee394c2e481f71cba07cc72581f51bf2079471481930122187c8868e01221e38ec12d8e610b5639843c98e01006a024430f8d33222a44663269117815623243fec89d0ff944561c9842d077e0f0c889c5052223152c266510f806a0e4c048817b05ca03540e9882f0fbe1fe440680ab01c610b425b83c2a21b187c0bd826504b209bc7208e3b1cc20b942d587930dbe074c41788330fbe1f9442888e110820c3437e82bd046943de0fa8df903ca38a404881f71cba187c0bd81f31c9616b421a8039221638ec17281d321ee20ba885c039071a096412d8e011cc212e405583a722131fec883c8ed10d543de3ef90f6a20b05540a3510182fe2f147299101002200ac0278e01049a099c12f8e3b1cc2392c0be80d50dbe12e4071880d0fbe20fc11c82dd05ca076c7145103812202aa880cbc51ca605fc0cb8265049a099c12f85850b42170c7008e3b1cc2392c72e80d5097205f436f87930e0223843ef883f04720b7417281dd1c512f160bf80530b92065a5c7c22d06e2381a4c1cb7b1306084410e8e291bfa2e3c04e81da971f18bc72f8b7b178a388410d8e4f22020d545c7510183362c1a87fc8c521fb23b440d4bc58c5e18cc5bd8bc50b1a260c87dc06903592f1672f84870d122f1287cc5af0076064287bc7f9015522c63f288b10b0143d66fe8e5f013a43ce31781dea1e314fc281856c8ce319c42c28672a1df05ec02e820f034143b616082bd149943ae15f8a90a1d3016c2e881a0a1cf0ccc0c980f704f14396050852ea1c71b9c2dc8720a1c3137c04f852ea1bf027431481e2a1bb1c9c3a5886186c623cc47a886090f3236443c46198d8e185e30c85830c2d436e366822ea1b312bc28184f2a1af14343e4856ea1ab100c1f984f2a1a718bc34a50d185ee09242ca81e2a19f18c40ef50cd860a106e3c587890b3d105620d84e1082918b61c984c70b8a0f0a315c62d0c5614ba865c4270a5e18ac24550c98a2604aa863c513025943164508601920a22322ffc6010aea17fa861c9051141430663a864118f142fe20e8438911310a424547f38fe6222285ec3d10842123424250bb87a2122285cc7870f5d42de210845ea16b386c71681bb1c691a6631781e28d2f1a642c68696a1670b44858c515025904be0ef86310c6614ba092c12f09ca0492857c61f0c8d42b62e786210d1542ae0848160a153195c332859ea14f058c0ad50a589ee14cc2ac50a38a6a156a850c09b0a5d427e0bd821505c2073a84ec1770319) (ReplayFast.packedGroup 6 0xd6c731842d086a1a7472d8e4f1ca60a8415190d50776183c25b873f0eb61c0c7305149849639041298e1302ee07ac72e85af03d237e401b81e71c96064440b88fd1046459c40e88cf11ce206c47688c5030a036c12e8e610f2645a48b68e4f22de38840d9917104f608fc8a481e30d32165c72f80290ba6015c0d15149849639041298e13036605dc0f58e5d0b5e07a46fc80370322206c47688c5102e23f44118185004a07648a485cd0af617442cf864d1cb610d42dd8e52a2e3036c0c28d330492434436d86ed01421bf4297873f1cc615442a2914306e61f6a8b7c185053e0924868858f003206c28b6c79304a6384c0bb85af006e092c7208191103623b442a835b062545ae0bb81b30436067a8b4c2531c2616bc00880511ca610d4326861b03c5459e1298e1302ee16bc01b824b1c82064440d88ed10aa0b7417b8e4f06b60c2a8b2c09d03bd458e411882f0349458688e881690df2274437515f8116024471481eb07bd45764218816a2b705dc0c8445d889611742975159836e38828abc61f012215e488e81d0a2ab094c7098177104620bc0cf81a5043638a434c8e5ea2a7112429751518ba217f28a7c1e9039f02640ed41a5841a0b840e781cd0af6001c0d2514d8c3e19328a5c5d70b3d45260c282531c2605dc0f18021013a09246fe827b00ba068a8a3c36b045d45160f481e0a25f1a7c897514384a6384c2d99142849738cc1278e010496392c1288e6104a6384c0bb85b30076064440d88ed118a398c8a291438d3a1adc3619142a28b38cc731837d045d450e72f8e5d0f2644ba8a0c38d09720e9289fc83311da206c0c8513d830a16342ca913b8362006c12451399cbe393c84fc621213d44de0c28019004206c42c78248a26b00dc70081431bf143de2df82531c2600ac01f803b006e394c7008df90726131c87b513382ee16cc0c5512f8c3a191a3f2c81b11da2154185462d8d3a19aa2bcc09104a6384c01b8177102e15e40e88577032115e640b82531c2600dc727817710661f94420862d1c4206440c485790b5e16cc0d98e5d1cc238cc72081fb1c960b841288e3b050e08d2316c81704a6384c01b8e4f225e396c31687511c7544c635386128ea3176c0c082531c2605dc69981910b4216bc2d985b51cba398472986e70726167c32a86110c261d4486a82a500da06ba316d12f1cb6176c0c0881704a6384c01b817705d606442bc85a10b5e16cc2da8235047239747308e5304f609f406a81af1c82380400787610c5a198c308512f902e094c709912d806e44ae0bb85a9032123ae03781ae8fdf014431647778fde23aa3b7c76f09c61dda45cc8ed117144a60bd8823105e068400381d0902720cc40990ee886710cc41751278b2a1a4a892d1151c9d448e0bc827f046944863738e60a23f170c336511b91da215288ac1551c0d443e318852ea21b23b4462510b827a381a880c39321ef116c1e143a7871a16c425c83a6888f115c223852e907f23f441f4d318a5a1192474c70101c61e8c47447b1885a34c23d4c7a90a4e1ec287ace0702aa37f2698c4b7097234a61e18e5297970e4c1e14bc790da233c4734983812643ec6fe48e3835206ac00c858d03c523860d588cb8bb6396a129c2531c6522ee2c0882511fe22ba449c7ef1195210e47e8822904f1d6c30848138fca209a3eec69d0d251bfe33586738c4a189c297430f8c461a4a142c82511fe20c2129d10d1c0243dc8808e4102fe0a145e28e5310261f7c71482531c9e0c3c0cb800f035a06a42ed827b053e396c71d85a701aa19cc1728e4b04da398425c87430dbe238411b4673a1ee0a143ef8e2904a6393c0bf830f032e003c0d685df1cbe18840d4829f1c76012c6fc809104f6204c8868e010fe221043f2883303a5094e14288130ce6094a187d10d1c02171c73090f7050a2f142de841511c644047208e5b0e8616842c187df1c52204c729803d071a05fc0d581ad00ae01a46fe809310860c3c727829f1c76035436f800d0dfe22ec3ee484384f6443470085c71cc243dc1428bc50b7a105447191011c82396c3a185a11026094c727829f13051f7e0bf87df032e160c2c2910e902743dc0bf817b02fa38a471d87df032e160c2c281ab047607723efc00f002206b42c681de8ce743dc0bf82dd061e38a40ee81db0b0a210a187c2e105d6204c71d4253a21a380487b8bc51ca6224c73084b90b624404720817f0ce6012c0cb85bd0b86396c72e87430fbe0c3c7258253130738ec36f87f111c31bfc41f88bb91fa2382187ce01097216c4720835b0f261c0c47287e510aa0c3a3efc583050a05fc88a4673a21a380487b8285178a394c4498e61097205fc339827b178e170c0cb800f035119ce8868e0121ee0a145e28e531126398425c85b1220239043ef82531c960d6c5e385c30ce60c3c42a87e511ca1c0c39f87431cb6176c35f86108fbf380473084b9007a38ec06a87f1107e1f7c40680e29127443470090f72202390412d826d1c76392c06a82df04fa0d6c11987f5907e10ce3ef885106150f7e31481de850b0a1473083df08651fc606a82328fd708343f88e2887bf43dc1ef87eb1c520a1473087f521ee0a1473085c702fe210e00881968fcf1f9c42147f582fe0c1c0ed90cf04b60c023f8c21b043243d23f5d0f7220239041ef8e4f06b638841428e610b8e)) (q (ReplayFast.packedGroup 6 0x384c2d7824b0eb6206c47688c50322030446541cd849606441298e1302ee0b7417b8e290eb6205c47e882f039a397430f875103a5232e21686490d3a2e3a0e6c19105ee38a41298e1305ba092c3ad881711fa20bc0bb88cb039a1d4604990f4849706441258e4104a6384c0d981c11c421d4472d48cb83220bdc4658e2891c337f410b820f1cbe38842ef829f0361232e88a8dfd042e232c3118e5e9197085c1078e5f1c42177c356869290af446c40d419190ae06420d7c51109e5064672780c1049639040c282531c2634cc0c888cb04aa392c1ad8b8b16060a0415f81c114ce38845da8e5b0a2a176c0d7806f00da13cc3aa8e62919703040c8824b1c82232c5818aff057a2c4452481030a2a04aa465c24b1c8206141298e13036607044708e20832308ec0c8483180d201b40b047eb84a6384c2d4869d0d6e17e42e78e5e86f3030411642138c5207720c8ce4f0fd606447258857106106461258e4104a6384c0d98e210382396c2ed88cb0182064472e82130d7e16dc309851104ae1dc41bc82309197061437582a722751fae72780c10fd638a44658e4b01822c04703837706822c0a465c2e116011fae3f58e4e831f094c709817704ae09547308e010b6600ec0c747eb8182061457e81db03ba1fac00c858d035a388242bce070702398a418c24b1c820d6c0608185173a0b8471482531c262c0c0d981dd1c42163441842138d7e16dc2ed86108323094c70985af0182092c720818502ee06cc71085db100237f44188e290c3e024c10981d1106623b440d819121f244d2418c1db003206b2413c24b1c821d0c12b8e608ea3061414f85db035515e616e830a83f3188c10440d38c42085c04981d08183034c71487511c42030403481f910610a9642b81b083f30a940698e2903f2209c0488df8854b1d4471080c100d215e40698e29054a20c64188e4a90af01a42bc875b102e23f441785df1cbe427c89248318af21d6c40b88fd105e06140d681a90bbe0a7c89c48018bb643ea2bcc24b1c8206141298e130382232c0d642a581a638a40fc8df904a6384c01b81fb1cba16bc3a88e21018206140bb818d102e23f41528e4f042a397c2ef90fa854b034c71481fb1cba187c1298e1302ee07e46fc8091105e074c16e87511c420a7c1b3835681831d4471080d31c5237f40608213042e393c72f81a58bbe1302060c0d31c52024c3a88e21034a06141298e1302ee209c72582a50af20a7c3ad881711fa20bc40081d10c3e188472e8e5f0d5a177c34a81b108d6015c060475b84a6384c0bb875a8af3094c70981771c9e0b840e68833105e23b447e881b0af2062c6fc85af03fa3972152c24b1c82094c70988271c961d4471081a501a638a40c281770382396c2ed84c11c9e0d6c17081cd106620bc47688fd103621442bc82a5061a37e401f81fd1ca639741c985bb0f2644842cf482781a638a41298e1302ee07ec0fc8e5d1bf216bc30f8037227e07423a8c0d31c52092c72082531c2606cc3a891151bfa1ec602e820f02ee1ec40d085750af6062c8b087008f6305dc411882511fa23fc40b8831031615dc380475184a6384c0d981771c9e083414087511c96458c47e88170eb7062c89981890b5e398487b8e5c8ea3094c709817703f607e472e91571bf10f0e03384f283b3233c42b41a581a638a41258e4104a6384c0bb861b03b237e40fe81f91cba392c2d783c31c4206cc0c5881711fa208c41781a51c9e43d4380c093041e074236dc2110ba644a2219c6b706e608ba0d2c28103490f0e1258e4104a6384c0ec8df903f2392c0fe8e5d0b5e186c2c680d31c5205dc1e1819100061304727835b05c210cc0e944c1830a0a7c0d543c383f2392c30d82531c2605dc40b88fd105e0f0c0e982dd06250f0e2c6818513050c4e30d82531c2605dc0e982e10626393a0ecc61b01a638a41298e1302ee00dc04881d91cba07ec3118e4b1cbe0a9440b88fd105e074c0e8909f05ba08447278e2106270a7c89e42a5849639041298e1302ee06440c485a90366396c3a88e2083cf2044467881c83b3094c05280d30c6e0ccc10440d3849606141298e1302ee079c0f581e91c9639746fc85af006e064440d881d11da233c462881122ce452470082a503b209240108013004e034c13c81e30d32038c2c2861b1cbe12dc189864d0c921e3c34f87211cc61d6c72d4313885a10d469442a584a6384c0bb85af006e064440e88cf11ce206c47687fb030a161c2ca859b0db61b9c0f18e610022022c3c987010f6202aa0ecc27b03d237e40f382531c2605dc0f58e5d0b5e00dc1258e410322206c47687fb102e23f441181851a660a940088025011607640558279085a10d472985c507860efc2cf84c10b9a1cec1e9841909e6176c2ea82a11c42397c8b58e4e854b09ec0f48df903ce392c1258e4104a6384c0bb81eb1cba16bc01b8191102e23f4411881911fe212c0c281e30d3216142c685970c36397c189878f0f26398473191691c9e0d6c8aa8e21054a0a9c86c81c11cb61b2441350d9849639040c282c50e7e381c39083810faa436403781aca2ab092c720818504a6384c0d985d322a945a613d82531c26092c7208177053e38840d985d3033e087487a431384a6384c0bb85af006e092c7208e4b0322207446788e7103623b442a88c51a660c4c3268647225e) (q (ReplayFast.packedGroup 6 0xd743a583070bde45bc0a68b0501de025c24c80b6a35b1c742a487aaa3570b4c09251a98842120a8d3c72b233b1e041a591898f6a45e68ab85588f4f1f1c2a1856e8db714042f7874a889729242258b0d02ce14348c491a68897112c8ce86db0f822c4c29b9179113e2434485877b02ca1e9c7008afea34312cc29748e58bb6184a36dd1a111ca1b6c5244afd914e22a443183608db7043c0ac87372312112c28a90b310461dcc021805f0db52396581919d15fe239458987bd15fa29228d3c1030ca1182630186090f061eaa8d2c50d234715140b3856ea33b46748d0c1631491467e26c83eca33b4674524419781ee065a8ced189089644ee28a877109e2194607881288c131824328859e8f4f1cc489d46518ca21e143d3519b89fa155a8ccc4f1232f0d440ad510b8a92133287bd10b0f712bf658791890a2a040c094812d008625644ad815915fa08a402f867d1e321a5c06190f6a32b0d540ad513ba2761ed2423c8f5108d464e3209098a3231cd4399859ea31f15148c0518d81da00a28c5c5510f0e0c943d548e588961dec29b913f22ae45e23d2c7a512151bf637e885511da23928c4c2d71491461e1138f1ca30b12bc2a384cca3070c740a75181895e13328bcd0a50ab22c2c27a84af0a9645e28bfcf191dfa084477a517d913e156a264c4af099145ee45488a68ea30d643a85179949245de07984cca2eb0b3c3b84089866e1eaa043c087001e0222898c5d50b6e44c28b9c7070e2a167a8b8c23b05fd45563be83090f2d436611d83009a671454094444b889634ca6fec67d0f6d1556096809700be4412225d0d916021bc438b8b0b08962c0c0b286f121b22c0438b8b0b08962c0c7108b0d0a7613dc6fe85549c030d4c87a4dfd9c0243645808717161614ec378844b1606388458684f70f0237f43cb82d50f2a12ac44f88a1121a241444c890b111a12fc25d80df0296153c583839b085e19045828521161e144430682e30f961ed439187749bfb1bc486c8b010e2e2c2c2258b031c4237f458648238a2a208a225c53b06820c243ad89831206135448288a1089615648aa444b8a761d6c48189051142112c8528b0ca2df05c48b6c545029545ae852916986be459e45388a910c5458e0b8881aa2bf1444306877491d723ac4464e218a1a38828abc89f2253243448550d9a1b244a40b28b02a2534364894915582ce2c32894c7171616429444f890d12161c4c589877b225244fc57f91498e6e043c8a1c23b059e0ac289fc731068a1ed286cc7171616380437890d9227e2c4c40d8b0d0aa234a406f814aa27f1c5c585877b228644fc894890b121a227c85285451619450e7009138a27f178c524513b869e2bf289cc14b01e2292289ac0f1029544a619d83550f6a1cc457f512581e6052a890c35521e9446e1a38afc9c4305cc7104e019c021c5c58551158f6a242c486885d06bd442e33e8afca18722842ac4e019c024364861510581de43de0738028889743642a2850d0ada15bc40d8b1308960cec1a28aff21eb043c0ad444b8eb6241c45488911206241448784ab1306112c26a8b090976124c2478b0507362c1a86cc53b0a662c4c40d8b0ca1870ca458183070de20cdc18e8b1316021df43cb89030682241442f83609c031bc40b38e011619427e1e884189c0314cc1838337063a3802730c905120538862a287cd0add21d61f7888d120a21d2700cb1316021df43cb8dfd904e4292473c51505b2239a699c713162534a625584f7097e2e3e86290a493071dec3ad87b5120623ae482890e9037143440d48e782d223860818128905f1e5c2ac8827a186240a411c10702511c3e382870f0b3d206e2a187bf0add1fae03980ce8f63229c45488f88f4b243442e475b8ef61e5a3a8c2291e391b6e042822707f6358427945e38206056a0c6c03f0319112e3e487bf161e2c4c33d83798ef61eda189c5e30bc213ca152c62f0d2509560c085e311d5092e2cc858d00c606b20f0c5bb21aa18520e7c5b70cdd07360248028832318a404c81f103c1063e14085d322d5030671982531c2607346fc8037049606440608177031e0b7417b8e290312024440b88fd105e074c30f86211cba112c72f418f84961d6c40b88fd1046073c714818f1cc5073e1258191018206141298e1302ee076c0ee8021013a1654317824922de37f472f827b1c42087402e819c831f0644125818f1c961d6c40d88ed118a205c47e882f039a094c7098177039e450c35b8e611cbe097406991051bf9073e0c8837306f1063e12a819106ce094c70981771c02398c0c78e5d21f2206447f88b706f2092c3648e5b104e1faa0c7c2531c2607346fc8037049603040c2915f0d861e940c78671103610b447687fb015507360c280c1039a073c71482a52216392a152c7511cba092c3ad881711fa06440c283130f62397c31086db1c420a7c03482a48f630644060844b8d5a2e3a189c7511cba092c0e6875b102e23f44178191018206141298e1302ee37f404987b11c420a7c18980d31cbe177c35681b10d2a006c0378249090a161c225866e8ea3092c3ad881711fa20bc0c8818504a6384c0bb861f0ea20064045809711c207423a8c19121ea1d4430f824b0eb6205c47e882f032203040c282531c2605dc04987b103a2388410b829f1cbe177c0d888cb801e02da3a8c61f04a6) (ReplayFast.packedGroup 6 0x22a440447e391da1f8a407c8ed101d21ce47f8872903323fc40c489991fe230a43fc8d910fd201e46c8806905b236441647ed91ea1fb2415c8f51055225e47a88f28dc324143704815920a205243ec90510f9148648685209077243441d485b90b622fa438c85b10e1107e44e841e826b227409a47f7913a1fda426c8cf1099204646788108b0323f42c043cf91fa0f3a44ac8fd11991b8646f86e08b0322b42c0487b91661602439c8af0b01148644c8520902b226c29044dd912e13723f6c89509b9107e43d841e879f21cc1e74135902a04d2006c7ed00191f8e3f1800ca46f17440d1c179034548d60b185e2a3df14548f751bb82e246ea411c2d110450e9e01e83a681a705ec06951658306459287dc18121f5437e0c190dea19f060c867469983061a621ddc39307750f061c983c08ddf12cc37740dd896a03720d8c1810361076e0c181da835b06040d641ab830206aa0d4c1810351134625784d0899712bc26544cf895e133a215c39708550ef61c983bc877f0e4c1df41e38306078a0eec18303b9077e0c181de9c77030471d4249830a0922859c10721654836285920ca4670d54453523182ca38020c8c183032120060c088008fbf07943ef522f8a8a142c24f922d82ce15b2915c5110c1a1dca914c0df0291384e1298e12a44f029406852258a6e1562304c5510e260cdc304876e899b141c2a584af01f61332911c3d309e548861cd83ea899b1c5c266521f8842119290ed1b50e91486e0208080a43316e439092178b1e18425cec307063a2e743cb51c18a9612bc07d91c0a42b0f44279521387f613ca908c355021e0ac2907c4b91b5948362a084990ad9482e28887c9221b127c2b94b9d8efa2e72435d10d10d52206454888090cf219c48352098b7a184a903c19b1f7148163208f16a4070afc3958748a4031504247845ea3930b348e451ff8f4a0d8a8fec0df025147ee3c287830b3d21de47a8876a30f150c8c351158f0244528fcc5430f8615ba8fbc74b121723bc486890b0f6921064768840a3eb1ec43a551758e6e1c4c8ba51f38f020d2c39887b4a3e319d424551ef8e6e0b443ba51ed896a13ca8f5c2bf0e561d2a8f4c19b1de92c462848b10897b12ac25e51e78a86143c0b5856ea3cb01e471c51e391a21a8a8f0c2c106c5477e35288f311ea235285ac5072169477615d8362a3b705fc139419784e6065c13a47e9801a22743f44b118e3a2c42879c18321e547660e28e18a3af12ac06f84be912313bc093486791522242405c8671015220e4868882a3ab1e1c18f87130f5543663c3831f21b1474e03c8a68a32b1c9c8ca43df83060f7a8c3c7c3230d465633e86a30f72463689488d0a16b12bc85a44d789ae13541455177878a0fb246bc8d911ad442e1a38362a16b1c448854b1390ba0d8a588c4af0a9245da586cfa5038a42d2585c67b0d452c0e24a90ba907b244c46c883c9207197c2a687ae855f0abc481485f9cc2217a0a0c14102ce4652580cb070e9105060a081652329292607e918c914f043c0b0444b89de13b4158414188962c4458684ff232a2c0c453814102720cdc58985370ab22284482890323a62c048aa86f10dee2c2c25784cd0a1229228e9c31d114d4736210852e914f112c5888b0d160613fc39388a716021e041a087b52237242c486889f0ab9229e8e68b0d1606446c2258b110e4e13fc45391d116261e1c86c51b1895e152c8d851cd8676112c5888b0d09fe229c39391d11626473458087810f6a242c486889f214a15645858531095e03ec38e84d1178a09e41468276a3a314dc8e7c77b231147361aa88a6a3970b2c1c3488d8a762232157c90511e10ab615684f1055d22363bd8727095613ec37b888ca33f467c3a251c981e6041c8e3c509025147162938300a38712ac37b84bea3831c742665195a32a229c52491bb8a1e19428cac44b16222c3427f91c1162614dc2ac889f121a242c453810f114e46540ad91bb1601194608382cd0ca14706453810f232a056c58091bb1216243444f90a5161603ec87b51158e4e0d0488a51bf8f4a0d828dec34106bd46ee2258b11067646de39387810f6944e63938748a22708ec1668274911b12fc4468891120a22a4478890f120e2c263a287b30d3e1e52583c60111e12c163938982914f2c2419488a695ff13fc417c537105d25662579112914f2c240b288a712b22c32453cb0902ca44e42258b1109fe46dc58985370ab2229c45488f9114224144468b0902ca2bfc395854b0a9e2c2c58384ab0dee12ec25f87490736037c15c8a49160a040c2898128909f241442751b989560e6c25d495b808202da4acc95b12b22c2452485558a8a040c287815b02b215bc1b4836f029a15540a551258a9644928dbcb0902ca292458483310aa244d28dad12911dd2c265248163161144462579110a36712bc8d8c0f30a1213328c3c49f161f142c2b54b0996122922432c86710c92c265818aff0896040c0ac80b9230e1514287856f0ada2c3c5898b090fa5461e22591870faa46be07890f78aa20cdc0a54b09892e127424f8b09160e2c143bd83c5083a44fc23790a79226221e46c8886961f040c853833b02b21514287856d15fe112c58882bd0e561f0c58790f71216243442e91af06ba13ec1839125161543de19d90f6a35f151457f844b16220af4395885d11de)))) (q (q (ReplayFast.packedGroup 6 0x216c41053778f0246229bacf091e1a0b9477e53738a5a117a9b8c4e509de105a99cc5a9213a45740d0436586760d9499c536f8e6247429b6c34915154dae0b29364a6d34bd41d153658aa24d929b3c10902b54d96198814aa6c7153433487aca6c311fc252535f883a11c29aec6610f594926086924891eb10741e288f4a6b713ec2808ac8a653150499453598c821df43cc510d8a1644329abc39b1e9d4d5618c814aa6a743f43fd53518406437c105534f8bde46529a2c4ff26894d360288bcaa6971cc454f53498a3615629a3d1790f714d1627d8ae8a68714e425f43f788120fdc27945d98bb2175c279534189ee13e4565524f8a7210f492784bea67f1234230533d8a66462299dc73123114ce679b836f1e794cde3938b0090cf0e6c25e475b90ce1d6a90ec77b243a1ed299ad2e90e914cce61d834f18ed433e18090cf05fd4cc600881dea65f125c2b8532d83e20f7a995c1d70b3d2c0627d86f70a762c02994c49d0ae14c9e285856ea64b4c2c20853238a9a197c22f53218dee1d2298fc5110c1a104298ec01101050036438800ca63719f43dc53198cfa1a8a98bc09d00514c562f386a490d31604434511f8c52447a989c5250ad54c363c0834d0f690e163e2832b0e260e1498687a8a62302640ef530f80c6486a986c6bf0edd4c2e0238bcaa6130e5c29753078b8e1c82982c079019d4bbe1a68dfc86174bbc18553038c6602840ef530184a20c0243dc87b10de0e8a584c77b0e4e2c2297fc16514cd4bf63f0800f03594bee8ad92f590e2208295fd00709723b9295dc5c1077d2e2e061815894cf299c08192bb257e2e2c287854502b203c4093814900824ab2979c539217e493c25d488191022452583cb070e894aee95d92f501664bca97cc05f018d4bce95f8b8b241a299c28792f2a5ef1fb448852f597164afc2a08148a5e7040c0ac812725e3017c04252ef91622152976c5c507754bae2128466a5d323e4973d17b0ab12e2e5c58a670a1203cc95f88e11716299c2a5850901e6460495f92a2a5cb4ac40a752e387a2120a970c51d08794b7e48392dda2f6156a96dc41d0a414b5e39986ee976f01341de4bb58b8a0f025d9c3c51a512e2e95d8b8a976314cc27b839b21852ebe1e085c108c92eb603481b097174b5c5c54b9d8bea47aa5c5d2bf17162eb45d98bb10a6613dc5db8b9d175e0e6c2ab88a10c022ed425d4b9d976e4afc5d98bb10a6613dc2ab88a11cc22ed45db8b9d259b153c0a54bb594ce1bdc5da851525994b6695087aea4ab1e1c92a50b7892242da8cfc0790bea467a96bd2bf21ed4b5603982b902494b4e3989244a5a302e423952c78dee4b1a967c5c917952e2e5338b8b257e46ba5c5ca6701e22edc5338bb30282144c5d8853309ee4afc9678bb50dee155c4518897240619445c552cfa57e299c2898a67259b040c16b8128a5973d4477c81b71de1438e13890e304f14b264518897258f1c9c3a252c5910e2292961c10302594b060818126a57303c495c52bf82c6299a95ec7130ee54aee0788a66a5730b5c09252b787321bc426452b5816e025c0ac52b3910e244c3dc4875873614e443a84bc96032c0425f52b1809a0efa914c0a5245149ee93d8912a55f03140ac52ad812e02da955c545029949ae24a926aa553127c2a2850b0ad94a9e05c810f02b14a96086805f02b14a8e134826302954a862968466a53f011c0415297864a1e1c94b529d8e261dba94dc05f01054a4e3bd872725254a668fd852ea52f1eb43d5852f0b7e189c33751d78de2475a94ac77b0f654a4e33d87b2a52313b43ba528f808e0104231528d8846167a945c739047e1bba944c51d0f654a1e85080b6a50b140c8e048d98a062362941c59f2503109c3468482a4ff08ec919927d86020bfc3c591649133226445b527b910e11c293cc77b24ef1c9c3d9527585fa14ba939c043010549c62c78720847b042c11e5263815e498a937c6370d4149b639387b4890318ac240842aa4d70f4424252698a0a4702933c3370f5d49963bd8794a4c7109423052618e4e474292fc3c508dd49762fc8873116d496e02383bca4b3108c29748cf8a1a1f242b941118222233a92bc50d0f9215aa92ac3250f5d494e29986f7218b429486284baa4a3429c236524f90fe223a926c473214e1eda861c4bd0c02430a3f9c7f311b5492e07d8720a493042401452478e4e49163bd87b4a4871904350524189ca056211ec23d01b948fe2e283bea47b143491dc5450ad948e620e846ea34f16a484e51458a661bdc2ab90c5097d44be08480dca1f313441f18278a1d71fa443d40c18182094c13950e98b760efa868c74509b20fa2694c41d08d9243619d91d0920b01441df48ff8cfa0d3c3dc48fd888614ba47ac67b08d923ce1e8841091db010c02384ca91c7044446fc06509e5236629f856a919f042c01446098f7a1822097c183025d23362998d28918713fc8d3455582de155245fc18521a106362da818c9167060c47148af8b4644ba109c183042522b60c191448e0305e438048a9858243aa3f8c17d0fe122760de90e8913705dc87c419d82f2067211bc17d046d08d60be8234847305f411c423382fa08ca0d0c1790341067e0bc819e83a305ec0e841d382f6074a1d1c38d07450e961c683a4831705dc0c544bf895612fa25dc4ab097506260bb81889013) (ReplayFast.packedGroup 6 0x372a6bc18503020aca448c4e1112153562dd8bcaa9a7017c0208084a9a303c4711854b0a1252f42e283bf11da4e0c0928263028d533e7f1902905ca418a9fcc4ab0a7220523a6c10727f11d1e3a384d50e99533639394cb8cf653263dc94c7a14e4d7aa62c27904e21b9c12454c3820a01f409354c1a31a1a82a5fc31d226952f6079911093070d041848982839b0cdc87b80eb039a0532a5dc54b063a52e607d814a93071c9c29c86f7130552de28584930ad952ce2a294b2a96b13842b654b38a0603ec8c054b18cf61a8245dc6df11760682433c53910cd52be08680d9005150360c0940c90eb13e443a54618c525182420c04310814f760e093dc91ff1cc447f53b38b524eca929d34515d90e1616a83848dc313dc92944ad895a1b8220fc391083d0f3e1c783cea9230caca4842ef8b8a0bbaa56c77b227d4e9e08193a6a78710a49e153c98aa24f22a55c09d03b5498e2a79262a9530d5486c418d82ee06328a7c183229d430e27b85332185528608194a0898f140c263545b82e2516a9d2c50f27494e463c0834124d90c7e3c3831f23594e2633d93910f6d0f66244848707b24e22a53c163029552968cd94a3914a235c35254a182d2465a240c52f013e1202470c16311c1527e13c82710dce1c82a36c43f28da4292a4ec7870a9a14baa4dc3932933152ca4bc0fb0995497e20e925ea7431e049d0535986124d62a4ad49513360d244dc5495867e0cf44cb4f0f9e1e0d6c7854e87a0663a1c21a902ea9271f1c9cf54918f82523e38987a8a91b1f2c1c5548b8aa20532a44c0f11045388e2a58e22a4030e4c1cb9200931b1bdc84a4985930a19ec4c65487864e0e2aa42c3931c45520e3c6852ea90303c40a3547f8e4e4ddaa3ec693091551ee4a985ef126951e633d8689135551de29a93b0a75f4ebc51b41dd83ba0812a3ac55128e70e5c25894718f0e14baa37c49126470e4c1cb93229c471424711546d90fe2292a35c661066a1ea270dce1b1c6a3de40da8fa4a63f0e4c1ca931ea8d3152c26554678a0e132aa32c51509620e5439b810709e5518e16c8d32a8c307ac337545fa65a0c12a2ec1f70f5123ce4f5839b13dd22b604c88ac8a3f125447944c78a7e132a177c4c707810bb6177851f05d9516e2a293e0a28b13fc8a25459a2ae47ca880c04d0b824402a2bc6b70d2d51564d889b30b3d514e3448bd0a5fb176c2de92fca8a30964180544f830a060c182532d81324cb2a26c6350b3d22760bc889c91d31b7c474544b86c61e943dc400580960012a24c5850fc1511e2de944580961f829f7c25f27dd510e2ed81aa84731b7c11c47778eee2082a20c5db052a06aaa1fc5bd287b01143f0543b8b1a19baa1cc6bf046150de20e877b274150d62068084a86702b40145431a2c2456aa17c61f03a150b60318080a85720844498646a8530b940e986dd0621509e33d8c2ea84b177c0d5542380d206a2a10c61d0c91507e0218084a81b176ca06541d80c606b2a0dc0630351506603194178bb606b258ec67d0cf62c72a0acb210d122d7aa09c4b701c950468ae93faa81f13f465a540d835a007c2cf540b834e0acaa04c25b05652cde07a8b36a80f016c9fb54058b0a078aa01c0632803177c0d653ff80b6068a9fec5cf0bf54fee02e821d27ed4fe6166812ca7ef174c0d053f58cb2167a9f9c6610fb14fa631793e8a7e31ad434b53ef84ca053a9f6c26f029d4fae2ad855d0a32134c23753e98bbe1a6a414c85b10514f9e34e8696a7cb177c87d53e3806e06229f0c50f0add4f7e28a8774a7bb070c71653db84e6131c13853d9806242729ebc06f00d212128b2c62903d645929eac5af27a24f4e87f8648a6f7173c2d4937b27a300dc84e53cf88020f8a9e6c16f028d4f2e34487b6a7930c940a653c78cfe11c20bac50f02ea04a29e2c5070a921c44264468f8d1e0f5c24153c38186028a94cc54d25314f0620385bb008e0f029dfc17125514ef627e9224a77713f42ae52ef8f024bba9dcc54f016a053a9d0c67b1f5e1ecc26a84d90aae11b6962846c9f5f244c48a888722f611b4269855691eb19ec47a8731256507760ee81e30132082a7b7c0470b76101c1df4e2381e6132a70ace231efe3dbc0dc8e149c473ebc0d981bf1c453ebe72181b51f5d3ea646b88a49c7b17042e287a89c3738f40e181b71c3538f69d08e0e9c3b38f40e181b71c3938f67d481b51c794ede13c93b581b609229d9c1b703154ec627f9334a75f28ec2f78a049083046404040058b861f82001c5a905ca0c34002885510a243f488e915b0006074a002c57f0aee0b94186885521fa21048ad800504714eb687e915aa7570b947ed53a9901622aa9d3c16902b54e960ba87a69eeb05fc0c18f74a7470a1c7d953a1837a3d928fad1f50ab14e7e29f85030add4d2e393934aa73b1e64183939b82ca05329ccc4ff0ab10e260b2833107114e4e2778109021a4e4c24253978a6a155a9cac0c52727030c01452b78a7a4ada9c8c51d08d94ade3bd86410a0614fc20e9293121e21f47308437256e1e52440c41d0cf610f444087b2a4fb49f40ae538f8a4e0c0a9c6c313036142ae8558161271713bc0868485271310a401446278c4e10aa9c3c50508314e1606e8028a707012402684caa4a31a241e2841d24a21eea9c0c097018d4dfe18c8388a6fb42749bdc5fb26f3)) (q (ReplayFast.packedGroup 6 0x2a6a47cc46705df0144177435fab8e0d7a477c8ef2b5a23e2463c31103b2231a875c39d21d54b9e3638f1ca3ef4b9c431474b8e4e47dc3a5851b25d147de39391f6aa97552c55354d981d25362ae3c4ff10ba218cad6d12922f656b2ae2c35b1e19570e2f886a2ab833c3c79b55bf830a060c17f55bd9c7a2f2aaddc33929bd54e62a49538ab7317042df84c88fe719fc3f955b781e20ca49e655b5a48e23ac8e143c380d60f0aad9c70d251556c602f8028a64313ec99048618dee21825cec501173956be27d86f7240555c664c9571193d56b69a4926c975f2ebc23055aba76656a68ae9236a89311445db41df809602640f6944903bd569e1ac873f0fa956962a0849d0ad9568e0ea8304ab4316d48ad559f863a052aaced0a10855566e27f9224a38714ec8e155998752388aac6c3212b19565e273852eab2b14ec8aa485f86121df442f8796a96b150424794b52351564e247856cab23143c2b6558f8a9e563605a814cab17198c05a846488db14741e2846c8fe71a8c3f98472ab0f0e6cac35589900e0332430c539073617bc43054bf8a8a05c4a5f558789f614e425d55539116223c894887f2aa61ed2ac2ce811c72032475c511381e20c7488952238e76488aa82c1ed2a0937d63ed8df4ab0717041dd557f8aa255fa430c50110c156060cd8c3caaff0c940a7557d860e0d72868c71b0e16167a46cc7c3092e236243cc3370f5915ae28584930ad5218625d888f0c0221e447890d08e8f17c43a3474990c21d22abdc3032af318cc21547eb81721faa148c29109e5463e281918eaaef13646945575814a10ea9aec7c326b955ce1cc843aa9cb18dc21d44c78a064e0c263532589260f44285932529c955c61cd8ca4aadf198492a556d8e560af43a453f3a7e6495238fc0fb0e3d55ae293814eaad309e42df949eaacf1bdc3cb471f8e3e4442ab2c7190cca1ebaab1c529091555862c485910c2116362c1858caabf16442cd873d29b9520e2cd8597072e520aaaec5890b22183aa3ec591072a165c1cb947caab7105c35e8412aab301e42fa8874aaaf162c2c98610aaab122c35a8484aaa7147421c555183d619c2aa7c07914ad55362f88f5aa59f014c967554b87362aaaaa4c17306621f1c1c55547881a185a179c17b02fa0bcaa87c8eb26854ede9db8272a5cb16142c3878c92b3152c26889592a1e4b92aa2c73b0e7242a2aa1c1a9035601b418944c78a06463c91f84c6aa8303ec0a348ed880223b41df553f85ca3f52a9ec0a103c510fe0bf8183040510ee21d8519087d54ee894926caa731c7487c553789c61394159553586e63cd2874c3ff21d1470e27d91c2aa671a743e8553188f614baa97c03f0b6a0e94437881f213954b6314866a8b1b1634335552b8c52078aa94c7cf2a4f08941c555258f264242a91c4e309ca0ac2a90c05f0101547e1008670aa3b16142ca8720a88b171c0fa9444aa3707dc33855198082545e0f49504aa2b1714a7bc04d17950a8ea8694f685430a8c15084f2aa27152c13394eea30346044809264aa2307f4338550f8b7e1704268550d8b0e1654335550b89f614046785509883a1a247d787b8aa0f1a2405f935eaa0b026405b550383aa0c0aa7cc54b29df2564a7754f78b7e1c82a5ec54b0a5d337e2a584d08daf1a6c36b4c89869a46225a3c6550b3d11a627184688dc31b84a758cd9246a14d46448c5909fe155c451889702c646bc66f94bd24062d1a644c355191153ae07881630206056419482d323564f34470936580be010428980848dc31b8455f4c89a6ca3222a3fc33729d54d9627f833b28fd1b863708af129ee4d94a7c54f786524d940b294f7029554062a594ff8652052a9b2d36501be2ec4566536589fe14d40b29365159a431437b8af88dc32bc4a7f94f929fe1b84378895915d553fe37086f7065253fc07b950115f215449cd84ff0a6a05942ab889f2252251ca818351129653f2a81d1f3155d540627f8535246205944e289c718fa15449cd872729fa0cec1a89377189d53f6a7e815aa9ff1b8437b816526ca2be2370c6e129f753dca7d54fd82ba025ca5754fb82ca0ca40a594f981f62baaa7bc54b15d51b8627f85350dc24dac06f84bf0c0222849cb46e18dc22be2a19c9c5138e00a2370c4ff0a6a48c40b285590dc222841cc86012386037ca7b810d021214d427f85591146225c194814709fe53e43958745128e252c2f3937114e60104a1954f9938a271c5cb94e3286553de44f912902ca056c19d9246a97b1bdca5e850919a552f637886f7297a334a8d5c16f01e246aaa78c51329e153d62e0934ca9e70e6c83d54f180820ad49fcc063010910be73086010a7a13ec37b84bb085e4fe2862c39b21894cd63939334890f121c24583d1095146068949246a1f343e48c0442f885e1e5287cc50521f153be1f184d0a9db05fc13854eb8aa203ec38e90f8a9c32edca7083bca3ff0d1c8ff9246a9cf19fca7387f30d41512e393867d068e512aa74c67f29ce1fcc92154e78cfe4d7a42fc85f06c153962858493213d477e8ef874aa5c3406c78d8569201d234e46888d3225221f43da851b25c1525e1a091ff272140ce2a28503292d408621a9002855f0abc3ca4fd3a0663f4c1729020a9c702c419994e181ee051aa6fc0ad029953761ca84b109e5536e7118509247e52f2a6cc2410202) (q (ReplayFast.packedGroup 6 0x1ea47af879318791d361b3837106e60dac13995351702089458f8c392a9a1d3461d913b150d1d3658f873f057e185c5f78a870a261d341fd8d69054155363b7954d18755aee835874320c954d61b583712a69540ea818028ad7315343349254ad6f047cb5953ff80624ffcb5ad15d21395ace0219520ad6316bc9e856af820605ac0ac527b8d1202fc93d87b2ad5b19ec3bd924311a255de44191292aed5aa60b685452d5153f62a09592a95f056c0ae80f729fa52bc0a6809d271d5aae1a88165070d5aa60a5939b2d4f03dca7e4dfd8ef637f2b52c689083a3ebc9e5548f8cc21ef4a47526189fe49828fbd1f706c111d626c8474a3ab1efc2a191d4ad47059c89051438e6e450ab50c50d0f7e468ab4fc7c923455a7603781acad370cfc1b05699896613cab4bc50f24755a56081969381e25a4616b8d32ad1f13fcb46d17927215a2e1aa9234ad131ef48ea568786ae48d246dc10f2c651a3e27e86a50d1e236ab42c10500fa431aae2c7a523e5570638a85b70edd21ee1c6887a9e1f570478795c51e51204e4098700a89b12c425985290a5651325e3c5b1178d553eaa78ac8ad0716ec1e045738a1e15cab40c00b01c12f1e25c9141178e1c0a1fbc6cb07ee185a12ac4e505360952780d67f1e6e0b7c1758f00a9ef16eca7b567f85be0b94781567d812259ee30f81d284ab09540d8806d09e559e687f915aa823504484e56779e323a8c10e8ef4a87307eca1c56758032004404256738032004404056718246103c043476b8ed6102430b566f8b6600ec84e566d83664272003c1a1000e0742b35c32d016a4e6ab34c7cf265d10e621c846eaccf227c89492ee910b017c9c04439910a21f43008438accb1f0c997566381ee02c40a7566181aa0382b2fc1b51f4d5976288850d0951596e213848aacb3006c01080c6acaf2d645aa8b57111a2d42b2ac43527a9594e33d8470aca308143d790b90f0a078a8fac4ff23e9593e851964da7520332b1fd63f1dd948a680a8743203510e61cd8867245210e2ac5c54f08421244ac554fd826e53f2b25c1210101589e04e81e2a8a309aca2854ff82ca53fa956c1032b6e46ac19480f102b2010496692aca9ff152c07d94feac471a74a5b962284531a7439f8141045217c4b138f15296e185ab24c69d0e7e4e7cb2487d312ee2982b11c22d2c4559265888a60a8bf0cc4a2f93c8ac8f590cb22d1572721590e27f855c88e3220c8948470a3970d4c8e5550181e605bca8052b5a56a4e6a111c19b0445590689488830d1255deabb87b2ac7f3c540e08f0a85171cc4145563d8aa21eb63c383250f59523e19a948ea4df42f405c926eac7714d496d5639868e4c6a944c34306c511c6239847109b24a22b1bc7b9214e11d2b1ac54502e615bab19c16702b558c601685a3086a58be1f283a2ac5b0bdc34c562bac1623faad3cb75170e3c74b15830916ee52fcad38b8505ae3c2c15d8140ac572dd45c39629868a46fca565627ac462e0a932cb870dee13ec4c18b77224249945ba520586b21e3c5bd8b830ce208b4902562597060d642b6822d091e588e5be86970cf63c62983c0f126d509d69838274ac4314dcb03c4ff0e4e4622932d56d231f46d4a56474794ce2dec29e8641231e2dfc37b874711e23984932518f96f6190434e878f0ce21cfc8e48b752c0e1bc407a918f0fb63d7ab03c72b14ce0af43c7873f0d3a51dc5c087d3273d1d1e37b8747028125de4bc89770aa9433e05780b5219d57de2a7866906721ebaa9ec5370ab5454e8a99606aa1713dcafb54c389fe542a433c4f910cd44f628994c28c6718cca9e5137853e0bdc89b913d03c5467e280919ea52f154494b538b82124e2a9acc53d26b1587e2118634a5231384948526fa4de0332329c4210f0e513c329526f814a49ba32fc5df0549194e32f84912b2e194c3d785c52bc558760789182ac37198c23356198cc6126c232432186424ee2b0bc4fd09ee33a2b0ac5f32949584e03c85f31cc958463038774ac1f0e5c1c98466a7131ee426c93889a4714dc2998d22ac1b183420a560ba5ba2452acbc78b0d1a10842489597235123be27f88eea9cb0294a725043a0860f9482656098bba1cf2b03c3370aa203ec38e895924a9580e3059602aa0b012ca824e5181923942b02c6f70f29580e302859eac03109405155ff8cd20822984c4b1261157f633184648e8f0b043a35307a60e09c247cc33911f1238e4718084a9db0614a7655fb8cd21ebaafcc333277121b6408886cabef14cc25d55f5896a12cc12450b7a14a2aaa347d17b0ab9132e24d86d2876f0edc26546538842124434790b70cb6194c8d055f3810e185c70d51538f0e1c748a955f1857244e2af7c4ed00e1577e2a595dea2a7153c25795df01f6454c26855ed81d608f2937c421091a5794232867524dd57ae2a780b50cce082c2e48466abd30b847e355e78dee1d12af2c421091a4b8a47cc4210aa219a405a87ad0f52119424688f8abc71a3c8d055e18a5a119424d88f98a5a23e40a751a18b3e106c8d055df81f6460aaeec3370e3a03ec4ac87a8abb7181420a4247848e0372aecce5b1f1a06d47dd4b07960e12faaebc3d709e54ace33d92b31a5157562ec8610aa1314d4a8455d3859a03c409255d18be247aaae7c0df097957361cd867d1e99572e2e08bcaab9316bc0c555ad857a) (ReplayFast.packedGroup 6 0x48d41b492b489b7040c98a43cbad0a4e02145c97f130202f4145855514cd0a2e1458bc1017a1c9cb4b850f0aa60f2c5df95a523f2125c5dc8bc32e0a2eea1e5c359017a0a2c34e8c7328650a2eb4a80bd817a29a2144c309222902f69ce88e3241a29ac5338545296e29b405e96ad14ed02f648e891f14d6154c40d8a750e4e19ecb7989111226225c423888711ae4d7c69486a32962570c05c80bf017a136c26983cb0bd618ec0ac815d021e0cec53182bd2ada0a2c45d8288ade758e446a515da37e1eda5e7d15d27b1238e9ce92a90a8a52dc2a98bcf11aa08b447180bf2de54e76534920d14d6142c3d385530a8a388491794b7273a264c4ca8be317a61c9c4e3841d17561e04b81539d9c42154c9ce8bcf17c21c9cb82c77b083a5c0e93d88d4a73b38849ce96ad17a14e762a28a6d25271c9c3bd86410a7a4a4c440890f014a39849ce57018e620d3c928530b8b8a4c2ab7fc40d095153c61a7834b16ed3e7e1c5860904553e6e01994f09f333e647cf82e51f355b5e081816302b25b5c093537f82ca4dfab7ed42302b94b8e24a92e2a56b4e6c95a8049029539561cd8e54adf7114487456f989e60a749c656f58ba25bd2b7bc5cf0bf622d4421821111395bd62fd882921dd5bce7518f192c463c4a8a0c03d22815bc60308117010108e606a8238addf12e47a741cf8d7e073ab76c04725755bae7b18f5b0e863cd2436c86d01c95ba61ee8082a14319c433785510f0a4282474c4b9007a035447456e78fa6468ab72d4db07795a5e0b89696a627142c249931325c55b8e1e2924ca4e714140434149a4e6020c0208148adc32e04a0f56dfa49213ca239c3c508e54936344924cadbb1e043db56db8d1249ec3dc851b1f5d11d628e8474a7534ea498256d989fe1c9c28e8519231158de34483c5083a58dab6bd4d30291135e42384d6adab0af4b69d5c706c55b46299968ead9f0564b66c01f004a031a4adc1632d2e143c8fc810302b2128c89d80c3220a256ab65c4fb243b1bdc393921c9af336846cf827f1af10bd6258930905ea520ab64cda30f2636b2b63c73705655776393963892b7058c081815901861514287916f024e052419c895a8f071e0c94551ad8aa21c7407d84d1066e46b4aee87a908b655aa21dc79308755b162a0848f08c15b0e3e38570ad8305b43d356bb8f9a14342b756a98a9214bab52c39f086d2ede1ee839b1ce62edc7a5566b8bb2184a63ed64d0ab52cbe1a39508953b2a745978c7d2c93058c8d755998736400a63dc1632d2931d607894a698e705c48d74c6181f6444262cc8972641313e3919244965f2cbc4e28c592c92313c54e94bf01e231d463088ab10ca31ac8f0836318f60ae428a88e098d70cec91a4c618a6e4294851919b18e631ac630959915395926b248163153959264e28c5906820c2416e8b9706660d5c79b54338fa6516a404c80910c527164e28a9ca42b144490a513d8a6a5a924e3c31906a25aa24e2c9c5138e44f42aa8c74a27b5404639964918d644f4630839b0aa612a40b78f4b2cd6538289ec0f10a2605bc89e966b028e2e5c05680b1286604041698128acd70cb45cb5649ac5e4ab60b792acac5f153cb3547bb869a1a243c087baa5b3153433492d8ac4b144420c562388fe1a5aac6c54f2b1957862a7814cabab16f4aea55a7a71e0532a78c5a72c5d53462be81a2800f174c3108211000d15ee421911d21de15ec3804f6da9a23db40de95d8a9a3061c0e195d8a62b058c0ac4fdd9cd2424c1f290829c533f741f28e28a5a30b042fa872723e949967df821d1da5482e2db866aa40b528c2ad51c9a0d23f641088fb8960b14ec37b8b04a29302d4af040e9820203a4b48513b820a4aba884c7c129221dbc31b93148ca305bc32850dd803a008e01180c6825b041c15a812d0252018ca0f4f31820605623f9c0bf0fe534ce73780c91c05079e0f39660970744240554b81820a237a5bed59d0a5d2de6228840129a20ef2585c2eb041a0a1c5f2442b8c5611e421549778d9a08b2471c67d0d122f3a46acb8102ce08a23a3c355229108a65308229170a238c5ba881b170e143c3a3920d2b4a15045bc8b830ada15bc24787cd16fa299c33d83c5295a244c44392d12d5d1d1e1148b850e8e1f24a2d474784522e14699897714cd08a62a2874704522dd45c1897714ce0d1415e88d52c462de246ad64916fe13ec3a6c5ef21b91d1e28791f90a8a15b42b786cd0f9e299c3a695a6845315145c18229241a23545bc8079028108a65c1897711c62e143a38b870a1e238c5c287a704512356287856d11c62e14906848f16f22df428085ef078a0fb443b88d51615238e28788e312ee299c69985412c4934ce40d9205170d238e859810705a234cc02187370a1e435c905852311c51d3628791f92b4a2dec93291c916fd06be30986110e6e06ba328c10705a619448d595b709c653c21b3c36706a22ff21b3cf3106ce2a1a1b8d0391f0e06cc7dc436784f60b7489d8c3b0e9a0d9c1b8836b0e0e5aecb498101049154d606f936aa27744eca9a56bb81e256dca228270a2772c7c15f8f3186a62fba3a6c36706e20dcc1b5874d22761dbc61d8b81044a07dc58f8c390f5217c461e8f312d765496a929094ad7f414c3c9904ead7b0d441a98248a2771d341b3837106e644ec0fb954d8d7e08aa89dcf631e7a))))) (q (q (q (ReplayFast.packedGroup 6 0xd441a9833b012a05d41788c0317e60bb461b42f186a20d4c1788bed05e62fc2178c2f123e62fec60082f3a14a0b5438988a511ae4422178c913122a235c8bd90a5186a0b54389910885db1e04398817d89ee4cf20bac09500ea0d9c61e8c3b01c31f041958b12812b01d41a8833b012a01d40ba80e1184505d627f84fb1861038619d91b7122a45ec03a80e10aba30c2070c33b236e24548bd8075214a4c1c54340958e4e300c61e8c370f022f4a03ac16d06a60cec21c809500ea142c3d380e118822fcc8db8911112e05d461b84fb2ba22c8a0bac0750a161e9c070939f06de05d454640e1a9fe03820bac10317c503860b680e1012a10e43be807502ea0cec923890f0c0239840be91c30a761bdc06f8797060e45b20becc210a8a4a4ca5b8c2880eb05d404a807502da0cec60d8c1302fa307c320853d23021bdc5df417d867610e403a809502da306c8db8911112e0d4c5f496c109ea574458d41758aa658bc46a409580ea02542a0920d2d76307204ac0951c4253fc61a409580ea02547108c1d1886142cb60409582da14ec5e080951c42309204ac4390f0201d41a986411c42151460e8bf1264e52dc3988369185a0534052888080eb1f340b68353067601d454e817517e602547108bf0812b491c39391b5012905d69d28a7880eb05b403a80e1935626a42aa8a8880eb10e48f9891110ee225c48786010e621f3427c94ff067601d4070873f0bde1b6c5ce82b91496040c9d2850f02ea4b0c06f807310ce31cc8bb85412b2630ba070c0e11516206c54640e182064e9462196bb28c6150406f8867184d01d621c91f31222225c39887cd012a01d47108a8a80eb1f344878601020601d443380df05a605d203ac075060e03c48b7409589f217bcaf340758a1e040c19d84390f9a243c730853b122221dc427878109f212ac3cc87970b5618e437a8095026204cc0ac80b900ea0bb40be80e105e20fb41f7838f07920f1c87542f180e60d9496140e19226201c487860109f2033c03983e52b9e049a03ac913100e243c300817b03a220cc067880f09f201d403b80e10fc60e3425e40959226235c487884f0f020bcc40a82f1072202540e88833106e22c420f86850bd21a8a3e6d4ff134a268c2aa8a84887305b41a8835306762f945ff873108720dbc3e387cd180630049228911112e22ec5fa85ef0a021d1453d86f702062f8c5fd48bba41a2fdc320853d23021bdc5fd90f1256e124c5fc443986a258d42878a7a82db2f440b684390a8a59a221ccbd10f9e05b421c815909ca58d221cc0b917a21f3c45d816d273e4ca48868545087131ce6128c212b6a309a465c09711964e0260cc32d2a5110e653f8a81150a2a0c29c841d078a10e25ecca4b00f229fa5e8c16506a22f445ec8bfd29fe0d441a9833b1832308e1a8936b01e229ea60ccbfb0a66300427f8be50e62473c6014bd9a9d62f6260bc35317de1cc4a808c3106760ca407895b705a646bc0a588e1259a029461e85310a26308c37b8c190736554cac34be381ea471a5f0c7812c0d2f661948bd106a60cec5ec8a87151a2a2c9a587810a6e13fc8c44bdf867649825ecc7c517a215445ec836707164a8ca3588d497b30d4c19d94ff14f21e043988a8b150a2f4e27f933c97a30ca4b4a87cb14c208945894bc3a44a13549224bc19c4230fa5dfd4ff182d065e8ed819697570dbca2d4b9782fe06147be817f1f0e0b947ba4b1385aa0e2a485c4f723111fce05c81588f0b508c0ac47518cf655da2b5c34f2a1111164898887176508a62af844502ce31cc3e38a670f865a841458a7514e6265411444458abe15acb5085430ea2299c0b996c109ca11149948784888b5b042728543088a1e1619892b4888b1cc42a18571091e5b0427a84e509c6138426f828b0aa60cc49b581592c664e6c19d804908aa4e0446a869721ba11143d4801f00d21de43c286f121a217942f3890b0e8a2f845e883c50fe51d468f396a10aa6059c46a834314ea2efc3a8456b8ad6157c5898a6702ce206c5cc828b0a862eac3e18b97132a2dd25d5d3e114c52c4e2b5855f274a298a53bc3450c762c4a3c1c1b31fd911162978445250d1c2e38587828ad715ac2af495b8736401a2b5c56b0aa623545d593a5020e5a5c0b8916314ce0a2c4c8898f068e0f74b45815912b62ea405c848f0f0229da5d5d6a114e915ae5d5855311aa15ac3e191bb14e62654534c167051515aea2d855311aa0d1c1ac8543177e29cc116867d20321a5c4ca856b14d12efea2d87270a86461c53481672cca4ca45368a6b017e58da5d5d23114cd2e6e19591ca970f043c0b3815894ef5b8c5e84995868e4d3a4c9d6231ec1211e1a396d28abf29dc4238a6729422eac4c98b9b0abe2f7c5df94592149211e4c98b9b177e157c5ef90a5115621941a2816306c6211c15e8be2932748d45e082d10a2a2efc2af8bdf214a227c8948103132a264c19d835517561e045c393cb02c605644708bd32276030c8824bc18abe2f7c9188a6717c648d41aa964717552efe5ec8bbb8a962ee607991b10a12058c95188e092ff03d4267491f868a477248ec731165d157e0b8850f05160f7491d945b0abe238e07896d69177143c3e79634908f5a5453b463ba252220c33d93888bd7141c888428b817a0a2c2f593bf28b631ccb4a87d28bd71514a2d920d0206) (ReplayFast.packedGroup 6 0x9406382dd0aa202f4198939b0b2e22b41c9923102fa0f24aaf85890b22184400f801701024dc425380270b3609240b2815d06e6533a3ccc16524620e440ae833b02da1e5c4bf89c28f2f1c9cb6c96da879302f40b28025003e1e5a05ec0bd101e059c05e8799101e058c4a140bd817a0f1c49340bd817a0f241e3894a879323cc1e482bd14ee0e4205ec0bd0f3323ccb2383c8817b1e6405e86db12851e661e480bd11e64efc4b682c1292d1b6e1c98017072a007c285849f12c90f260be88f30db628ec1c880bd162628c4852889f22521e041a093cb135d02f61e480bd0deb03ec2a483930e3a1342237d397258a2eca05ec8f3017a11bc37a817d2aba0e442cb85910f9a280c51785ef0f311f3623788f3017a1bd4a6187cd0a665a323e6c46f02fa02f4aae93af0b2e164451b83910f331a443ec867b21251bd60be8391147628fc51890a5113e44a43e64639894e2eba1e4c46f02fa02f4aae88f30fb60f2431c86f5141e291c4c887990be625ca3ccc3090666419237ac59b0b1211bc0be88f3017a1f6c1e487212aba1bd49d78a3d131a28b237ac59b0b1211bc0be88f3017a1f6c1e486390e4255741c986f5142628d42f7907d212a12e477580f112ad1bd60be88f3017a11bc3ed83c929860c2429b8557114222ac730886522aa1bdc3cc4639947e28dc5218a2f214a1bdc31c88a087930e4c37a8a07146e290c29b93bd114239848aa86f10792252a37ac54b02fa5574a42947b094e4222237c0bd11e611bc36dc17d0db6254a237c46f07221b6c9c8867b1226235c513893488df059c342894a817b23cc4c080bd0a8a0b742cb859b08de1f0c40a446f8a8a0b74258846f0dea520a237c17d0722516c1e2893912a610749c88913110e059c8d1846f09ca1fca05ec98111e605f45078167101e02f44dd479789ca1e5a05ec2bd0a8a059c16e84b129061f0c8f38f35017a4a8ca35498191e605f44c58a0f140a13fc9c8891522f64e5c500832b1301262e4c58a29072223cc0be84fd272e227c441925f163602fc4d74b1b89fa59149cb4a29931623cc0be8a292c8e2882514c98b11e60cac0be96471321268607d8cde9317268450d832b131520264048362934305f421684a11476005c2c88589003e18544b680850bea01e472d49658102104a479c17d13f20e4447989f32c86227c8948a2891e725940be89f905ba0e4c25885910b1226842a28167245e520c8fc89e70c2a1bd43e185030bea23cc83e4b138a0a526a515c6f713dd28a64cd87810e4e1a243d949b98a06526a4d0c39113ea05f44fc87810cf649dc48a917b1342590c4f949a193ea0e440be89f90cf61e0493b891311ae289c4f38167101e48344dc89a113d5289e2f786a293430d2ca6680b902b2040c49848158f1a4c22195c54f07260e5c05a961a832f031c0b0417d832e2054195817d12ae24e4a4886691241065e0cb8537102a0cac4d09231127626fa4d0c59b05ba165c3c7878d134120560be881512610cae0be8815065624c24e2d64113350cae0cb839102fa14d420e93a10656252a427d23113890cae3e5842d109e0cac25081651eb10e1627b90c4865705f41c98017072a007c288860d0102105a0cbc815109e166c013858913e60b545138a3d29221c4c19587c1145228ac51b8385291e5af40cb4a2b8722165c2c8869d0cf61a44252908c945319a44c54a27909e166c16e85970f1e1e3440a89f305aa0e440138329261248c40b2854f0492270c50d8731069625fc0ae838701721f2ca658a36944b3cdcb3f8f2292ff0e442cb80250b22007c03a80bf0d121a6c06381b112fd27060b289a9818e05724d1cff705ca3fa24d0c54f261125fe75e8ec504fe3ab245dcf3d1e0e0b9479343c782060f1a0bec10302fa05bcb4943c7804a007c1e3417d9176213c40a839313e61e04398834b1c4605f44f7493bac1647ca45dc815117651944dc415f804a007c0b48103018e057a45dc1690d09213e16e88ba902b213c16e8815128622ee25885452d42520a3e6c3410f99213e16e83910b2e166c427878f0efa1e3463d83412612153c49c913d1249213e16e85970b36213c4ab878d28ca273c8f9891522f6156c2989308909f0e441c993c5102a24fc3c08341214a227c89493cb124920561ac82dd28ca5a1a407c10f2d9d1f363c0867b0f6d1e66b4d89a48f2f031c0ac4391872224ea37ac49d26450e461c88a270db705ac342c1032d9d18e6730959487230e44b248a2a87230e4451485e997be48d21c8c5e914560e44a3289c087230e4c7118a2509ee0e422f4c3931c46289429984f70aa248d4984946506761de499d89c0887314fca42441f89ca0fb60b9939b270205621e4c50912fd0f1e0639314872326841c7c34f26dd0da639b810f29b90d9e29584f286cb18742d7864721fe4f62179d64d0aad0bc632e8b4685db1cdc3ec41758b4a0f948a0409583ca50f203ac16506a605b403a8bf12d2a29e203ac33b012a01d4a7f816d25a624548bd81752d2a429461a4175a14a2a1203ac07502da30ecb4a8a8682db01d40b68c17150d05b604a835106a60cec27f853702da2f9439891ce82db02543be833b2c410256a7f807502da0d441a9809518722a745ff8c3318820bb461f816d135626a40ba42ed8a66230a0bad49105aa038419587c10aa205340fe8f9e812b)) (q (ReplayFast.packedGroup 6 0x45544cf86f10a8e1322457c9a72c8e266a0cbc9a71336590c455880b140e02e43bd80cd032e0294aef89a49133168c2e788af113217ea5a3c6b926c12cbe01e8bc684ab13c412a46538a9a194a3a5c4ff0e9526a601f89a8963705cc60c48e98b6223a2589c35126fd0c6618c96aa961b49a4a3f43858a6a0e12583c1ef223d1b6e9df86da95ff058c89d4a298b624502513c5432cc9281ea3e8016840307d4a23400584020012501c0a12af128069008016839b15440e64653a8de194a4efc4fb160d277605f94e893b714d4a3649d7817e539a4eac0fb2bf114fe2a1935c898f14fc26349c581f6544a4e0d0a708e526fe9d4919a937716a401d937c936b153c2a58bca935316d49b4818c931701d41ab4985809a440422d9387257526062d7909c92ff3dfc0de8f68876f151c1db496fa57e406a4b3c967161a3e744b3c9671c5a06f47f64967837606e471a478392ce1e0c7bb81bb1ef1259e7b28f9d03823e923c1c1b70f0525962758158923b02740ae48bb9ea610d47a548ad8b5e4f62407cf191e2e1a7c78a46918a2601fc09340258baa18bc0c186990d360a94008802501861ac49c58158878f161c90b4391868e37f216cc2d90a2a05a49614323901e28f20bec6612c7905b62a1878706464d7205ec50b2c69005e1e380bd125e0f1c0b680171285009e8c79320802f009400f817d004e0f1c00b873f115a13940b383910a8a468ca4d87d326aa037c4ab894b111a24fa1c8c391078e22b427291a30f9e24c21c8c017078e22b40b384e5004e165c2cd85910b12007c45d83912346151436d949b0ada4d6c36686b52d9a06c40ae96770676515490e89a48723005c01383590722059c39f85970b221a443e994791ec122ee15e8926915b059cb67416d92ce05b2342c2b923f905b61e3816d017a24ba0b6c16d0a964c243bc80172936139427f8025003e031c2ae8161113e0ceca9d416d802e13fc2cb859b0b2216240b6947326121de43938685115a28d429988bb28a922b600b872726121de427f8537115a269445dc347231122b6984877911591a1600b816d0b361cfc2c494730e42154c3ea89ef13fa1bdc342899a915b005c0cbc6f70a6e1c9c27f855924c22bfc451835b18b105b6a3a801707221c9c456816d13fa2cbc4d9416d802e13fc4569397113e44a40b684e5004a007c923833b032d22b62cd80170e7e1624a3a87210aa61f542a78a23142e1bdc4cf86858722165c2c886890d36426a31dc689068e1ee20b6c54f002e13fc1c8947502da27ac4fe93970ef6271444f416d802e51d42988025003e05f439f955f020613fc2ac8927113e44a4a568956810705b45014027872e12c42a19470802f009c00b83c71285005e0b388ad1176206c28683690722165c2c88685123a1a743488957002e007cb568939241a020c33d83931e9a38244938935068a0f9431d91e2923b151486b894a915b22ec4568e21123a02f41c885970b2216244e989f502ce206c4fe86910cf6299cac689eb0cd619047ae491d8a1a5a7a456c02713e6059401380bd13022762238c47122f91ece29a84d509b2155c9628d2888df0704707415f89fa11ba0a1c535083a3ebcabb87b3113e13542ab40cb9156202c06540279176050c0af8965004d057e45d8143004e25bc0af947513f9057e45d8143004e51d445d8143004e25bc1c885970b3616442c48a23115a273c48e9454804f02f449780bd13aa0e442cd802728ca09244da815f13a624744cc415fa8ca0b644bf815e9303009400f898a92df259c1c885370ab6227c4b789eb0ef627124b7c391017a259c4b785370ab6227c4569129130a26024c6c511082d261629b855b113e44a43bd9641295a265a4c0d4ad137d25be4e9896f113e44a4a5689b528ca24ba4b3c965017a0f1c4974965804a007c1a889c0865714d4a1b4143878e22ec1958397096252741958967127e14cc4c28747028625944c08930930b05943a389651261259e1c980fb12cd260618c87cb05aa5aaa0a1c54f072e12c4195949d0b12165cac6866d2c1e164434889810286037c4c2855f13123cec7ae87931199262e1a889a89303153cacf432b817a24bc1c880bd0656276c4b7889f18d618ea195c0bd065625f24b7c3932a7a42944ef93c513ad25b633d8f5492cf151ca33496592ae156c49388f3913e44a4a5648bb92a6009400f88bb1476031cb5748bb817a2774a5089f9020622ec4e5955f068a13d49b79475148d22ee05e89dd115b009400f817d818e48ca05ec3c7017a05f44a948158962520a407c6f714591fce39387cd89fe1e663c08c88883f107c2f785f512dd107e50385f112cd0fb649f86f712ad0f2651786f7148505b637b8a12817b0f2405e82dd072212c4012801f02ca0f1c1f6841f018e05640ae84e502da526ca41854f0e4e1eec48a917b268a24e49cb8942883f02f419887c5004a0594918859705ba078c013859b049222ea1f6c0bd05ba12c400f85450f9e468ca4184e506620fb21e4c0bd05ba12c400f83c90a8a05cca418331083e1e9a1e4c3c7017a0594012801f1352165c05e8165246205f43cc8591003e06c41e4955f0d2205b40ab836b2ced1e6605e859102fa162430883c90b3605943cc87d129361c84b754799817a48c40be83c92abe0b74013859b0492059419887cd0706055c3cc47cd803e) (q (ReplayFast.packedGroup 6 0x1a7411740098cea04f46c6852b096612d411b82571b1e0c0c1ad81fb0492367413d8009062a0ddc6ca81c1163100260048d770a52139c245848310021b346ca85a90382062c40e884d058a1cfc6af85690fb1095e33a852909ce095c11b8d9d062a0e02412c8411abd0e0615c84e909be357c6c986cd0ad21f6495e87d686ef0c546ca86890cfa07045af86cd1b250c560048d770bb61b24a0e8d2b037e2c74a0a4257862a122a11bc3811abd07ee6c7835b057213a42758d8905620b7c13e8c44827b357c09e8d87057213a427584df1a7a00dc0fd8d2b037e08dc6ca91a7103a2134412812b0192354c6af837702aa363c5a682571b361dcc3a182c9058e0d0c5454b4d9b1e0ae427484eb1b120ac413e8a79068e2a4211bc1fb1a5634f40048d77046320040648d5283f700246bb806303f60704a0b8d9483f7361c0048d77280634f40c08529095e148c6af8377027235640fd8d950bb64f04a1c944d1b22119c6cb85b9086a08dc5a841fb801235dc6c394031b3200dc8d3881d102207ec6cb8b4d01c907ee0fd82310d8636725a6c037234e208442d88930b9e16a4257869f0c3a17ec2fc864907ba1d0c216839b1b364bb46c8457587ba0f946c894491b2508de25c8d9a83330f945a64009801212bc0cc85b50b5e16a46c88d971b2a44049e085751a79066600483151b0e06cc0cc82371b2200fc6a994111b320024219c4331b3915f6359822e846f08dc69e857d1042216c0d984af1b262f0469593c10802496c6ca8bb50782113c2e88d9b0b0616146cb87430bf21a7434f86931b312f0618d8008904b04e46af457d8012011c2bacd2b063703246a9831582aa357a11bc82110b606cc6c9804d095e5bec2288d952a2a0ef42e88d9b07ba1d0c2fe4199833206cc2578314801306cc2578009104a206411b83158b6a16bc6c88d9722024f8c69e42378012209440c8199acda00ec01b8d591a7a063e09b8d5e8013363c14081b3095e002441f8817031e48dc0d18d950aea59b401f80311b224f04695418f836612bc000805b2cda469c69585b51b2a4f046c840098012361c5e08d5e80132f446c68d8f050206cc2be818f1b1208dc8918009069a06720c7c5d11b2a363c0c78d9909d20ae42758199056a12cc25a8249062a0c6c6c386b304592f065e88d8d06ee363c0c78d99050213a415c84eb03320ad40d984b3096a067c0d1800917a63624124831b178208b25e9cd8f05020d341194bd19b1e0a0427482b909d6066415a81b30a5612cc25a8307060609246c482df046608d400494d087030e046ce4bc7808212c425a80972b612f0635b8d9c9767137c2974baf8cfa490a503c6cd095126ce21a8dd68ca70c9432949af8b06161434949ab895e52f24d3c4f92371269614b829906cd267e2a78bae933b41ec84584351d311e961b187a50f6d266e2a7846483f31a4c15281f89333025c0a749978ba64ffa4bcd16103a525761ee92ba850b18841088284924b18841088091050b501c14281d0915f0bec29747bd8e72452a21cc545264d065e21c89a70f7a26bc49289b312f214dc0cb8017092a2674457899b25a22572492c439134e22bc4cd87bd135e51d4b2389988f7b10e44d38979072624949e289a5032e005c24a899d0922267c1cd87bd133654d486147bd802e065c4928979092a2674248899f07264f144d2839b0f7a10e44d393bb1e9e227c8948997002e0e4c1cb83950e620d1483787b902aa47c2492c9b3140e266c0cb8439134e005c4bc8495133a13f4248899f272e227c89489ab1249281e21c89a7032e005c4bc8495133a13f4248899f272e227c89494ad132f265ca32892492f3065c21c89a7140e266c2cb859b0b2216245e094552646267c29a8979135e13fc2ab889f22524e445d94979832e166c2c485970b222f04a2a9323133e0e4c9e287bd263e25e25e0c1970872269c503899b002e0e541cb84830cea1dec5df89af263e26749de889f225252b43db899706760d04087914313312efe29b84ff22f249e2503c197140e267498f89af0872269c0b28017072a0e5c24186751eb2590c3e2889f136644a493c4a078872269c0b28197002e0e541cb84830cea4eec7ac889f0f8a1f2c89489b324f226ba21cc1970872005c46cc4970a8a495a21cc017032e125c1c98439264623643e19187133e25e64d294f3133910e600b8197135e1c9c1ca8397092e120c33a858913661dec93c890f1222180473088970872269437b853b0f2a18dc50084fb0e8a267c2f382f5264a267221cc43912490bd637b9586832f249417a88032252065c081850f29ba1c8c2a2923526120cec3bc87b485eb065c50380b9019a02942a2816712f224940a6923506720bd25d9d475133126aea3294a1132e47cc4cc4197832e22be03a923512491fae03a9234832f22bc4cc87eb135e51d40cb89b28fd71fac4d283931c4624923f5c9a70fd62efc4ce47eb915e26644d389ab0a2213344d290a50a6622ac452880b11ae269c00b947513661fac4cf854f24dd1fae00b8393072e0e543209243240a19d42f3848b0fd6105a457c9a7072622bc4d78bb3178242944928e2313492f06288899b115621941b48997292a47744ae4bb3915e26bc4d3899b135626749dd88a11cc22ecc4d28bbf8a66281c05c89bf12b92ece4d38393278a141c4d9853726b2) (ReplayFast.packedGroup 6 0x36445258a5b0cfa3d140ae96231e7d35ae6b594a116413656189941c9b273cac7a087431e8d36461b993a69b1f455c47f43758cfa0dd2594ca9d165a10e47108b29269e2cc26c6c5351275362e06188889b13163c8934d878a9a57ea5a6cb1f0d122d72512ca251e022d341708efe96432c8458a834b162d264e54e867d13263d62590c34d069e2c923f2c67d11fe0dd68c6924285970b2c1b5837d06ea0d6479e8f4916422c54b7e834b0fc92c861be836b044a0b2c590867d1ec205746bbd6231eb135ae525834f14991f9677d82871e4e093c1268ee11de600ec3f2818896432a74590834f1e91357e12186ee9ab33fb40df8f789aa702fc9264d3d8ada15c428687d29a5714dc96f93589a5348d453d4cdf868a4cea644c10302c6049a065c0cb214931ce1b08c5990ba218c5e1d12922f62f0a621c347237e491a435c5ad182621ac3264c41a60614ba61fcc0121da0aec54f44818902058261bc55124a9308e92492af0399233e24b88ce9833214c13c4c178d3e5082609c5ad00720e8a601c09d018d300652890ed14b92ffe0fb8bc497f316a40e1909c97ef1fec87e912a97db188410881d097cb160ca1d4285812206d414247058e0a1bba5efc5070781091612286ee97a7150ca5b4bd18a0e13ca14bc29709e52f062de8610917722ec7394bb5a4a64d1427b8af296a317444094b4d9e023c82585d057204a0bac7ec49b382fe172442992230b3d25de5858efa904f209c3ca48e980d24e32412c9b31bc11fd62d796790c911e8613c87a12ad11fc616e90de8c33100492d45b38a664ec21c0cde91bde1d0c6e04377881a186218dc40d010d09f63c98dea84db14a42578523259e214c1ff846484d737843c98de284bf11fc9f842578ad21f6a11bc5b322b508c60dc828483e71e4c69741998d3a547a0c7c27d05be1fd43f840099b0e063c0048d6b070206620c7c0091ad606640fb8d9703e636340fa8d3d031e34ac2958523046e366c3d787930462095c12c8d89060a2cfc16f831b1b1d095e0048d6b06ee0662118c0091ad606646c5818f1a5607d469e81b9038a35dc1188d94846f00246b5819903ea07cc29193ec833300246b58523033209bc1369445029d06660c78d9b046e00246b5804f1b3634ac27384e909be2f1413287e11b22362c2de8d950ee6105c3a181c5033108de0048d6b0a4608dc6c582571b2a511c12f814e84af35640048d6b178a364425c818f1a5612bc27384df0bce0f9420b8bbc846f063c6ac84eb09be0ae4095818f1a5600246b584af178a364425c8a57037207146bb92fd1b29063e0048d6b02fe14a425784e90a46137c4748d8b031e2f1c69e82571ab208dca1e943f178a170c2e38d950ee636442338d971b361d0c25c84351a0d08de0c780091ad6095c0bf8bc70a4608da12bc18f00be20920c7c8e91b1600246b5852b09d2148c26f825704de366c0c7943d287e09ac2c185c31b2a1dcc6c687af1b2e1d0c3c9897716e5063e0048d6b04ae09bc6cd88e9008a05fc2958529096212bc25a852303ea07cc0fb80a31b1a1ebc6cb80290f26018c0c78d771b2e34f46c580091ad614a427484eb0a463644233843504b20acc6c4827f18d9095e0048d6b0a46095c6ac88e91b1600246b584af09d2137ca1e943f178a160c2e38d951b22366c3b984b90e862da44bbc1bb283a35da474c0091ad6099c6cd82651ab225dca1e8bc50b86097c1268d911b2e36346c4879311d125de0048d6b070309941bbc52304af07d411bc1f3029d063e967885308021192004c52b0012362c11b82571b2a0e046ac8261023e010c1278d89060a063cb5b942d1aa635dc0db805d2766205c421923704f60a1c6c7836b06ad063e1c08d590012362c1308377030e063c10145758d8219aa1c0cd5f070200ec12b8d950b5208dc0048d8b0242361c1bd808707ba15d46bb81b70ba20624410885b027a17ea2bac2370012362c275941b052a05821c0c3811b3608dc1bb80091b16061c02f85751abe04845a6921b12ed2d360048d8b046e048402f825709be0decb398087018e147c117497784c6080a219c0472b950e0601d82571b2a16a48ad8817108625dc6c883811aee095c6ca85d1036e15d46a9805d27f606846cc8d87043210cc6c74575846e011c00485751b150e0611b80470012362c0318380963b16a40db85d10bf525de01d82571b2a16a48ad881d102212e40724257846e00246c58d93081a095c043457584ae548218ac3dd010d08de6c98d870012362c18a82371b0e1b2c11742379b0e08dc695803106ee00246c581871b2a16a40e181891042216c58e83dd0aea364c69e80c912ee354c6cb820906ea2d345a885cd0ba243ec6bb4b518bf2367439f86cd0fb12d3634e869f094e11fc6cc4b1d9b2a34ac01881c30312208442d85a91b0e08dc0048d8b1b262c746cc85cf0bf617f434e873f1b3a0df43ec4b1d9b0e00246c584eb0d722c748a38160963b361c35c8d951a56070c11b83770012362c0c384e709be11fc9b084a7163a105c227820906ea08ba58ec42d08a226a46c84977895e0f741f28d91089e560a2bac4af0ae90dde1bb8d928703592c6af43779b3a0ddc4bb8d8686ef361c0048d8b062b0dec6af42c58a46053a12bc1211abd08de0b38d5e83f7010403194348013361c11b80091b32367435b822e827b)))) (q (q (ReplayFast.packedGroup 6 0x2f263388bc920cd3d3625490629e8f16a4b5a4f458c66443a5edd0391f0e0dc40df94031c992f262af8bdb0c822f227a1c6310f19333e79d8cce9857321464586f7191919ee33d8c2a9e830d3c9694c098cfa19ec6044f0188363c0279fc34d069e313279dc689017e532279bc2252919275e4eb8aa8863f1c742a493f3063d3cd6393931b236a5742798c347068a2c52265c66309953cae8c283e29e472a4c1cd8a949e431cac15e87489e0716d484e4f01a6560c0a738c4211ce24a6244cc69f11313ab63318eac9dff06d49ff442b8a5210aa1ecc48307b13bde1999662982f168c60b4eef8672563a61fc359187d0956275825497f300c45fc4c13886a304a6afc7891abd3bae02696fa9dbb02b48504bb7896e2eda762d5bf295d3af60de96f69d5b149c8a44ea9868e5b525bcc04716f110ae292842a9d471e1ca2f4d3380e63db25f1cd331d45098e8d9826317c51ce639d87389d4b1e24ad9473989da1ce494143b7848244ba07ec0fd076d1a3611d921088e71a2423946358d1a075c31a4e718e76575a72dc47d09e51d361ca83970e99387e81a8fcf042e3b02707c34718e5382619f885e9c0b1ae48314dfda2d2428a6f7c7352322106c92c44458d1211149e54deb8e6e0b3c3b94c39895e56e437f4b6d953a30e40cd8b6c9bc7121400b4b558a822d526bbcd7704e5375e0eb81d50b3e00a439d940a8e671cd439982f09b3b0d1c1a28bee9b370d1c1b0451f8c1a147a6ccc4e509e21db26cbc34714f5341e1a38d0688eb0d1c344863b08ea4f2a6c9c19b1b42550c7ce4d919a2a0aca6c6c4b9201d1c163c3873304861c126c4cc9b08c611941d5928c9aef475c1384d6b891e46a268ac4f306265a72684c3471511341e1a08bfc9a0b16ec3094d03868e0d1453c4cffab4604423adc75b097d338e33e834719831dec8ae4335866a4d8a64dc66727e9319e1a191dc98533bd478a81bd1c0530860908f3c98332a6c15d8a5897a740747d5828720592e6e05f93c696bf2e2c062802882db1e3c0b6822896ab1274afe484989be21225a5c689298e49e259dc78122b92cde33f8473817e11ca594c2bd25112bf6921816a95ab14d427f93768c6b109c31a42b18e720ac253bc5f12329285e1979526942b234c92149c187a61a6a467c8cf1a2a19f461448cf8d1219ec619456b8e6215aa3e6c52d06011eee3dd8689017e27023dfcafd0ab51ec63d8956c8f2f16f42e387728e9b122c00b42d988a2082a0b5cb4b02d633044678d09235e2b520b5c1650e9a326c0b58d0315aa48c43f58c670e620b6468485370f7e1f3468342d995aa48d419d84db0fd6040c0b58d03142e28549b583310aa24ad4a6f9105018a017c67f82d90f2e341a52dc7c117351d360b58d0316962cec683874d19822b548908a5b2daa319a3dfd69515a91d36a508ad482d7285c50a816b1982155456a416b82d62cda2b8c54502ce15c20b5cad5274a33045948c6723ce05ac1a287bf0f86341c68282bd14ee2f4c67185010e9929de68282bd14ee33fa5a5c16315a92cee63d8ad4966f233c6844b29a3762b52467cc2115aa0d1c3bd8b29188631cc8ae8d071a0619f43448d0519fe05ac4674b2995aa0d1c1848c9b297e340c9308c7b1a0d296e19d85e28a87150cb6149a7836e387a4c9c67d284d2136287816b258121262a091cc8f4339347c381c320c91dde7e7820f1d811c0e39591f48db31b8c39e465189c2138c2f245798f0e0c12241c395072e120c00b457384820c021e3c62f0d350d4e16a929c864f4cc43f0430d8a72269a165c6d50baa1b62164c4af2d510b0e155829f0dde50320d1d1910ee104b63bb87028213160c93840bb80420e0a012c14100430c9c165812d070e0d4c165812d004a4e7c0d18327070e08940108a9d16ce0d4459d91f3121e180405d8f610d122d7c98994b516962d5443385390736037c4d38f4f0de2306205dc0bb14b50086165812d1e6a00940d18327070e089433e8f611eb2154c19d8021165102ee2b996231e6100866c494252c463bec754827f041e3c9c78396bd004258b2012c1a3064e0b2c0968387044a042454e89930cfa3aa47b080bb284a3bec1a8820f1e0e07940f480251de639d47ad80372b520622084c2cb025a068c1938387044a0b0c3988f3506a20b2433e810885932cec5b68b4b261a455c9dd42c3825a0c9c1658387034608941a882c30cea1a2433e8b5f16762db4af28d8d16a90b0e19382cb025a0e1c1128f3502133d846c494251df609fc79396bd021235dc0ac41a3864e0b2c0968075070d04b61b98327059608941ac812d03ee07f40f581a31e563bbc73893e3006e2074408884d03b20b24161873f04f615e418687a128263b72186c73f1e6e0c3451293b504ba0f1c6c9430d81be293c18695b5166d15e62bc8f36825b04b40d1cd6b0346292c1a69121149d068e1b98650825b36441b982cb044a0d6479582c310923664096865114b504b611283731b220d641658f2b0586212442588191e86366479f812d03463d12096cd970d3e3d046cd9547081a14543aa812c9b37041c85990c70c2d068eb118ea503463bdca018e05019222b473881f51ddd068e421857b00ba068a6ccc843153a2c5433e8f45284a3bdc79f96231d4a02ec2bd81a383463c0c2e682a49b2f292c33e8a5a9b230dcc13d8d6b044a) (ReplayFast.packedGroup 6 0x36047817d001a01047fc82a903ea511405b8bc520d659d4b39905b07ba03c477484b9145200f443642a99f0e0aa42a98f8720c612860208dd300f641940e081b720723ee4b78930f00c6048c042938d07f20a7614e84f28553419c2a990630082545c7ec85af0c3e01ec83282a907ba100482d8871031a41a4410885b0a410aa603d90650082545c7ec84a90d7241a42e794d3010a3b2c03188131f7101ee36596fe80b35bc404283f908165be2019c041286900360478e4d00f6012c7fc81f50402419415481bd038a51145e287e11f7240e4835905b0b061f7c1268265071a00cc87d8fd9204a3ba4765817b012603540ba805900190aa60fa814080f7023c0be8ff920ce3e1c2d78e4d0aa6374c8318255115a01ec40b88211dd6013444a889310b64194a8b8fd905520f741f8852120d21ae45a384a51d9615ec7dc85df1e7a04fc86586928553418c2a9923f09521284835869d0d7211ac85790690a6e1e442e78521215a17e427e82150e82462212acf871c9a374c3d081b5037e1b2c7dc9039094a12a42ed876b04aa0f4415484f28a431a7c9fe407ba0b6418c2a98e4d0b5e0634410885b0a4212a41ee952f103e1fdc0189063214a22ac405855309520f7405280cd00b201ea290c69d0d961ae4832906907ca4ff2154c29d2a85023e04782a920b6232c7fc82a920b6191402985210b8207dc3f046458a423fe47c38e8d0c8a39324ffc0c91d951486154905b011e1484465c40120c51fb60db8b1d26f25ac2290d0670552416c746808f0a42172402989b5259e03ec0a746f383ca027409745219ff23e1c72683dd02fa154c83183ff20ca1e840648ecb168e41a434f937a85533fe415485210de6419c2e181f728791bce290808f07ba3a345899063081a4194609886f119216b40be85530746305c0469069168e3b2a154cff91d1a023c29087ed20ce2f247c3817d0aa6374c83186c5081a102c83286f31fb221c483488cb1ba6017c15481c1036e40e47dc90fb03520a6c18942a98c42374c0c688171086447400381d11f72085487d942320ae0aa418948cba0d216d47468039117b3b2ca1880d290e32d1ca018ecb1f7206dc2bd881703191bce0f586f32aa10e8e01c83a28fdb3e1c2da803907ba4bec60945219ff2374c29087ed03ee170c83186c52a3619bc2a886728fdb14847268e8d0072023c1ee9067086a304c43887ff02fa154c06480ab1d9602448318f3d1fb22d1c0aa87df03ca41a482b8fb904362dea290ce4d1d1a023c1ee8f870a42419c322c64520c51bce94b82128c8b2f240be85530c8a41945fc8817223a03247658b4722ca3cf48348fd902aa188482b821503a11916362817d0aa616dca308fd901921294765847f1002232a290cf871c9a10d44d487a1036a10c67dc80c910023b2a047c08f1ff1035e2ea9208811f2db406b808e87472e0c1d1408f96da1a74047817d0aa6419c83186cb0d72128483290690c3a14847c3843120b6011cb7280868a430114043808500ca017c2458525029a04640a744319d1a59540e09039010e04d6090811f028d023e7468b6d011e419c06bc6c520c5023e34e817d0aa6418c36586b920d2023c23584a0811f187483285cf0b4639340be8dd10c8a416c1f18f870f4222b49ea836526f6205c40f88210a6a10c49de84fd07c2225442d889f11461a2c2fc87270ef61fcc3f6852101ae023c09a46458c3a173c2d1802d086a0f94b1889ff10de21ec46488bd0c8a17ec2fb87270a6e071437993b0979302440468f691fb12db60be85531e992d162e092b0962710d483188e58802416a465d069050a3ee21aece4d1f0e1e840da85b711ca3ee20becfcf194205f4b458f6107ba0d549188ff9044e09ec16e823b22e2409418081eb03ca07a48338f871d1a55ac2d7803722b6205c40f883f10de08d460986df20b61fbc835431987ba12820becb6d194205f41a8816506322c4ca50815d044a3d8493e824f2b3e051c292938f1196025c87992e282fb2db40be8c57181a3fa45a28ecb09b6066c05f8f611f72332ca128b0282fb2db46508bc91ff2089c0be8c7b1ba63d8460c85112a863ee46ce905706ba21748948f3d02aa3b2c7ba8bef18f208746604f75ac5230f40cd94ad16dd2f2665082dd1eea058c7fc822701e23ba40a381e903ea07f47ec8f8720ce226c01d8817103a447440896812cf52db66508fa5179248c41a8816506322c4c82b95bf02b64d9c0ae80211efe043406194231f722db416a933329c617c4014956120c93da68b28eca9e7f11fc8694bc99ba64a5c5e44ca19f9e3fe47d78ca11e7e341c7cf4f3f9ed23cfc9188c87069a3e7e82b81551e793d96020952099433ebc7b48f3f2462043c26d8161157a3b2c650808720c6393435c80c920d23a3410b8f9e99433b2c05f833b06c221748948fed19424e443c0930d1a364574391915f043a3d927f6c49520c53da679f92311ba62ff46068341150e058c8928f69186230ec58291af18793d860438a591ec239327f4cc57181a508c9038b449f9f059c79e4f798c62589a79fcf791e7d3ebe7bc8fa5845e3fe279fc35720ae341c79f8c0c9f3f453c7ec467b8cfa19ea7bfc4a520c53de60b28f3c9eeb30fc7b6c2db20713da628a873723de208c859860d2dc13d9614a8fb89ec301e45654f5da8063ee27a7c6330a5d)) (q (ReplayFast.packedGroup 6 0x1140e7800d20ce0094832808f1d1a10b435c816903423b2c7ec808d041e50bc41b87fd220600e4472807a839f05d47fc809b20ce009483281791c9a500c7dc85d120c6500c7dc86b902d23b2c0d08fd90c3e204a0d0c1e5045505e6831802520ca00347fc809b20ce023c74689ff1ff205a404d4175804a419404d8f8702ea1e840db8f5c82eb00347fc809b20ce0094832808f1d1a00dc21696b1103e1ff4055808d1d9605a4831408f811e3e1c0fa812e82d31ae4b11412f9c0a08aa047c08f1c9a500c7dc81b728063ee42e881751fb2187c4098ecb00be05a49c0408f885a2fe440f886f1f36416c2289062804b419c04d8ff9001a1acc2ea812f1f7200947468179034248240478ff9013616f40e78fd90122187c2ea86b324120f745e0800d085a374c01681b9220640e43fd87f90eb2441c88e8c130e0250bc82d8ecb041a43540ab905683433fe404d812f1f72009435981a1041208aa0d0cff90136175435982a482f300347fc809b025e3ee40128e8d0baa1acc83381791f0e16f490481cf1fb20684047ce4d011e101c23141a1801a10b401681a10ff6440a0e7c1e50c5e0c9a0d0c3dd220e304c82d83ff20c505e60068ff9013604bc7dc80251d1a17543599067085a00dcb58881f0ffa076c0558fd9011a434c765816988fe418a012c5d50d66419c1008f8702ea3f6430f802517b606d472681791d961c044198169007e06820ced67103f505e602086b32a42451c9d3822e804b08047c381751fb216bc2ea86b3004a3b2c2bd8817115a06347268169a0b6101c682402582ea3f641008f870d66009481c81791c9a010402f8081028208bc0b4802082f34f6440b884302f10096117837b004905e602d8f3d02aa415c1068281033905d63178178825f026c2ea8ff90d66374ca1281ad00de01b44d781ae81373fe4097809b03ee418c362822a81373e1c097800d085a073c83285a904963f640ba8fb9036e026c74681d183b64d4c9e84175825e095472690690c4205d47fc800d085a05040e09039061e3a345e481db0ff2447406981d11d9608541549422861f018c020930f2c96047c9664255801a10b45fc881f0ffa21bc0ed8f9b04a9092e7c381cf02ea092c0974255a0b6116c746424b9f0e4194006842d265a0f7c746808b006e2fdc05541cf9f0e05d4097954d1ff1068687e95a082eb04bc8348ff9001a10b40fe81eb0cc63a347ec8bc90c42076c3fd87f921fa44740e880d3239208547659057100241942d493d10382451c81c412fa0d2419c30e8ff9001a10b409790650b9e1a7c60b88c1118a447444a9107034205d472681cf1f72092c7ec91c901a62fb43458ecb012211ac02f93811d19092e04a81e50b8e17240a0906b20b606ec1d3903904ca3ba20e7c0451ba61f7c0318fd901a63b2c87d9521010a506c0838513062505d60d09069001a10b460b88c90ffa231488388c110863fe46e98f9b20b6073c7dc81bd113a4fec83191c904363b2c220844d03ca05d482b41cf9ff2003421687df178a3f640fa8e8d012200b405541a1a0d200342168c1711921ff446290fd118244747c38bf91c9a06847ec80d31d96076c0e78e8c83b700dc88141cf80be4e04af294d2834300342168c17118a43f47c38bf91c9a22e446088430d3e060c0d08fb9036e2c74b58898127f606341ee8e8d00763b2c82d80991dd2017c1c99105253d06867c38bf91c9a3fe41258179225a3a320bcc1e9262104be83390691ff20034216812f040216f474681791c9a02547ec809128323ee45f688370ffa02ac01a80391dd2416c13793c1080e151c8d9808682f33fe41008e8d20d20034216802d03b616f430e87df03ca3ee43f08141178a05e42e9804f0372416c7749039071a16b4133824d20d640941d386df10d104be83390691ff200342168f87034239340978e8d006e073c0edcfd9012202ac3fc911d01a650bc76588012391073e7c3800d1ff241a483381a11c9a04bc7468037085a50640e78ecb011a02ac83187fb081a43f404396b106e2047c44d8ee8839f017c60195e5283e0214043928f0d96551c473822e825f3e1c2d7861d085a374c0978fd9039e3ee42e981db1d96034c409883906e2224cb38864920c61a740fdc40d0066551c04387591701076e02f803320c5073e0fd9062825f374c0f480990a9e04ba0d0cf870b5e41a40d08e8d086206d49ec88171086501c9fd821b1f3e3b2a0d0c5af20d2073c7ec81db1f72472402d81b50ba62f3c0d041db806216bc40088bc839f3fe40f481cf1f7206d40a041cf81323fe40f4800d0282076ca2181bf20720a5414790ce811f1034047417da17a1a520bac8af2955026e22a906280f7021c04280631f7206ec03d408f8d62035a025c069180500360be808f001a012c0028f868097012c831407b984240e2025cff903fa012c02080b7012e3b2c04d95171fb2154c6e986c500f612840e79511094a419471e848720b6500c01f8fb90ba23d1c87740018b52174458e88b5116e210c40c81a100024272025cdd31ff205d402585c320c6073e0fe86c51dba02da0bad0631f0e3fe40fe85530d8a09542528be5061e3934a888551039e41940fe85df0b7e38f483587ab20b614b42438097016e0124774966f25ea05d22efd5110aa207f46e986730cdd073e0fe8dd30ce6073a154c29520ad) (q (ReplayFast.packedGroup 6 0x5094a118fc92032085c75c431795e220f454d41f19d9607c418b836f06da4dacb1e825d1d450c5e0f88ecb0f0e0c5c98041f19d961e1c18b8c3723160dbc1bf830303e24f226c6d0031b1a3b8a795ce392cbe3dea774ca5d2d96297a16cc44f05b13b765798af52d962ba2765cecb2942255c3274ecb85aa3b2a750ce9d0f263a82765d23129420ae4a7f864f032e24fc493834f2d96254a327c16529c6465c27784eb09ca466418b83512b7e0c74b6f80ad0c9d3b1629b92e92ba221ee3708ad8855f1c9c3bd86f7055e4c82394c6b527d24f5ca004725ab7e540a267c2591e56133a115c7290e4a21ea070c71329220b5413c822b01c115ce19985729d5f1a249a34bb7830a05fc5db46f9873e1be4a854e7d8b22165c34984829c4f1f648464e058cfa4d1a111c22311fd37be19d80df2b69378e19d95b49baf13f41c74471817e11c261acc35024935de83a82e11fc534c60c2817f04e534163aa9212942f1f1450b4c358252144c0428013008a30d2671c33304de5172667c69f2019332e0c2858b02fe1674390827288e31a2423842b186aa0ccc93f423f847e0ac2660d36d153d3286ad68abc800306dc0004c4186664eda61ac333298923b6476861898430ccc87c478b8eb242aa060c333018114862d185208c6b1e2c31a4c19866654e2600c33327b50d4e3e0835297ef0ccc8b8453f84c214fa13bc33304ed09e6199827884e70ccc1394271866609c25a2c45b16892fb619994ec97cb060c6eb4bdb89d237ba4d9c39313650b0e161944297a30ccc8924bb7866635da0c7c35b031d09d62168bb684c7098c13a431d863a3b125e7c3332ad12f2613190e29787098ca4f4b4b817e2d2a435c43510d5265e0da8996970723fc549483d869e3cd2111c83d04452deea1181a9021a05823e4c67d0f91238e5c488a9a5de2dd219bc34f15110cce19b826384c622a2183d17923e5098e130833311c60c1c5bd8103246a058c131833b1706238c5e1833304c22f725e1cc7b16f7238c199826114e1238e18e88e316f60c1c1998e0f16ed241e1a78a8e920324045e1890697830d2c1a68a7897072c145ea4b81899a2ac25bdc8e3068214dc18387be96db31ec5564b4789ee503a25cc4b91e2123de0c1931702c120b6383928a8d23040c897869116bd072615f8b9d0bea01e447b882d0391098e2a5826290d321a452848719d0221c480b402f805e598259dcddd1be210d46a848b99cb237ec21a8e6690e310d4803486d836e389a130cb3b04c10ca677096ef1ec50986194826128b621b445c830710e20ccc6218a60967709848d24b1386822cea3ddc7270f75226e29d889a91c70ca443647c98f6e1ee43bd87810e62314a130c33704c11d0629784e90ee5098613083290e821f24471474198f61f4a130c2610a8a059c0a483dd06660a2a0a4c741003e0522471c1670a8a0ca41308337063a1f4c40a92a90e82143c471474182921d04007801d00be092a4ffcabf0f922b020b8c50f02e24b0a4c0caa323e62a42338ce031e2a070c7764261865221b4438878f06b209843e988710ce2059c28694fd25720c74199877b14ca0d041458a6d078a354c530467190e209844ff816706660c1c95c878f0ce22c4c320835913012c4e6718a8093ff09840b38333257229ca4e0c10f29ae2d7c0ac4981845a3c5a472c68915c50a5e14c829691bf14e485f48cb8d52120a44ac49718220cec6674261866609843e78a6684c3059c1308894918b111461a48bd9c063c441f28f14912b22543e488b9866629d2454c3330abd226e29e816a8eb713ec37b853b0eb5225619988710aa60c1c62188d490e30ccc114486d8666299a434c079156921364548c0084c3143c4268261258520e62a281672c6613942b648298a76559a409c54502ce49042b647f780f22b3a3f0ce7d01923aba30ac3dd0c291e860f78bc4845707dc1154791815a04dc9c2429d85360a720d1c6130a221c3c0d14777a0ba392c1f290588eb30e541cb8de28e83006498e470188f6280a358c55128e11a562a7814e8c9f05940a3417582ea17920d7c5bd035e510a325c121261d06be2ed941700de06ba2fcc6b10bf115de32585770c9d1a2e27895ee8cdf20a491b464587ba12a22fcc5d51e7d177e03088de8ba7149c698457b8a4e4a822a3c5112c4a427c4e041af80da06ba250c26f0edd11ae8e2814c886335ec6de827f1b650f7e02093f8877f3ed47eb821120c10e9e88b8c1687471ddc7d540b7812e02dc024936a86f712bc5e84371aa3a042434d435d811a0e8a193c43507450c3e2ea82a485530934377417d8b9205f212ac4cd259d092e9248158849349240b042138bba1a6a107c13f2b3a00920fdc2fd0dda09220e7c3ff07810686022942c831b0444159417d80a613341e04179a8b602f4043417589c21db2003d11d000d0166031804100b104be1ee84a28137173c2e98fb6811f16bc9e988ac80f70f741df4025827e14ba006cff90136009400681f7025d003604d8ff9004a00347c3807b011e3934a018fb9036e4194898840d20c505a602096f0811f3e1c31186ad00e606d43d0835d1f721754400817c80f73e1c831802501363fe4006842d1ba6113c22a845320b63a3403d8fd903b64d4c0c6407b8c461ab40f5821318821e1c4d7866c804b418c04d8ff902f23934a018fb902ea) (ReplayFast.packedGroup 6 0x5a9a05ec16f0a8a0cb49cd80b1014a58bc0018b1b1c4205cc05e819b02e22bdc5458adb03e319041a7867d0e6228520cdc545296e08945728af71516277456d40bd865a05bc0b985450296037c9cd80b1014a58bc0018b1b017a05c40f8819b066e56d4a7d419b86e614f4446864103360d2c8f99181121e1bc443e822315924d3c542437395b22a04562836b869e4d3a0f8c003163607c205ec32d02e615140a580df27360294b178003163652dc05e822503360d2cada836b06e64a4c5a58a8886e753fc56f436ba9fe05aa0b8c4db25e205c2112c3cb09b502f60b98545296e005c05e962f00062c6c1968225138d0afe1a78f3a844b162c0bf81830b3256fc33583730409088e2819573099105be196800302de088c0b2962f1e6e2a7411289c318d22fbc860867d0d42234489492ef0c9e3132112c22302de0894550832d0006059479b8a9d17e619f4b178c6d139a273c07794a109b6040c47382bf01ce1ecc5af8c6e844b088c0b7832d0006059479b8a9d2c5e08941b58641070629e4547867d29824bba1c1d3a70fd60cec33e94c10f910dae63d8a94844b5284493864e8447088c1128af518f605ba112c22302de0cb400181652c5e3cdc63d8af115ae1f945434223844605bc196800302ca58bc79b8c7b099a2a344ab870315de0d3c327873109ee089215fc32d0006059479b962f01de4e9c3f584db2a02239c19d870301ce089426984f7146a28cc690816b272a4acc68c42259c0a4ddc656422382de0cb400184cd02ca31ec79b962f0ef61cc429b81f1044a0d2c8f993771226245427b88d722f62a141118aea83e3059419683510c9e057405d8197129602e40f8419b8e622abc53d8aa7069e066a112c73114f62aac1a7890a844719f48528afc833719044698bae8177000c05d416fa9fe05bc0cd8af3033605bc54d89430c9e088c76e82bf14b1066e0b78bb50336348c54f89532696193c545834f26ee2ac20cdd62f0e0605bc0cd89270c9e29e43f98a8e833758bc0b7819b12ae193c546834f06d5066eb17870302ca05bc5da832d00061df4112838306a201d40cd87f3149d066e15f819b1b263e7427287848efb000c1ac87d1290e3b14010416f82de000c8d594a101e2136c081805f1869135e3208827272d10e67a281e2871309e406d827286fb0df4277816086fb2224124436f8e6a1444b0842d3950e2bc41698a9a862f3e4482681bf1cc90b568c6929485a70afc0cd88ff069e20f426b891084470d3c1a58bfc83e30d3c33e822283233414b35417983763bd2001c2d5062e0cb40b2855100061f1433092a30f51000e18b936b065a0594a4580b10aa2537cb17923103e2000c134824f04ca0b4c3d481fd03220e2403a836f0f4e150c21c817909ca1dac251815908fe508c70d837d1f923e6410889a286fb25844b18c2286df3fe41b7836d16710dbe751836d9fd60b947e442d385a6000c1968165062e522c058855129be4dac1b787c706fa056c9848ee312d64922001c2d30aa648c4a7f8bb5062e4dac132824f04d20cb40b2948b016258bc3c781f105720d643be837d0f5218dc0fe819107120cec03a800314ba0db454f40038e4e21ec8ef8ff91fd63dec0018fc886fb0c5c9b5826504d20cb40b2855129be0df43ce96508efb4dac13481652916154498487ab06de3b8c48c96a68e0714d4299816a86ff2b645758acd00f217d472a40ef865a02c407793cc86d72bec5598af515ba1c9c56a431785aa0c5c0b2962f246207c4a7f836b06fe2dcc59f8b3316b22dac3c085391646230c5b785452cd248bc5b19701169d0dfe1b581f1062e08941698ab324620b4c550923105a60d2c1b68a8c86d707c416994ff05720dac9188b211dd2295a1b5c1f1062e0894169836b246253fc15c837f153e2a645e096ca86ff0d2c1bf836d15150dfe15c836d2d962a121b6c19b06da0dfa1b5d23105a653fc15c8907155507260cd81c8862f0b5419681f124620594b1783170e0615149cd94df02962054a7f94e3014a03ac132836b16d22d5c5b98b7112e22cc429d86410ef6092c9248b5f0e6222045b0436b975615140b2923106d51c0e169831715f60b4ca7f83172c5e226c5da923103e22ac43be857195e633049a59188862f58bc0b29231065a07c418b87030a8a4e6ca6f814b0e4e205405880eb0ae22ccc59f897516b249241258b5f06962c8c79d8b628ae32eac2a281651dc615c42b7843909ca128c0ad815916be0cec03a8a7714811c0e18b81f10e0653fc5b58b6f167e14cc3f98b228e070c5cb1783591a220c5c2f882d329fe48c415c8aa115ea2bbc2998702862f58bc0b2832d03e20ae418b8ecb0a8a4e6ca6f814b102a02c406f94ff01d61c9cb2b8b0102ca2d9c4b4802904964a4c0628b5a9d9753fc18b82d324620ae45268a591d96295a18bc16524620cb40f883170a8a4e6c0a5881501622eac132836b9dc615bc21c84e502b605641b594232be53b8e132816506de0df40ae96a72a420604aab8e1a97572eac91a4317ac5e0b4c1ac887b246258bc16994ff176a226c15c85f10e4e47d418b8a869a231b846884ecb8a6e1cac37b93b086db0dbc1b64eb1a756409a751cc4d03360db2483cea3120e29ea751d6cb156122ce1cd8e3086ff066c1bf436d86da3e9a1bfcfa111665094a118fc51ffe085c758436d9166)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ea4393816502e613dc2f1833b23a20dfa0a0cc7b051605cc27b85330ab222ac43288a10c0201d45338a6122160ae45db8140856343dc2af428b98f629920b2c16302c90a262a8957f29ca42e20b2c165045b298c03a8a67068a05cc27b85330ab222ac43284c682cb0ac40b28a65045305cc27b85330ab2227c894807514ce4e4453a41658562043c0b984f70a66156403a8a670e6e0b3ca6b8a65028322ac432889f2252248453092ef1b3629cc18486090abd01d61ac92ff00e902de27b853309ad01d69188075016e157ca3a8164816f01d4a508141113e44a405b8f4114c105068528172816f08b403ac07502820a243988229174e2e7c1458ba1092a53c40b984f70a6647449a3855f0cea0cc4a4595e5016e42ea145c73102e613dc2998b77069e3aba114c229051301d40b98a9d171242943c08141171a12dc44f912916ea4c341a693cb0e4e1edc5c88b990cea12543e585110c1a147caf286cf0866427a03ac17309ee14cc03a8b890aae227c89488a880eb01d42af873102e613dca7891d080eb08a44bd897d02e613dc29985510662155c44f912911fe4e6c9b580752d4d08a6398817309ee14cc8ce4141845248c40b985330282466c44f912911c623fc8f98b76845348c40b985330282466c44f9129045223fc116d4a114c508a6a508a60828308a4956817309ee14cc7008a630aae228c44b8b9d028108a61ee8229255a08b43e58141010e474c705422da55a29d2114c17309ee14cc427873114e652843f58799174d05ce1448229045a299c0b9828b063a0e0c37b853b06a2037c393837313bd0d46144822d14ce05cc130916c863b0a241168a671c4226444c7855514e908b61448167051208a43bd831d0a8a09841458351045a0c240a680a507ee132486b8a6514e65a8c53188d5227e07c44898a6b110e53f459b8a6c89930c7453a43f78a1a29d2116c35105120c741ac854504c229d486b822d1e190d461e58288863b0a241a894bf12420e0c2a2822904c2059c0a58def06390d461448351079715141308c7486a30a241148a6506820c241e541478666051a144c3f7174a0a245ca91f3122e21941a88a670682131e8ee814085130fdc5d2835114ce131c1448a71020e5a4c5ee44c782c629c223ad4ff044d0fde53894a114ce29c4b4581630bc62e5419d8c7b17ba0dfc15e94ad2d96245c11388650a9655f41a54351a55a29c20b2c35102ca0c749b5428988ea0fdc144855e88eb0b040a043f7ac9229c21e5c229160a0e0a1c5c34708e2146c28c8d5309b249ea1c3c2b114e22994b238a668707089c53483dd02ce0dd6878826101f640cc0a38451098d089e1138bd50a8a09840b3814b01e229ba1b9c5f50281089e113816314dd089e113912117262dfc537837314ce31ec7548bd686e7089ca508a6e844f089c5d143618e061562113ca6f09b648d405c833b255a299c1b98bbd044e2f341ba8361255a299c0b1830906ff46bc2af437590ba218c441917b27d5089e2898163020648d426d8989130e2bfc0618b7f220a04a4348828d0282089ca1191e917250dce9568a67246a0cec26d80b902c626244c393bb115621944058373179a2bfc0619105019e4b541b14373a55a299c9dd889f2252220c26d80b908ea2dfa1b5c0b52bfd0d4e2a49564869703cca53406f80de0a7219bc18326550cbe73281b51f810cb68048ccf20150c9e2b48a0685a734ccaec91591c25089621184648347514c5c241438ef6050a0cdc25b099d05c63bd882e81df14dc3bd89010f2903b6292814c81c3239454440bd8b5a0c9a05dc29f04e5000e0b280028043363c2ae4003804202f419780030f820e1c1a88a5b0716285c389949101c20d4c6988ce30cca195c620858f0b36068a010c003017a0cbc05d855101da03bc0b895490f4e150c3e393270042137c27184e507ee021c3fb8e471cca0704a4581f51c3105c6197855129be28ec51c92312c5e522c9b596a718ee3434058819b06761cc479d8c231a3503be197855129be4e940778a3b1472092c918962f26d648d43f58c771a1a039c19d87311e764e5468d40ed817a154405d8003142e0cbc07681712a921e9c2a193a50f8e524c993802109be138c27283f71dde021ca70837e82e30d64b17817081db02f42a8832f00064c1c07695490f4e150c3e393270042137c27184e507ee021c2f8831703ea522a076c0bd01764c1c0018a1724620b4c52c40bb817a0cbca45936b0006285c2a8822501760cdc058962f2462537c19680ec866f065c0cd40ed92a6154c558894f15b62a7c3c0824b0a6a15ac2b88ae5176a03b49ca432d817a0cbca4580a52c5e136ca8080b90e0631f205dd62f0aa60d6405d80f110f502ee91880bb032e1fac4c589232d4d02ee39384ff2c5e48c4196833701760cec70294ff0e050cde27f883d14ee0d34547432d8e4e13fc91a950106761c0c7024225a8ea193a05ed2310179088e1ba92ee82e31b84685416fab6a2baa05ec00302de2c6c1968545017a58bc9cd80b11c4205c44e589c90aaa2a7a0b8ca9d044605c454994ff15422a544308a98844715140b994b7044a2a5c5509293152902f6001816f163658bc2a2832d273602c405e82231c422914523855515f5088e0b9872b044605c457c8a8d06d62b42111c545296e08945468ae7057e2b720cdc075135a) (ReplayFast.packedGroup 6 0x92e001824a8493000c124470f80063c0237ac0030e711b860018e708db7000c5f2469380061cca348c003193519b60018cfe8ccb000c5ed466380062d7a330c0031845195e00191908c9f000c3de42f180060bc2309c0032491183e00196028c13000c8d045f58006578a2f1c0032a89167e00196a6839b000c0e64111800604422cdc0032725165e00191fa8b23000c8b9458f800644122c4c0030e1d15c60018a488837000c20d456b800643322afc00321511566001859e8053000c0144555a10e3ef40dd9046862f0c5c2aa81c10386391a2aad1d91f0515261ee86128147000c27996df02a2028a28fc5150ee502ce05780b3087d12c66d2920f1ab5120e7a489771e4d10fe001924902b50fb60fa8bc4872f1cdc1ab43958cc201d21a8c32506a10e4e3628208827304e409b835886d31d7c3ea4359887e01d2102c20500e90d463c3944e8647537c03a42bf8a8a09840b3814a845b1cc415f41978a4e4dca00fc00303064c5a00bce251f6206fc7b84003802e000c1c9801f1c46255a00fc0030726388c4dc8943032e007c28f80030726388c1138930816b02d403a4083844e1f5200fc36900060e4c7118952802f1bd4001c01f002e020ca2d800306d20fb44a9401f8106005c2c483690b36000c39081671ec5005e0418017003e08b424b88ca845b007c03a80830b12000c2cb866b016a08b200fc32306b2000c1b487d3010601d400b849709061adc35780170106125c2c48a01264a098400183970962164400f85452d2e059c41c814902962054b5188af03620814132896712350c8e0018323044e27f2191c22706460da451589f88647020c1918351072a28041e4c66300e90d461918351072b089c4f543518106005c2cb83950b221a4c6b543238b1210b4191808306d2005c11383512ac24c921a8c36913f227bc4f3886113e90c8e0418369002e125c241867506460d443e789f913de279c93c838391d60bd21a8c0170106125c2cd83690b12000c390908e86471b6c041c00306d2005c1cb82270646020c1a889fd13f227bc4f586f7070a279c1c183c925c50e0e001822706a227f41b489f913de1bdc04189eb0b36162439085970cd61f6c8c989f486a3065c0418003002e0e4c1cb839507060d4451a8a230a92122c3ac955524d61ae44ad8a128a93000c19183510aaa02e463e80a509a6255a1a8c3510646147e27f9225113e44a420f44d382c60cc220fc347248d0f2633a8bbf06450e0e2cb85910d260c8c1a884ff0aaa000c2ab889f22520e0caee8a4287070da40018227064615541a884ff0aae227c89487db0b12020c2cb866b0b361c841c18391145d0e0e27f8557113e44a41c986f7210a42641c1839114390e0e3a680b9086a31f21a8c08306460da40018a31148e288427b8383147e4e5c1a8889e87070c8c1b48a3109ee000c5238017072e489444f88ab2252202c1c1874d25c602e4507930512e50e0e33a877b06970d1c3db40838a92165c2c48003069619b431b83690706020c1e4851f147d0f262cd83690b12000c39085910c1e089c3ed841f2129020e00183230aaa0f2428f84d3294a020a2aac0030a6614dc51a451f86460da40018d23141e58544b943238a3e0c8c1a5c34b00e90c8e1b48003044e155451d83230b36162439087db0a3e165c33683830c2e4ebc84a45558a3e152600b8543ab1601d228fc3690006089c5168a3b0646166c2c487211436147c3ea8017072642141cd908f092a281228fca1b06d228ec0018323147a089c2cd85890e42165c51b866b0fb6464a269c0030bde020a1e4c00306d20f2451f447589ee0e3a1c3c0a50661000e03a838700ea000c00b85970b22134c23a8167144e147cb2481970d26252c1b483930a8628c451095cd141d150e4ca89348a3f592449844d7868e49b2269d64928ea01d4001819709a60da44a984d713b2258c28cc3472b8e478226bc9430e065a3a269c36913f2274c4f987030fe5133e7e49019042a4002264c3332915131e0b382b088eb005c8c384931cf90fde71b83e520090da663d801706d223644a18c7b044e24c40cb83f708ea255c3bd8537099a1d1c49f892709ee337a23ac957125e205418485451c1e250a1fbc36906e7523c03a436998f60e4c4a58369278a51d4b50893f125e250c852889f22524bbc0cb436998f6089c4a5807512ae0da449889432a7a227c894837286d3255c130850d02ce563c1b482b11272249c05281f1032d0e1e334834b816a0d2a1c1c01707260e5c2a780b5267d0dfe184969a86e70e440cb4351a2520e421a5c54f2c1d0ce6199820686630ccca4042b184c24aaa145c33900e9081e1038074845b005c1c983972d8908a638996b883ff1c0c2ad41ed83da07fc17f4227800601d2104c20900e9068e27f87b12b3505ce967951504f105962a58333297101d603a82270a9605cc2a9816514ce0ccc266834b14ea13fc1c38a63068a4dbc2af91532c8e29920b2c07508e90506199954080eb059403a9121045a05940b985e3067605048d792610abd05060b2837f02ca01d48908c7b02e613dc5c2838f173101d60a083311322263c114810300ea299c14583410f0205940b990a5113e22ac89488650f6e2e140d18d9b15fe2e2c184910505610cc6145807514ce5b440b9431d86663cf2114c28b028208a2145ca650282)) (q (ReplayFast.packedGroup 6 0x31441f43a182ce05921cfcb4b015a092c05c925f180904ce26382bf02ce12740998727073e331c4fd8cd70b3e2254878439f82ce1f0c8f3939f157504ce27d84ab057e131c05280df245e059c24e869d04c21eec6588cbd13ca278429c87c323f2289c2728cb302b2107405c839502da14fc3d48c8102631de4378934325e6493c44583a1073e220c96d923926be04c409983cd0d021fa446486468f771c9c3dd84c7014a0afc06f849d0f86331c4fd853910ce0e6c2cf833b2aa51eee15f80df02ce151424e932f0f7632fcaac8b428f77059c2a2856f09ca056c19d84c7057e029406f849d124e331c0b68c830f76301a493c7270a72219c1cd9552923732f465d95b5196921364268c3f1581242e17082e51fcd213e36182088acf02d41e48462893b242c2858503093a098448d85670a8602d442783c90f8e108c23180512d060f0436789218b061a6a48dc261016a03b4427490b82ce5692483c1b72b552406371924a91d736046c187931af509f6295852911d609f46e4443b9c9a39ac3c98e66861b0e6c21d830c91fb017c00f42538c76094a1c1c383248d23e606282328d0b5b2c34295b4907f03dc07580288cb757b416d45f584760b6a2bfc4210cb617d2119c0eb01ee007a005d11d107e08cc11a800b0afe074a47bc09700d200a2475cde90a5d239e6d4852e91cb13fc3a194a3272d147e39b851e91c71bb43c648d98bca0bc2241c4831e0d23566ac81c31eed230e003881688a7114c47e40fd895e141c07e87328ae3037401440f981f212bc2b88849849601ac399479789e20e5c0ad417189fe05c2192c787064a0c0a382c5a30ba206f42fd463b9d6a032473f44bd8b5a4532243c3b7047a0d5a1bdc65706f511f62f2855888eb09bc12d912e88e72e3ca85414d8666053212fc3331b8d02ce05995e084531e5c38a827282df2fdc0ea811081c3089c55f80e1155e08a43d896a302ce2a743988a8902de2be43c3825f241a2b3423a8ae308e6429c31d4475909253f212fc227157e038455782290f625a8c54e816702de2be44a382bf098e2a241a28731009215141308ad91e760c8c23e416f8452089c55f80e1155e1ec415f8a892d462a741a2873101be059c2a2878f1e8234f4487860129762bac0b78ad91e76219c5718493159905be11487b1057e037c1138abf01c22abcb518a9d068a059c5448f41297605bc57b850d1226221ca7e920d15c611cc566422981c22abc544825f15f252a454e8227157e3aa457b873115f20d1c5578947129225148a98705119608a457586370abe2b6438181ff09ee1734450934719be47dc43e86830a3a1dfc188843710aa0e7c458425f844e2afc544834701c22abc9308af70e8e133454e847515d503861138abf04be12f456c853512762a74af683410f02428c44f91290f6e19d445588652d1e2bdc39b810f0aa6251c54480e106fe2be42a888390efa121c1ec852908ee5974279425f897a2b641138abf06820b744a387b102ce0afc263859f00922a241ab88c3021e056404b825f15ee1c9c4c18f3b15f211f63308ae284bf1ec42638167128e0afc2cf82dd044e0d5c0878159012e01242a28261157e5a8439b850d15f234f42b7830904be11f4014866300d603846e684f288fb12d4b2c847d0e6512f625e87b111a709840b3882e897b154c1138abf068212f457588a9099a2be49308af6897b0ccc1138abf09ee14cc85288a11156180443280b50f8e037c46684bd15121bc41cc837f102a2be2465c3330aa21c4c85c48c39186232c3d8822723762bac28196e711961ec48dd84cd15d5232e46188cb15d63484918968b19a6328c61983091c1d232e2a58bb915f2133457b9231157e342493048c3ac922bac46192850f61230e2a99231115346b426687d88f4f0ccc0064579864a15440b194a70af2522a03ac7a700e907b60f68074845308a403a435386a601d2001c00300e91e163c28074911b586403a4881a6a201d216cc2d900e91c9639280748e731ce403a46358c6a01d2387c70f00e9132e265807490f755bc03a431f863e01d236dc6db00e90cd619a80748d271a4c03a46918d2201d2336c66d00e9213e5aa8074907b4d8c03a48399dee01d2417d58f00e907e60fc807485e30bc403a41dd83ba01d2413cead00e9205696c80748fef563403a47ebaca201d23f2d5f700e90c8619080748fa3275403a47cfabd601d23e5c8f900e914fe29f80748bc7178c03a47c9a9c601d23e3d3b900e91f1687380748abf157c03a46598cb201d20fbc1f700e9064e0c9807483eb07d403a41fd83fa01d2058c0b100e907be0f7807483cb079403a41eb83d601d20f4c1e900e9075e0eb8074815b02b403a46558caa01d2105c20b00e9199e33380748cbb197403a4195832a01d2101c20300e907560ea80748f83361c03a46698cd201d23dec18502fe03c416b82708f63089c3d88af08f671a247aa47b18666058c8928d1d00ea563c685923506763364b248c7b1a4e3494b658983057a329c1aa8a9c8af30974996857886d70dac03a47ab8666052a3d3c5512b751e6679d84d91aa51e4632b8772866f138427784ed1b21001e4218006828b0514297400380060cda3c2c0031b110df6001837c8efb000c9ca472580061c923acc00311ed1d3600189c08e73000c3c8418d80060632399c0032dbd) (q (ReplayFast.packedGroup 6 0x3c40d0417b81e2213209ec3331b46367c295833303960c141728d7901e22a3a049c195044e00bc12c826f04ca0ccc43f83dd02fe14ac27484eb0a4607d40f281f700120c143d78093027a0acc05e8dcb1b8236dc6a68d8105ca09fc6248b25104a06e42068d34827b176c2be944c817b04f46e280bd1a8904f627484eb056604f40bd87930c9202f46a085c71a7519266da8d7d0b8f0b9413f8c5282f7376c05e8d4e827b350c05e8dbe812700bc137852b0a460ccc0fb87af04b20794182800903ea099443f83dd02f604f4049417b89ce137c2088417005e089c031884121b635a209ec4e909be1dcc09e814b017a353c6a08d431a96222c1728743195d052e27484eb0566137c3b98ddb1b7e36d46be8dd90f2609fc3a18c7e827b13a426f87731b8a373c6de8dc91a8a35ec21a874303762d5a049c02f04ca370412c8db71b0209fc27484eb056609bc26f8773070237a43c88b30805f0ccc291802f1b4607d40a7402f844e052c13384eb0126432412d83330a560b14478944500120c146d08d5b1b3e34b41728aa3149e0aec324802e81270ccc2918093000a053a049c3330a46024c47b800881270f74199814b0b8e04f4022825b02fe12d40bd82c5288a2f1c6ad8da51b3e36ac6aa80d5007a0e3417280932cf620cc3f1805711891926005880c827b089c6e28da31b9607d404a85ad1a8a002421a8c130c3e21bc464813d0c9123de478814e8b63089c528414b84ae052c6d6425783ea0b120a5c2c511e200241ee8da5044e356c514886f119216c41998da30a56148c00287af1b561e4c30f8b2f0c8e369c39f869d1b62095c0a548f190fe5412462c0ad005122a62f2944c858b0ccc162489b911610d444acddb0f263712445cd450f26353a05ec0910179221e199814e90ff21fc24c849b02fe14a425984e709d213ac29184df044e02d4233866906661a443e380f104ca09bc12c888b082e1dcc0d08886911713a427585db0c0e221e15987db109a370a43fc5290a46117c0028460909f560463c446f838a11ba3e1c13704f11eee0ad891d0c251ea62ef80808f2337040dd8d8087bf0f7c9fc804504111d6e2cf82be87270e4c101473980820124092470f8d961af410546e7838635d2340c34506c62174431912922f64d2489f46638de221ea2bfd21f2b2e15fa31aca030c4e081229fd59b22ce2ca229dd11b2795140e94288a882eb1cd40ba44f99a621e421b5cb7906610a2e145836a855f14ec15744ab807e568224bc18111ed111632a8634887b06143738558878b0ccc3d4439f81621ce218fd5bf0e1d09d6113831e84c3213c1014133940649d2098c527060903e62a28167057e48bc86b80f9026203c45674131826203e41d0822702660afc917814901e22b220a4c2bf01be56d43ad835b266d04c607c83a102621f0c11382bf098e01242a2816721ae48bc24e8cfd1422339c2cf8727067603ac07882610efa111207cc2bf01e203e41d081310f8615140b390d715f60afc3e184c7093a052457742618f860afc26380490a8a059c86b80ad04c105264aa80a501be167c19d892715b903e61d081310f860afc26380df0a8a059c86b80f909f2052437b91c30c0223c413a95f1199509d606f8de30b3d052607c83a10262089c26382bf02ce09d40a4833b02ba43742cf4275857e03ac2638049014a15140b390d7093a125c409877d04ea287a0a4c149057e03c43e184c70092037c2a2816721ae127413080b9073e34041e2877b249a3092130c1590496043c16d8cca829302b426340f9898e02b415f84c7009215140b390d7245e12740a480f92d2e536c91a849702d60cec68b877b118903e615f84c70a8a059c86b849d15b62bb44a7850321e2167c07c877b092e0cec3918ae524a22a2a0a4c3cb057e131c0b3849d02ca01240b5893d0b3e184c1258727067602e4922891301d6221c331925f15bd04c60b3939f0262151491793e10292553c7054131826210f40b385450ade13940ad93e1057e037c917849d1bc62b140b385450ade13940ad833b09ea4cbc15f80df245e1c9c130844599de3cec60f426184c20e5429f87a90ef21bc4a87926c887b04c40b3849d057e131c024922f273e0ef49ab81670a8a15bc272815b06760afc06f95b502ce15142b784e502b60cec0ac80b927c24cbc24e8ad315ba0f1429f8779249a2a02098c49d057e059c2a2856f09ca056405c93e1265e4e7c06f90d715da111424e922f0a8a059c86b932f087a131c052939f27c215bc272815901722bb425582bf09ea037c34e826119ca28245068ced19fa14e420e839502da14fc3d48131192d10f626380a502ce4e7c2a293e10ade13940ac80b915da13d415f80df04c2226c2228ce519da107421e8805019910f643e8601087a4d0c3c98f3c888b2b6c1cfc8671116220c92f8ae4826715140b390d7026611141cf8ce0888b1f0c8f38ac0873f131c15f854502ce435c09989f70b3e0cec9178cbb093a33143bd839f19aa43c424b8ccd088a303a1cfc54502ce435c24e8133198a14f49178cbb057e131c05280df0d3a219c1cd888f10fe42fc6668497265e5a5c4ff4133857e037c2a2816721ae131c099878f073e12dcada933706760ae4665859e873f0afc2638049245e059c24e83a102d627b42cf833b248e244c443839f1992125c4098097079b) (ReplayFast.packedGroup 6 0xccc818496986663ca24b1c3331c5d0c16199830485ff0ccc17f496186663b024adc3332059255e199906292a70ccc832494b86663ee24a4c3332071251e1998e4c928b13a415a95f4928738a47f047b18cf61ec249fc4250a5d1156199820308aa08121edc18504ed01b61ed84f300da179249ed61f0ab124ee0668803100e44a445287b509aa1572417c333105d24e62d481b722a11f1e19987c6926b134c426491d86662472498c3331f6924be1999060924f0ccc2d796b127b237da48ec88500be300c10449058e42492ca3448f7866621347b648f1806e469a44dc33311363fd2475c3cb01c12356af6849691370ccc46a889a845f089c11748d5844e436c83348a987ba0bba44dc33320bd225607d92ce911b0ccc7f9447d89d211f222ec33308b9222e3c98f9690ff394c21a8e5c84db09b443f451f91aa147a43fce1510fe269c708487f838625fa43ac3e51fc921461ee89049083111cae5413d8082025c09e483d901a4052412ce77086a3daa406d0170d3e40622ccc58b0b3219ac2d347e7ab12244a192d63d03d60c92103c4c70fad02f605e82068fc7357c2ac47df9c3a3d9a38cce4f20da0f9483847098e121c642ac47c186663ce22bac575107d1ebe01b83a68f43340c348447d89ce12cc23e479ba1462b72136ce15038209b228fce4327ba3842168c2d10a3d0d366838c0d069a321a3c8c77d04951d0e0da8e448e7300e42d68435223108d62a782348e170ccc746469194fa0d34551464982220ada312c83d0cd215ea2e3c6250f1916ce0788bec8b4f05fc0c182048afb55ec2974575815e57822afc77d24d512f6385855e829f15140a7445d8aa21eba218c13f0ce6117410743ed8f361e321efd56b06010e76228804d2a2d0e06288962509da4a44134876c864f3e143668f868567034440388a5214509f639385b2837b3e447b981bd1c3109b60dd81c51c19095e2d385a50b4641fa11ac0b508cd08c63ad84c683e70ccc7ec41a186663fe20bdc2cd0297025c39c8125027b017c01440d7857a5b2a05ec62f0da100be398834f25ee4b4a006d6672149002611381f5095e002c429800903ee08bc25785290a46119c0b5800d0d9a2cea006c8251a9100260fb800904b2095a004c00903ea12bc00588530a52148c2338df11ace0c9c6f040098a52148c257800b10a607d4233852b005e1f7c0048333060a0b1413787af017a024406b83df0019035e30f8dc51b6a2254a14400d84de1f7c0048039086a04f469785751b9e003400586f71ba6035c2ed86c92411035e27484df0ee637241f28ce4817b12bc005885301ad00be199802f04ae14a429184af0016214c0fa84670a560794004830504de1ebc05e80d79a8e35146a0888b05ca55c205ec52b03ca0c1400484e909d6003415985290a4612bc005885308ce1ebc05e80d71b8a19246df40d789d213ac1598039086a04f42188c6c817b14ac0f28305095e002c429800d0012148c3d780bd0122226c47581f3005a225409e80d7046236f206bc02d0a460794004800b07ca04f413e8dc71b9a1b2c06b402f84ae14a429184af0016214c0fa84670a560ccc13787af001a0ccc017826f095e002c429852b03ca002418280bd073a0e6c0a5813d1a82222c1728c9e829713a427582b3001636f46d98d7b04fe03c4791413d8122440c3fc87ff223a224cb3d84bd05ca1e4c6dc402f84de01cc06f84e909d60acc257800b10a637146da8ddb1afa36fc0a5879304fe179c2ba887518c900360fa852327dd002e0058333046a00ba005c00b0f1e00bc02984af259e05fc27484eb09be089c0d0800d2202113c3d083c9027a101c1c0826f04b21dcc1368da1056605ea136c4b500c600a4b0095210a460464ac887db1bcd04f6017800d0f42002425792cf02fe12cc348844f03420ccc27384df0832176c3e384e909d60964159813c801b00bc25792cf016a00bc199822700161e3c25792cf0b9214a4274852309be09b4232888d09320e0413787730fb6171c2be800c870300bc1998380834300bc11384af259e14a429183ed0341186e27384e91151171e25984af0e4237d22bec7931be1024e291814c80170ccc005802f095e09bc0494381895e024a005c02f001608d625792cf04ca1f1a005c02f001612bc12c80938f8e4b3a005c02f012612bc967852b044e1f0411a8da11b46367c6d581ef001508d625792cf0a561f0427484df17fe07d40f28dcb1b6e09b400483050ee60e041728cae8127089c2918637005e12bc9678529012607d40d0c88d045d024e113852b0a461ebc257802f259e14a427484df1b6202d41368465111a1dcc24c87da805f14ac43f8333005e09941378259044e024c0d082351b4236946d18d9f2d9215d421a8d3f03be002e004830505ca323459f83110576002c428457581e22b720f9c1f31a6d0686049802f04ca3684295802f04b20ccc13785230f5e05fc259855f04ca068427484eb0566089c2ba860702f515d611384e909be1dcc0bd41a18a5600bc199826f0a461ebc0bf84b30abe139c26f85db034108d604982350b8e002211ac02f04b215f413d8093032a09bc199887f1b5a368c6cf8dab0dbe0b9400282351a7e1f9c048883503a636c46d3861b0ae915f63a1857d00111d0e04985c783de36aa2bec02f04ca0964049813d09ce137ca2181a1882e)))) (q (q (ReplayFast.packedGroup 6 0x2fd407c8a2b192213dc64c800d071e311ca448aa4895b0d5c2568c7b15a112b6171834101f228ac1848c7286af089c00682e301f210ec3ea8cfd0bd2325a17dc22706ad05be0b7823b059e0bec416866d0db505be0b79142801b003432184ad14fd190e17183cb0a6112b600684ad05c6190c31e853111de0382321c167001a0b8c2988a2b095a133456490a5113e44a43a38b82801b190c37c86fb02ce28ac0b184ad099a0dcc564800d01c11bee0b18a7e8df3058c552464385c6059c51581630c861be41a08c7315a11be632182e302ce28ac64c8e0f17e9190e0b186431549194e1c88bf48c870b8c0b1830915a118f607c88ea895b0b8c0b3816308762b3a217c14d03fa3c721bac3cb2d422b3a185c7e725dd0b8e11382e3197a592455a42e3844e0dd451589e513c214dc3bd86530a96153c65a8b471962429444f88a1114644a43008e61112e190c65d92610e4e49e48a286f70df220a489c842f0f2a1d140c782e30c7a173c256830a8c87089c63d8ab481df190c37d80ee8ca7089c32981631569194e11389e3029a1eac024859f0676089c1ba8a2b24c232ec3bd84cd01d632d45a390a526de474444f8c550e4644a4167874d0f6e30143448a2486eb059c417822701f232e41ba96a1197a059c26380a51962194c6024375844e03e465c89e3098e1d6c19d82bf01be01240b38cbb06ea03ac48d882f1962281c03a824a940f02e43be94cd1449194e113822303e232048908c548a6310ec51596490a62429444f91292d16194c63d8cfc8ca752b463d8c628a6310ec5dd8c7b19e510ee3298a2b246a058c19d9261145e10ecb248a07193214c45f04a2f945648d419d926102c6281c39384ff0a6215447028c1e8ca728bc515865309fe157444f91292bba29fa517d6471455194e552843b8ca628bc21d8cfa945f194c505d64901c123be3a38a2b0cc631ec26688ef14fe2b441c784f7159123be63d8a928cc7194c2a896890295194e32996492952198c15e8a928cc7194c51596492952154454984ff068a23bc331913890c7136c57f89d30186163a329c43b0ca63194b458ad08ca728ac7548c1e8297218c32982b914162b3c26d816309a603c4a6c814a90c70d1c60e46539456194c67e8c5906c5194e5158c1d07160d8c51288630ca645ec8518ce494572b2c1138a2f19ee28ac6498cb72c9233e4b458bbb246a317c678833b01ad28be63d8aca94572b2c5158c7b19ed28ae5658227196e0d0416e8bbb1456592467c4a298a5a11720bdd5ed02c6136c26980f102f5268605888c48bd30c2418e443b945217a45659261044e28a42f48a2d15921e3c39f87d506760d1c0b886f10a9603ec63089a1110e13940268b4502c24a6c5ec843a945b1bdc1add26102e313fc29b817106b64cd22f4cbbb246a0cec2f4968b24c228ae6788c9306122c122f4d23506762eec2f48c5f01ae33c2514c3a102930f2c0a48ac8944f03e43e94a25944a33ac1e58ac6944b2894b248ac6944b289c2668cef2c2e48941138a2719de28946478cb3113e44a43a394ad18b9289e1138ced19de28946478cb3144e33a437b81a318ba5a2c5634a2797762b1a512c2271966289c67684ff144a4892513cc7b158d2896455886506fe305225ccf1b09723b6a511c041008a082a510c22705b5287637686e504ed257e2c8876e921b089c58b8b2306122c6205ec65501791e964868c7b1499146e1a3867d06c61e94431851b25b924361138b27121a2ccc4af9649187d257e113895f165a2cc45938f312da5257e1e58a4c921b243459688d3143a2a74595895f0cfa2c524afc90d165a287454e895f248623448948379143f0cec1184a1d921a03e4596490d949a31ec59884ff0e4e2934486923494370d04ae291dc942f05fc0c1828a942b0b5c9ef4a13a082411c21a8e889423149c0a64a0f814a082a506c1370af651423bbce9d1dae0324733433386661dda1c9c333072502f619980bc8b330ccc2cc4575866615d22d3c3330b4d282619995bc8afb0ccc2be432786660c9a312c3330c49053e199814e87bf0ccc1ef470f86661c3a09ac3330269281e199913488770ccc21d4635866618d2098c333026111ae199846a84c30ccc13040b3866602ca191c333064520561998814940b0ccc9ba428986660a221acc33306b10d4e199835281db0ccc07649038666240a440c33311010b6619982d8877f0ccc1df472586661c92500c33320a90e8e19983a293ff0ccc70f469586661a5204dc33301350c7e199831e8cdb0ccc33647cd86661f324fec33317a507e619981f893f70ccc5854999866626624fcc333172d27de1998a24904f0ccc41349f58666569a4f9c3332bc127be1998e868fd70ccc3f5420b8666082a4f5c3332ad51f3e19987ce93cf0ccc78749df866656fa4eec333289d2566199895893b30ccc7e949d58666533a4e9c333294d273e1998e3c83bb0ccc0ee49cd86664e3a101c333040515ae199856a93970ccc6e449c9866640ba4e3c33320b5270e1998e4893830ccc7f849b9866637124d3c3331d91268e199906893230ccc81a420986660822102c3330409263e199901c93170ccc6974989866637424c3c3331ba50c0e199830286030ccc180497f866641724bec333206d25ee1998e8a92ef0ccc7c249758666392a4b9c3331f5525c61998f0c92d7) (ReplayFast.packedGroup 6 0x120c12c81ef094209bc07b80fb018228441ac83c92b960cdc1cb92d724560bc4006860311790cde0a3848304b209bc04980f101f603045f182b106b221a428b8f0b109a4a2c19b82f10e76055c2794869828e03ec07b83c92b96120c12c826f06b221a437782f12bb61b0478e486989c613b4aad44a182620532241c14701ee03c40608be309920d64101809d046601a403590df05ee1fdc13985bf090624040c6884d1e15120e1018be321be0bdc13985bf146e18a41ac85910cae180c2f286a91e3911ae0418f1c8183293419c8203105e03042648b07028e096423590f505622f8c2c68bad0c86120a060cf0b13ce051c07d80f1149a0ce410183c9259e030487a8a488183080c13784a12c1a21a40604a4d828e03dc5f18359013a10fa250c33904061b0435e84a094930cc4426450b8a16021a523c5d1036e4ce2522c79d0c8518d631a86fe94871d3c0414a418a4e1eaa199c4150666003251fc69d045d18d610286350f3a14ba51ec3e500190a2685288a110fa2ec406f828890f715448c5887b0c1d0a261c2839b0de20a22330c55110720c8c3304a3ba4d2003251cc2fb246928de105952d040528d606f8886946707dc2314a3181ee01040a34a2f816a0ce2515c4b50e65289e4e28276944b0b3ca6b43d187a200324cfd2150019231e285800c8f632c3c00646478b561e4c463864689971ec486188ce82fb29646eb8a5e81fb153c05a820b0672027407e860d02fa1f1c4f9823502aa14a4506843881fb02d410583390a8620bc0aa87c701fa132c0be82350af6514431940fd841609bc0aa8339013a031c035800f06b21a64317869b0426160c07e8265141a48ac1e04639879219a4329400b8a9e12bc294800b133e27cc2b48638940f0a643ab8a2093e341140d98fba8483090413b49ed85ba07722cec2ab0b3927a64d08241073d23de12c82fe844f089c47b4935844e24d21a6c22706991e8611387a0840f089c1034691844e1a421b4c22706d12136113884c8cb7089c32d45f5844e17d2434c22710d1121e11384868a07089c2814797844e1e5a1cbc227072d2606113898093cb089c60449e3844e32824f0c22718550bb611382ec93a3089c4f849b7844e316a4b6c227136d24ee1138b409267089c662491b844e27a2477c227198520b61138cc89013089c55c47db844e32123ecc22715751f5e1138cd08fab089c4f647d3844e1f6a3dec22719b91ede1138cd68f67089c6634785844e2ada3adc22715811d461138ac28e9b089c55e4729844e2a4237dc22719151be61138b348d03089c622466d844e2a8a335c227190d198e11389d08ca7089c3e94643844e1f5a307c2270fb1151e1138c10887b089c6054403844e30321c0c22717cd0dc61138a7c86df089c66d4335844e315a177c243060909161228269087a037216dc2ef066a0ea41e4854f0f8e02d4104899b13e618cc0b18371044e0f242e98357109a0b6c47b96bf06dd0dc6306838086df089c1e485d306ae08241e2849d04e60bdc1218b7b0f0a183c1b7826d176a21345a48b6f0d021e9219ac7c700a203ec1e042ef866a0bbc3e343358792190c19a83a9075a153c3e38543016a1194294842508061b3c2a383708807100c30683f312021cca19ac335051607a42e94643879202d410545e984860bfa088c73704760b3c0888d908b8714445ef459d8302550c0888d148abb12bc00588528a83089c3eb87d50d5e15042728dea8a83089c35486b706721f5439496c68a77099ca04453183723e8a256c415001912a63de83db8b1605fc2ce872107b5128e292852d10f111b611386971c4d10ee27e853b08da15721bad20d00190d5e1aa823b06010b8e1138a268453089c24e85411a7907c64ba8e4f05be38ea0b7c5bd0ab105b61138c0e82970ce410185c30cd5052605c824881f302e440480cc801b052c0b68a2b02920f2c552816d14560afc07582e3068205bc0b68a2b079624cc15f800d01f213240248075105e092c5038ac482df05b431e8a2a829703e40a5816d85c6154c21d80f902da05bc567837301c105beb2480f882db03e4b2482270d3a0b8c2a9814901f2003455287810682140c2648ac9014a4d04299830712764a9c549414b86ea28aa0a4c00d01f243dc9e4804906a201d40a581490cc2289434b896d001a1ecc60d414981f2052c00680750fee43dc9e4804906a205220a5c2e302da198a0a4c661094503e60a584a90c7a0f2c1ab800d0562151407c850d0fee2b1449980a502922a4c0f88a7e82931cdc11d82cf04521eac075804906460b3c11d8737134205bc0c681a70ad503e6113800d095203e40a587d3273e0f2c1718149159d12a60068357297612a4515814b05c612b444f91290a6252b40a582e301f22a741c88be88a6300348908356895b429456440f986ae03e417144a986ae14c4171414b86ae0b8c25480f981f210ec477814a8953089c256800d06ae1f5c7ac87f709510d5e2f48357098e0f2c31e8aa5016a2b141118a7e8bd30d5c256c3cb15a10d5e1ab800d05c628ac21d84ad0bd2190c64c8cfb0f0213343e48cf50a6613dc41790a5060e339c44f8c650ea21cdcaf682cf0e9a2892321c2e3087612b42f4835714560c2464a84cd1922429444f91290ca517a61718cfd0612325a256c22706ae1f5c006831c86af0d5c2668357095a)) (q (ReplayFast.packedGroup 6 0x1f2c5df8ab28b972aa433688d30cd60e2c53d453f8a9e14cc05a866b146a430a299c53311a62a9a299c5332d422ac2299c5331256131c0b380b1015a092c05c94cd0cc22aa2299c92b143d14261f2828089a30f24070435f87aa13ca0d1c1a306be2eec1af866b09a23294852923511560cec43291dd167d1346b24835e83470d7c07887c706be19ac2688509193a14fc0d186f717762fea284cc7b06bd134633588f321450d7e335835f0a1214cc55881a32b361bc437b879311422aac43e87d10a9603ec2688aa7110e0e64aba45338a1219ac2668aab11e6429228ec1950756172a284cab30cd60d7c2a8850901c224a4496831110aa140c398834515565b5427b8533214a2ac49a3918911421c4c33b86790a3a1de43bf887d0fca499c4588aa70c6e5a92284c3730cd62ac41a295c723ba293a1afc9271776249c3358b81057a0d141af439f81e646c412d850910a6044c1cf45098a9614249c18e2300fa24be05a807a924f249c19d83431a51249e49382bb057a2cf43358c7b155613dc29991f6924f19ac4938aab0cd60d148b5492782c648d419d916b1bfa20bc0b5466b96da19aa48ec49507a210423a4c22f1c5919ae6548aad2c9232ac6358b390cd6491c48b886523c102262a887270e920d8c378885d225249b43bc845d01120e54307490181e21f1a475c3d3082122d62a5888690db0f4424444878a220f4400640e1941621b441788b501c1055e0ab848713420f6c1ee89dd05f522d64758643116a059491a84d301e212a457f88bd890e268245ac8eb094a3d62453c00d29aa104a424c849005121b60b180e08e230f4424240fd879203f221dc689087515fe248857e8a0f141c38847978f2e1d32429c54b0f550db61b681a08e173a8438546f380121bca0e6c07503990b8e17180828dcb153c49f43ed8dca0fb220ac5230829185e0268852815f02bcb0043dd8e6e2892042c3dd0109129e1ee84a68a2f0f7428b43bb87ba0eea1e0c3dd07810ef61ee83bc88330f7430b400d88320032208c4110019104e209800c87630ec4006448d891a003224ac49500190ffe1ff800c8803100400643a9875200321d6c3ad00190fe61fc800c87eb0fd400643f387e600321f8c3f100191836306800c8c0b181400643af875e00321d5c3ab00190ece1d9800c8c17182c00646078c0e00321fdc3fb0019103e207800c881310240064407880e0032206c40d00190ff61fe800c8817102c0064405880a003203ec07d001901fe03f800c8a0b141400643d587aa00321e9c3d300191446288800c8dc3285c370486990d2398a0dec1bd065f0cbc0e1886c86073c743638670848f14b450183028217042c123474389ce558a00bc0170e86385c0dc8f808e8706cc3a1449f893e003244ec637141d126624c800c8abf3a447288ece87133b3474780c91c9d021e04380f1010e15441c481210f550e260438551110e2c440b94087810e15441fa84050802227413f8f6f008e49a45e58a090e36499c29583890abe28843ab87a88abf011c7b7827f113a100420283f524d22f2c50483890e36499c2c589a52ce65484124429185260a421c4c71b04e6499c295858724aa31041508deb071214b42c588b50abe247445348b5a45a183a456c9f11f19227621992692dd91c4638884f888bf401c7f7901b1dca48a459744158a52157422f42b1882a00341588e329137113cae54869a1120f9483d485388a22f2a3f1d0911cce0f9484047c39d2637e474b8541882a28f2074c10301d21504b4880430ef9124e249800c8f77165c22e479795ea0c2455647198c6e276a2c8c53505e5144e289800c8aeb05fc2de86030a3f164432b87e288df147c2378d591c69150616b90b089372c0c00641ab85ee09da05dc1ab052a02ea241c719095911ae0878d991441105e3898d9887ef263400643e78cd2190a1f1c3f720250f866ff8ed107ca3b521dfc83f110d0cde8218e468563400c1f2900885071574945953713650a0620b800c84ff0f8c93492ce83e7262c4dc83e51395066e24d800c81371e1c321405b81f6221a017c27f005e255c361889b0d6e0ccc15c869d00b60f74497897f0136168c0cd804d016a07d43e0923f0f85066e498897505721f044bd80c9134e055450082811dfe1e944bb8469055a066c429405b92ea24c44bf8705116a22dc4218819113a22b41df81e512ed00be13f86cd0d8a1ae44a9894b1346226c2d185d1128e016c4c4869d05620f9c03b83e103e60c9c1b28a471dfe0a0c01741f383ca07d40f989250e150ac62d189470d3a148475e88b703e620640f481e5124e0c9a13fc6c90d96255a088c20b0b7e28da049c1470126010c07895210221063632b80828223051c078809300860d64b39824a8127024c0a6852317c628441ac814701e2099407b820b0406437c04e82330f760d5c0358a211e3a281c3b4873281831b0432140939e16380c15c814701ee024c0608be309920ac41ac818d066e3bd40dc8483013a0bdc784827f0f4a54dc088846a8907051c101825909410cde0a38069035208cc14f84a0831b051c15c8be309920d640c6806921f608cc2ba8339066e16320c6c14717c6220412c8f0904de0ae470180f709920ac41ac80ed1dea120c13f81b90f4a06348bf85411e39063604e818d0f2e11aa241c9711dea06e44864337828e) (q (ReplayFast.packedGroup 6 0x3d62018c107006a1a747a88f05009a07f47a9861f00620564042805f00c63a9c77c92cb16a1056634e803503fa3d4c0188f511de2358c2028159036a4b2c0e081a91b2a0a6c79741b5806a3bc47ac86b71eaa148445b88192b91056601a8ef11ea216a40838f0500be018c7538ef925965bd2018c1071e0a187c01a8ef11ea21f0470380310386023c0ac842d1eae54543f784c50f5506763648f58806b3c4c0fa81070f82051c12c80350942032a0c8cf511c0e15047a54107820e13240c881071eb21a7410341919e2607940838f1303d63d640bccf5301c239cc77880370f821adc7aa861d02b23d5c3fa842d11761fbc0a341598b5e1e4ca158236820f07a478940e38f0e020a02cc0b9049500d678282e51e4900ce01981b5006a09940bc805901960934098959e80b305e401a8033036a093450240358066016477a81b91e1500ce0bc803502b2380c0838205067216f478995470066038c0308d6103223c72083c1bf000a041c701803502b23584785819d1e2506fe01a85b71c0605640bc8203008a35840df8419062a1524042851500c217620dfc035081a3c4a0acc1bf1c0e06fc0bc803504721aec19c8a23051e3d940ac8080851f00d40bc86bb040a16f451185a70d5e0a3c30687650eaa180ca2685df01090a3e14791af01050a3e01a923b081e143c18a42399eb206fe0bc80350d7a1b1c19c8e0b254a00ca0acc06102b105e60bc8e0300b23bd40dc8f0b02f200d40df81df17c63c4c2fc8f191cde25c40f78f170c3a3c743b386c708320ffc788886b0f1e1e4c3e9826725c106fe70181b5837e06d477641bf80b23bd20bcc4c3006a3c740bc876706ee3c4a0d9c315080d05e6785810780b23bd40d98eec81c700d43b28f1c81ab177cb744059806a01647898d6125ce06ba02cc0350bb63bb402c8f0b037e5074701406f8082041c04040599ac200d42ed9443283a06b4789806f06061daa01ac1791e2a01646148ef5036e3bb41338f1b09863bf414780051cde099412680911db63c2450280d5006a08e442287fd0f4602ac071842d096e10cc25c428f836e3bb42618efd04ce3c6c2d289711e2e187c3c9824d1e12281436f8647062217c437e40599ac205e4147849d052a126c261867100c6500402c932d0125016610580590659130e0ef8092893b0a3c4b8817928365094a11867117c63c6400281df04ce3c5c4078a051e361874323428f82f20a3c126941b0ce105e60bc8f151e16071424e8e0282f33c540bc8f0a893b58fc0228063010202142898d612836041c6ca432d865a1b4c070449b93ee123e17f80ca8827183407043ef8c0e23aa1f5c0a505650ed618a83b507a2010c02082c509e50ed618a83d12a42020424285290bbd0e1e292888685eb0f4417a4149814a02c4056814918f90de61e485d2810f1044043800c80b7152c02d435389321ec2186c8c7093215b217ac07300190b4621087108593178c27940ef87a613ca065c0ef01960f2c33542c7893a03820e3c6c9045d032e07780cb038d03ce07988b483a713f41c2839b0de20fbc2f382d08197032c0bd81a3859a16ca065c0730aa6074c0d184db1776058c05c8c4b070e032a0e3c55301de074c0d182c9061a3144b248c532b360b1c4508bbb0c02312c07882f5038d0d2e366822e861b058cae942c998f603ba163c901189108a62a180e08203040408289a084430384306891c83a72eec3ed90a51146225c27b86632c9205ec63d86810df6278490186f8838f144c64440ef81de2a9c164866b03a62acc3e881c7216d074e0e98ab10e4e0b2433584ff0cda365c8e841d3859219ac11480e106e62acc29b80ef154e150c554847114f503be164866b045203840778ab306e62ac427f9397038f08a4070837315620e54336889f114644a444b81c70de211743bc84d714f5071e33682c9045203841b98ab10cd613fc89c82c1149d03be3368d970ef60b24335866d214622ac43288a10c0221f444f9129034608a4070892d1252498492283791562135426c872d0e5e19d42668aab01de29ec89e8d9b0d062aa41b188731162160442588b71066205c16381c72c9e0c3405c849a838f0b24335866d214622ac43283631016228c43b882b113e20ec21680a9014e456c0e981c7019e06e411041c78452087406481c70bee552c1f542c98c7a08a64958229154e0b242a285331566190415f84c702ce20e407580ad1342092c53d80c513ad0b261148aa705922aa420e866b0a6a156c44f8883173629ea164c66d04522a9c335853505922acc247855a859319ac1a58aab214a229446b889f22520b2433681a3151e29ecaee93191562179c38985111bd50d2e51d82c98cd608a455393bb113e44a42a88a7b06960b24555954b176211cc06f86f1110e117405287188593227c894866d14f60d2c45288d70cd60b241a984272bba146c98c8ab10572179c283434b8cda1de433e834a845319b42a785cb084208a40d18a8f08262acc33480b5046a0e64087853f110e2aac26184af076a1b82209c66d0452104c33593bd091f227c894839114f508a629985cb091e08a2209c5cb0d3a123420985330453059c1144413891a10841e884850a9e19b40d18a8f0cee144439b859b08263d94230459b891a0f44210848512560eb42cd91ed0ef919de335848d07a246a433a8ab10c1e) (ReplayFast.packedGroup 6 0x4ec09b963302c204e43be800b039e08e4101809d2a56369c1f3857c8473223412c945103de032c4858fc6839f082c13792670c85002e075816101ee056c09c877d002e04ec09b9633094a073c19c820b013a51440058438839f0f9c252418191ee09820bac60d092a121a04dc09b0871036e43484ac80af015c21c89fa80af032c21c804b85363ac200bc0f702b604dc09d81810596012c02b8017243e0a5200bc05700960b2c0b0963302b604dc09d80fb03020ad4075828b0196005c147877d0eb223f425380692c460ffc1d59079039e425c7348fc3212605d40f285a30ba240ac7ca82871dfd005e04e842d0af6119c180842101b6096406384a711fa01a4b11824f1f2a005c4d4908280af012c165816102b604dc147813b01f6060414580cb056a02742bf9659018e23f402b80690472066c1898a0d04161c3c35c8fdc8627066c22083c1032a1f3c2dd86b9212637cc83c8f951f86241c93a8287205508e60eb828f08c611942e987cd28a20d5c12782db0b0616ec4af89352095012e16581612c66056c09b813b01f6060414580cb056a075c14780df0cea073c0f2804b08c6487c1cc965911fa132c36785bb05b5012e0ad813701f606040b0963302760a2c06582cb0cea073c15a8313009608e4117404ba46a0584b19815b026e04ec07d8181056a0a3c14580cb05960c4c2c3858303ae012c06d82fd0eb20d5c12e824f0a3a257c39e8517078624d46e1404ba46a0584b19815b026e04ec07d8181056a0a3c14580cb059619d40e781e5013a037c180857b07320cbc248804b2a4206f45a690c314ad0cbe06f83cd09950c4e14580cb0cea073c06f831302ea0c042bd8399078212340cd84ca82eb0a2c06581d7051e036c17e875911fa0d5c121825d049e01a4001817508fa08bc49a852f0336110419b431383ca1c3c11741cf8416021412c85bd0602174c0e7857a8597058414780fb056a02740f582cb20024044189821b1f4e20c441f431383d607bc7bd889b200e12ac0758233102e23f403488431e5638e4a038fa6859706040b082b5051e0f240f5809d079a1a5c80c42b5830205840ad813702760a2c06582b505fd0a2e16e828b130e0b2c15a89fa85170b7414583131fb60b9415a902686273754165c09d08710a2e16e82cb013a0c0c14584388607027406d8759049e01a44a2843885970b7c1708fcd056b09641018209079208ba147c1850306277c06589fb051e0a6e17082df1f990a3e0c2818313be032c75889fa851736ec16f8dd483030a3c0b0828b018603140ad813b026e48d4a9083bf02b604dc91a818102fe04e44ef8209045e032c4fc89190d7e0cba147c16111f20a2e07d815b027604dcb198161246a0a3c14d824f04ba09641458233026601a426f84e91b860ad43b889348517080c10483932b961afca90828a853703ec91a828f02b604dcb19816105960a6c17f80cb13aa0bfc06589fb06321b2c1c98265259e09bca90876f060624d4225952305010c0e81f82e11fa90a6e165816102b60a3c14d869d026e58cc11988fd03ca459402b806906060c6435c86cb037a0c4c1bb835f1cf63a6c74f821b00010dde0de8f911efa3e4c7b98e190e0a0a1c337435fa7c6205c421835f2126425c3f68fc286bf4dec7e0821b27ed0c4e7488f8920f24dec83b4303a0ea422c8148e631f7e3e3c2d78287132e3bfc84685cd078d0b2e0b0815b051e0a6c07d813b026e58cc09c830306020bfc3c4823311fa01a403590010596082cae582f120220c6435e86ab0ca20a02165cfeb032a099413781ef00061b6c16583190c0a259c3b787a5126a4e8a181c0cb060627ec186d00105be3faa181c0cb013a10e48008feb05be261a14dd65902c10a5634b908c851f58cc252822f20210a2e12684ac850b0f4c1f886d6826702740998438849b0c6443442398b7a1c3a0dfc75704e50476515802881df15a421084a7084614a431980ef0f99041608e81050b1d03be2b481530c1e06fc3a780ef0b11081e0cd822e83f31ad423f84a6837f1444096c19b0c1d01fe03f812c822713bc089800c837307a40fa828a836b4754065419d892600c20c8c77d090905e6040800c825b01f40144105820a0d7a047c079011d041e1e9800c81cb00cc77e8ef5124a39ba042c83d0da20382037c4a5006100d627284ef082100c6789822f1e2606747ac8031032200d434e8d630d8605e435b80411eaa0394031930f035206b4042851300de0c4a072cf51006a3bc40188f4b007e041c7828ef92596001c40b91a6806300d4083803101ca04b40a0c20508b6080a072c031020e00d40728205025b071c7ac40e58062039435f8f1281cb00c47b78e07020e00d47788f051e2607f473980c91d4e200477c82851eaa17540fc40319e2600d4083812d041217040188141269a051a018c12d006a041c1048f5100620384072828b08ae0c343218f58825b3d4401880e101ca041c01a8f59025a0a2c22c830d0c8505661ea85df001904b601881fd1ea603847a8869f1eaa3d644d7804d01ca2f2c878850528ae190c1e8808681cb00d477885a90f8217cc2f780e5009a07f47a980b500f60ef42e284b71eae1e4c096913281cb041c01a8ef11e0a082473985c127a2207440880e5085a0742072c0351de200dc03d83bb00a212dc0728ede8063041c01a803104c2))))) (q (q (q (ReplayFast.packedGroup 6 0x5c065804b0306002c27884ef09d6139407b80b2815f1e2c35c837c813f012c005810d0465005e025800b021a08cc16e809f0096060c2cf80d9002e082c12c80a2802f48d400584eb09de043400b804b0306167c16e815d027603641178183015e561409c86b90265036600b800b09de13ac0ae813b2196027c02581830b3e08c427884e501b204e436680e2827318cc2424133911210e2071c00b09ca13ac27784f1002e012c0c182310b3e027c0ae813b219608bc06cc1830416013c399878b06fa439435a83ed0c1e0c3c1328772813f012c0c1859f002e002c08684ef246a18a4b1381eb013e02bcac286a90d821222057c0432dd212543c5409f8016012c314962702ba04ec0c182310b3e027a051c30d0341027e3149627021e036427884ef09d613947a781eb03f6028c321809e81471e7404f404b815e03dc025801700164f0c309817f06b20984117404b802e002c086828f0b3e4f0c41f40238096032a00bc00b021a043c27884ef0136008c099813901460984104828f0d5a1afc0d485e505e2005c2f480ca802f026c09984c70272028c104826100460e5435f815b02ba04ec00584eb0ce6005c08684ef09ca48d416e804b11c603ec07b88410102038a051c15b02ba04e409984c70046026c00b800b09e213bc27584e502fe013c05182470196096402586c309e213941378265145205f2025c04b13f5056e01181390266131c04d80170016043427884ef09ca48d40a880c7029a13244fa854b01960604366839304b2056c4fd4181802202043e088a7077a056c13082090d7e038a0adc25904de09940be804a827308bc0114133813602be09b859f030a126a011c00b021a02bc09b859f00460572057c09b002e002c0869235098e080c02780af094a04cc0a88092826704cc10140af8136080c19c804f0016043491a809302a2096405786c10267020412940af8096068204dc00b021a300c0c1859f00160434087923502ba04ec04d80af0abe060c1df81d50f41038e126828081670754399409f83060684ac28feb2002010c16f809f0e65026e005810d246a02bc059809b0016005c0c182310b3e13bc27280e306321b043638281112a082a071c15d0276060c2cf800b021a18ec1df81d503e2032a059c09b0016005c0c1859f0462043491a84a50c7638cc057c0430101026e117800b021a060c2cf815d0276043c91a86cd01ee0efc04081d50f420e2200bc00b021a043c06c84eb002e06140598151107e1b940fd80ae802f005c3d3800b002e0a3c05981510a9e167c07180af01363fac80082df013f0754065409b8016005c27291a3051e02cc0a8854f0b3e026c07180af09d61b940ea81eb0196027c2bd84a70802157c16f8ebf1d0a032471f40e3851e13ac3098051008656143d380e30097012c24740e3887207ac2bd83008137002c14780b302a2167c0869235013620fc2a7801125d6498c362819b2dd2561204dc00b09ca0a3c05981510b3e043427884ef09d648d402883c90e66027c37280af0336209cb74958503ca1b2c2358272802f002c27884ef09d6139400b815d026e026c09c80e300a21ccc21286e502660de43e7819b01f60f02099c01702ba059c1f3800b09ca13c400b815d026e059c04d80e309d613bc09c80510e661b9405786310416027c2e484a707fe09bc13284f90c1d038e00b815d02ce04dc2a7800b09d6038c37292eb24c61e7406040e3802e057404d813902ce04dc0058613009e082c1e483e68137005c0ae8137013608ba04fc54f001613c427784eb09ca118c2e980510dca0c04399843902fe082204dc54f001613c427784eb09ca1b34361837908c61b94180805108721ccc0bf8260802f002c0a880b30306126a005c161001648d4b59400b802e03ec0ad813b026e58cc0b0923501ee03ac005809b0d9a1adc36186c9013e060c37982330efa01a403580e30606097411d824f186e09b43d2813301fa00320bec6c90ee6020a099c23b0f4a090c26f86510266000c28e80fd82fa292a071c1612c66056c09b813b01f6005c005809b013e08cc37980fd0602038c295818107861d743b4827283031d3c0df40fd8016026c0b0963302b604dc09d80fb002e027c07b823300d601a4379809d03061b2436186cd019610e4b13863309be13a42c2899b001a19249a681f309060b7c5908e1d1add027e36486c30d9a03dc130818102fe096413780cb013e4b3c2e483791206119421283c1077e01ac00685110105027e256848306660b8416f8e291f95026e0b0815b0016005c07d813b026e58cc09c809b01fa098419c818104b2099413786c10d760e5444681951062020c41f809f21c21d020cac0cb072a0ab44b387a5121a0f241a492cf090503f604d80f702c203ac0ad81390efa002c00b813b026e58cc04e823300d203f435486bb0cba0f24314952b08fa15f207ec20b04ca09bca2892670872137c27480830ee61b1c6d3409b81ee05840ad81390016005c07d81372c66026c3188f790466038c3c4806900d603f411c820b04ca09bc0ca8575259e13e420d86570a2217940fc82b084731aa435d869311b1026e19c81810d821aec065888d06f2572c256848305c2250a005c01702b604ec09b963302c2002c117809b148a0ce204dc52b013a026a005c22f0015073e389860e801703ac07b801702b6) (ReplayFast.packedGroup 6 0x1b34096c317015e37b43738d38815f0a74aa1408b895e4d3416240778262005c0bf80770632022c089854b015e04b4026813b0b1619742e2820501f6444413b824109ca0bdc3be8160825b005c10591830b822142089c01702560eec32e820a815f022c0bf8017015e04ec2c2865d03b902be045807702fe005c10583930b821954360807b008e589cac2408b80ee05fc3628113015e152c04585c5115204ec44340af802e04ac09682088117044c0bf86cd0262022c14786b90d8a01dc18c8017095e152c0578209032a01ec0088438832b16141dc962706f902be0bf91b10d9a04c4045828f00ee0c6400b804d01f609e42f5865b015d044e0bf86cd0262022c14780770632005c089804d025604ec2e294bb026e0904057c77d015d044e0bf808b0d9a1b2c36280770262005c0bc83bb0b8a044a0bcc54b0016460a089d63d077a0eec30c800f00a2160c0d6814704ee06f411d87a502c603f2045c17f0d8a01dc00b808b0a9604ac1de83bb0412004402885850b8a06ac0f1408b82fe1b34362813100ee0c6400b81130a5211ec23b8429011610e410484db009a04ac09d83150b06162c2e280bb0496184c09b807104f217ac32d89a0811701dc045817f00ee1b34089852d073a04ac09d83050b8a46c407d84cd0bea3082089c017011604ac09d89ab0b8a273c97282f901f609da045c88700a203ec1de407782fe005c05a844f089a110416c870f0d721b340ca80b5029a221c0aa8113016a221c4548017041210b40bc814f115e10e404581a500ee06a403c81a683533b6476b83a71cd9069e1e2890101921c2c52f41a59bf6386473387af1cd1065605a800b110d05fe09880170c8a05f611782d882f3354469c80c91aad053e74d8ed501923992098c131115217140a7813b809a24ba098d4b30256131a096c3bd07760044a02412b809a02d41de411382320c5207ac41d217e227421b40f3813a4be206cc737010502560708643012902ce070848b107a15a425240958d2e20f2029c4f30a5e22bc059402d892a038200bc02d002e4b3c2e48095002e4b3c01680f50b92014c03d850502fe26d44e28887020204aa04ac17f073e03ca016c01704aa00b2048c131019500b6016801707424b3a016c017259e1724029807b0a0a318438689b504fe15740bf847500b600140fa89a1015a04341ea8733005a012c04180850daa5752025c62b0bba1562016c017259e1724029807b0a0a15740bf8c6108ea016c4d083d5015a1ccc08681f5000a03ec4da87ab0e1a096c4e2827f1dd64f3c016816100e2290c1559609010900b60fa81df02aa125c0f682ad12ce032c42687a513fa243404883491fa1005e46980168033297c18485b0802f014c2e480190b86044c065855d105e13341e087c704ca09bc00b8153072e1dcc1f984f28033240405a81130196006404a81f703ca014c2e489b5110e172402989b50aba05fc132826f04b203ec1e080d90ba6266c372814d08460efc1ea804b02a6055403882c3001a138c3778559034e213409d896b13b21f8401682e51d0503662e4805301f60f041034095816a006402985c901261f443e383c100160554ac2812d04a500663e38901062a1004029808100c2157420285df0032101c1d4942d0226032c2e4817f04ca09bc12c89b501b2174c2329267084606341418227109a0254a9f902281b307dc06c415984ce0aa204ac699012a0cb2089c11300a6172405a89b52c39044e0bc81590226014c2e4855d016a26d419089f328a214bc220815504a505e6089817882b3044c0ac817983ca0c1412c832082b30c5420080530102017c168855d080a101c0ac8179022615742238697065905e61e486d30bba0f1c5174113832a044c05a8378822706542e4817f083605f41e987870a4e014c2ae81a506ea231c1a986530cca181c0ac84f3022605e20d2c1950f0e190c05a85d303ee40420cac17d0f0e149c228819b093210043218321029a002c0aa8181845e56120bec0530b921f441e040ab8b3a510a048c1cb02f900b60e5813b005a0244055817d85fe032c17282e1203d02ae06481a9032a3c7c0aa8eba812300b409d809103f207c2048c98f03960bfc4ad82eb019500b631b81cb014a0824048813b005a05f4065967d019220dc3fe80ab085a06044b0896913de055496789cd04b253ba0c0c091027600b40be967d106e1ff4055883503b2072c31b80a506720c44320879301c2414c366904882fb04ec0be818105c21e4c0df418182fa18dc0e580a50672024409d894903021fe488e942f03e6256c0fc89ff034a0e8a0fcc15512d107ce0648961041a08544b993e51321060601680ab12d619040ae417d8c6e072c0528209012204ec016861f0e7205f44be89c90b5607cc0c080aa83e718dc0e580a506721ffc4498a3f215d07c6064896082fb0b8409d817d037f40f40d4c0c91d8e0554799417d81220b8430f87390c6e072c0528209027616ac0d4864d085a05f409d903b1e5a05540648ec283530b8430f80910e7203240d48ec32076055479641a9812200b446487fd015610b431b81cb014a05f410441958f260b9418886dd2cf90606216817da59e0964a7c415d8d9a03820adc6b1019504ee7238e2d0e921b3472041398c3a1fd2099c9430959038e07d94f481b30f2433487d3202102ce3748f428017)) (q (ReplayFast.packedGroup 6 0x66c0d28053013624043e3800b02a60554060840b07f2019c04a864309e606a419c86670cb2114c13286570dd23fbc2e38355109903060cd818100ce02540cd86428137014c0e8409584de2052029c7c7034a00e4246819b0a9e019c4f9800b02a6055402982350c660bdc04d81e5012a20540778624812b190c04a840d2b09026e04d80390336019c21680c10c863e2c73c8eab1f2616b41ae40538cd2110c0f58052818300e40cd80670181026e01c819b00ce026c060c815039e189204dc1d70f8e00e4246819b0a9e20bc04d815302aa08bc0c3820b0886014e060958508160fe46d8805283af061c0e8c455035300e410341a58072066c1178358829f064c02a40d381e212a201cc901062a00e2047c0fb0a2d00e6417854f00ce023c253842108ce19a406087c7001605542a78067011e129c21084670c6e0384216958503ee07ac0d480d30bce1a3c07e8dfb1c56396401c81db0b6a4eb43fd40fd80f22962069c42d029e075c2f685f303a23a541f28dfa811f019c216869d07921f1c4f980fd0d721b343658901062a002c7ee87e302aa18740a783e1182e230488e80d303ae07940d4808f034a02346fd40fd8f8e03c4248806707921f1c2bd8235067218cc105800b06760d5418a826504de240c0ee8e2d01fa07b415d83710e9a10ec40441ed94f22a6c21d8a9683bb01e407ec0fd0f49075e7ef88751c5507565fb80ca83970f2407141c3802e28ca0dfc1d7019506ae291852908c1062e3b3863881c7038c231414d87921b5209dc6570bae1842098c51107dd038e00b820a81b3153c05a8659044902ee7c78fbf036e4222030c0610206020204fc291144102160e081b71afe3eb43ab85de80ef1814070402385fe008a036c5c1095e44040454067805e059c03b83fd005e15142b783230926127c24c801700ce189c04f808503fa01b204fc14d220212bc3588c38810b1704a95813b095e18d2033c077005e127c070849307fe019c34b880e80cf01dc017849f045d015e89080ca805f019c03b83f107fa000425783af0762470463084cd0e1a2eec02d802f04a202bc51082970096169c1a5828e809702b42a584af0c92036439d831f00ae032a017c00100ee0ff420083f102620ec41d48bbb00b6318438684cd01f647042a583af095e019c1ff8017180205945f680ad014a1ccc309804b0e46038caf6823b0542036415380cb0176027c0b08085094a02e401780cd121a200c894930c81c72fb40569543109a02ec1db89a100e203140aa84a5063e1a7404185cd1f0641344dd8ee6817710e4102822f0d9a25248288fb31faa0844486409f892a1f4c147877d049100ae34e86428003019c098807707fe0fc420083fd002e038c34e819b092a00ac2c185850b1616842e283b30002027c05d81dd0d721b340c540bb84ee09cc34e869b0176062e7c889532a4a42447328365212502ee078800b0d9a281c102820b03aa04dc6b28732813f027c34e818b103a076405d89532a4a4244732831106ca0b7484986b903b902ee3668205041607740be8a0301320bf421f813f11cd027e7c88d730d9a081410581dd02fa026417e820f087d000603b80e300560ecc2e285a10b0a160c34e806702620ffc1f88401002e000405d820b07261ae4366962721f6027c17b800b246a09e42fa873f0bfe22dc40c818b1f260c9c44581aa813f1a7413b809f02aa3bcc73a8f5f0fda3bea05dc01700ee10041f8813100ce038c01585c50766000424a80a50172066c1cc80cd100a201c43e88a503fe2d745a988df16c900062c58583000202b4309824b049204dc05d827682fb081417b81dc8177130403888bc8003160c34e820b0d721b340d48777000206b405d8830800305f473d8e9f1cda0874000417d8fda4dec7e1402b80ee12540cd869d00ce04c41ff8401002e185c5e5820b001e004401586b90d9a031c0a781a9234e208442d8b1d02fa16a42fd85cf212d05f62d185fb0a4217340d68fc281c7005c071817d0949038e033801701c6185c117820a83573e447c988991f2906a67558e19019239e2071c9af00ee0ffc03380e3045e02120d3c2930532002c89740e380ee123403383f1002e038c2e281a70c86154411787ea834f26bc6c5417f85da043c1b3845d0c85038e9a6861702fd01b6071814680cf01b422794f5220201dc03384950b82005c4438551045e28da0bcc6232cb501b603b8067092a113c2e083fd00d9025e7e490151c723dec7d3901911862fe2036c54b095e470437f4067889e01dc20084a50d8a1b040d3889b095e01dc200844f094a1b1436081a711361aac1ff83f107fa005c03680671102024c0aa817880cf005c03b83fd08020fc41ff85c1089e129436286ab0d82069c44d806d0caa025c2a58bbb018e2df400e806707860dec37482f10e760456510884d1fdd01b6ac28f1d022a04dc00e8431143a0bc403685e10d150456ac280ad2b0a3c7409b89591e3a561409b8431143a06a4279873317da133408a8a21052e0a3a0d4c1370caa0e5427884cd0f1a27a42c989df17da0a6436c41a7801e004402680c72b090656384845c827708148808202826301dc1ff8401002e04c409d417f910e1544321413180ee0ffc1f8840107fa005c098801700ee10041ff846f07e20ff40578da91ada070c696413b9c360d2c0de4131845e) (q (ReplayFast.packedGroup 6 0x2a1c8ff82b90196278a095c63d01221d341848c43150d0496001863d01222bcc3a6827518320d0415c80888213022457a408f8c7a023c048cc7b031a03c40b18197024a144c5dd89d30aa2034c0bd8147029a136c3e4812b033607d40f481a5012204240fc83288213136c5dd851313a615440cb8163028e04ac520923502122bfc0ab4109800618f4041824c8123000ca1185510c7a0424128912f01221df418c81a9066604cc18482e516de213c3ef419b80062eec0b1814702561f244e98551024a034c26d863d03360424128912f0efa0c6415881a98b7218520cdcbbb13a6154431e80830335069631e8d1f16ca30c40e48c70833718f48f2896f16c9065e26d816326ca051a0c6c0f11912136c02f89d30aa2058c5208147246a2eec0ab84da829b18f40a6836e8317144c0c3c0f111c105360018bbb0c7a1f5c4779235067603c44e9814d0aa2144c1c187bc829b2eec31e87d7246a0cec081816313a6154434287bc8283000c613413b81e25a4c08081468273068c4b6410586a600b41e8835500ee0a0c1688104826b000c29b85350f65041e001953d0f350416b4c855881c7271c0ae89c081c302e411340d980062572060c511044102d62a8859710f101460908a2080130c5404083d50821000e05a8009018213440708463038608240c1800303b618bc028822912420842028c901001202d406084d108c60eb41d580e103860824001862f03b6060c114899b05b614a410980e28007030426880b5001203840e182090306118c16380030336061c06c87c7133620bc0288529084a091c09a83ab031a041407180830a22041c1a84135801202d406084d101c2070c104899b048e0534163819b1202089c18a81dd09a202d4004842d1c2637e472f8e5d006e04e208dcd1505a5038e18a84050f5103060cd88d30056002451f90108007000c09a8009016a28fc0714003826a000c00480b501b21f1c18280c101c2266c10485bb03f203b40c182db023606ca09ac4d10006062c2db8a3f016a000c09d8141080e04d418a41418282561209dc0b506b2002406c854f0006498c2308695035603b408d814d2b0a0c5420783fb008604ec39940c1816a000c13286948007030451f8002829b02d40a0c009006206e434a40c18182002480840c191a6000c0cd802a8007000c0a0800901de030405a8209048e266a0a0c009016a0382001c1cb0452000a060c0090402070a001c1cb0012000c0608bed1a62097445484d1032d030600181cb018207940d4814100120c120a0c2c70336002400b80e1029a05042248459037e0a1c0d28082835307e40d48211802e002406c8901062a0b6a0d4c0ef001206a20f2c0090b6e16ec0d4c0b508c503062ea800901b21a6a001c54f039606a40e58355082601dc0cd8003041e08545f6924b1a61000e0e58355082601dc163819b00120974041825901de000c2ca80c103ca07a423183a927820b6a060c1cb06aa01dc06082108007000c49e4259801205320d4c077001207440d483c70d36081420a862a839702d451f829b0a9e09640cd80090372204c015901083730554005419b8cd200242a681cb037211945148713084610940e182090f1e10b41b3819b110e09a4119893512d60c4442c88930aee411a1b3c8d30a9a002433481cb037211945148713012a128a0e5c0090cd202d40714009816a0022070c1cb01c105360a680e082771a7409d417f8d3a05fa089c11301c10d9634e936081671a74059435f8d3a1912097c69d025d05d60ba80e086bb1a742524285850a0382037c69d00dd0d5e34e84ca81971a3406543558c1603821a9c91d01c10d4628f80ca82231a7408842898512032a1a6c87b01950b7616e952a86970b7451c434985ba1e5a19cc69d146d052e34e814a85b70b6c07040bd817a038219bc69d08d90bbe17780ca865f0d5c065432785ba10e2192c2dd06990c861c980e0863f0c9406543178d3a1662189c2dd0d210c3e1ef80ca86030c04065430d85ba238a085c10b01950c162b380e086071a7428142ff8af2032a17ec8cb01950bee070844501950be61ca80e085ef0d4406540038006032a178c57301950bb639280ca85d73a9406542e185ba260216fd6a301950b6634e865e835f1a740d7427584ea032a168c6f501c10b2e34e88ce85871a744d742bb85ba589a15ac69d0dfd0ab645780ca85570bc407042a98d3a482a153c7ad01950a963a380ca85470dcc070429b8fee032a14bd68b01950a5692a80ca852758f4065428ba2a6032a143c60901950a0e94080e084ff277c0654273aaaa0382130c69d0b1909764ee80ca84b3460c0654253aafe032a127d1130195091e16e863284871a74a8642418d3a0a8a11dc69d2a2108e6a6c80ca846b1a7490c4233a952032a117d0d90195089e91980ca844b1a7415242158836032a108c56b0195083e3c480ca841b1e1c06542078caa03820fdc6cb01c107e636480e083e71b1c07041f18d8a03820f6c6c301c1078e36080e083b71adc07041d78d6a03820e8c6b301c1073e35580e083531a9c07041a58c0603820cdc2dd03c5061e36780e08303197407040ef8d7e0382060c2430195026e11d80ca812b1a74307405385ba0bea01cc355019500262638008803301e400c400993e6019c3e3809b012a00e40cd864300a600246d840538072) (ReplayFast.packedGroup 6 0x1940988035011e1dcc38382aa806b000c00c8c7b062a104c00d8081008e019401a805f0002133406081ff0082010c16280450a22023c0488d150096284c456855503760704412406580be006463d801b0102010402182c513d628c418a84130a220fe4279815300ca288c0f187750eda0944051830080cb000c02f8001003231ec266831503fe104c288808f02ba1dd202fc0030002006463d801b0102133418a8047018207fc02180450082004c00884130a2213c4276873708220c84079808f02c222fc138401b8006133400c8c7b062a1444000800f00360074086805f02c20cec032802d07b20ed433a87230f7224548bd81fe80cb000c068810d0032017c0b0833b099a31ec151800103fe227c455912910ca019439192450ea2297c48f8aa080cb000c63d801900c60194086800f099a0c542098511054613cc077800904be377c6f3825508662f2c6b88715010a09ac52f40ef8006000426681ff011e043400c8c7b062a144403284f300c6007420980010ee61dd438a81e302ba075c30d80ef04de077c16240ef8f060242068c0030032018c02f8065021a003c2668c7b062a104c28880010e6e37ac16784f30e2a14ec3ba8529179609cc004809102ba1e0a00ccc7b0031009e00085370126029401980ad0162246412580b918f9006600180190546000407a93bb1156202c0138add14be479403c80d11c66019c0f181f31c6210d41f140278006000407a93bb113e44a40778019295a009c3d28a9500f2133408988b31531009e00080f5277622ac43280ef003203f40138a4a81fb14dc4df80790172258c184822681eb000c077800102ea03d4569838b150103d60778001054605d407a8ae707162a3207ac003000214d431e82a302ea041c450887d0826144400c80fd0732095401780f5001a295427784ed09ce046a07ec0ef00020a8c0ba8107113e44a4a5684130a22006414084ef09da139c07e80911a2a0b3c4b340fd80022a5c1c58a7881df0a8c07781751012038c1b840ef800600043c285b105461d4400c8079099a1f641c2839b0226396472989c303c61e4c72b40e3800600041c586890f0a050c3a840918b62292c1c58a54811306f40ae82d28033000c31e82a3000231ec26680190732095401780890a22104c00684ef09da139c68a8091011e0b4ca9e8a5e812300043b9826d0de211cc52b408980060004266870309fa0eec1de85570e2a023c3e24019800600042668703011203bc27e85570096023c04480ef003207d42668c7b0002038c018813704f21bc404840ef882612b2071c00107d60062044c019014a00040fd815d0096022404780e30565023e4558865113e44a463d82a305720b3c077875106e23d04394401998f600640fd815d03e2012c45c8089113e22ac4418865011e038c15c82cf01df340c1b140e3899a31ec000876f25221bc41fb809180f20e1452b408f86e216c4a838079005a2022044d0a30001012e0018c7b054600043c28add1502041c707889f2252012a00cc00318f6006420981f901de398c4ce807914a500660018001099a1c0c63d863d054612b419984fd10d21f0c2ab81ed113e44a4025887f03ba0064152404b80061e1456e8309295a0a9454a402786fe0a92000c0910c7a009c1518af50e9a000454d94ad122e21945438c6714b1000600180910c7a009c1518af515ae1d343bd800115c22a1c1a387988003000c087808902c218f4048804b15d2009c39b8ad70e9a250406180c5150e0d1c047839b01c600041de40e39ff641bc0ae906c800318f40488941004e1cdc087808902c2030c062808f0e9a2a1c1a3804b0002011c07e8e4e811f0f4428881750182011c08e4089800618f4048804b15d2009c1518af50ef6043c39b8ad70e9a250419d8039150e0d243cc8ae101120f442888175018200b42798047096a14a40c8408980720cec29e839b2bda0b3c04481550f921df2044c00310be2c4c37886750f8a0f641de80e280971334013c1090112152c04780270c7a0244579894115ea04ac01c822700161c7ca34810b110e013424b809b05d6012a044c0030c7a02445798ad70e9a2ba40848af51306023c01c800b012218f40848af515e61d34197809b041e098c15c80888213023c119863d01222bcc3a683410265023e31e809115e61d340479391122e21940a68a9a811f000c31e809115361d340478af5068a0be4579802715ae25041a6820d150e1bc41168ae105f63c842809345005a0f440ca8077010d023e31e809115e6278c3a68089a3fe2a1a013c63d01222bcc3a6808f0a0a2ba40848a9b13c61cac044802715e9022631e809115e604244f18a9b09ea1d341a28088821304240cb863d01222bcc0cd8af50c7a02440058887016213940b0874d045e0494a4b419b800604240058197110e13940b0863d01222b5c047850515d214e42718af30e9a1bdcaf68839150e125c15b8e090135065e31e8091011e141457484f515e6149c2a88af5032e000c31e809115ae1d344c1832e832f024431e855115ea1bdc3a68a9b2ada23ec432814d96522a1a084c63d01222bcc084833b0c7a02443a6803902674e4448b886523c22962084c63d01222bcc4f1833b011e141457484f50e9a5b2c08441258c7a0ae44f188d508d1023e31e80910a2e023c27a84e315e61d340928af50256)))) (q (q (ReplayFast.packedGroup 6 0xdc4189838f0b221ca405289eb065d005600085370026001427193992d1e498444f9129000605c4378833b0016340c00e809b144e032a009c003000a13d4271801900022bec3ad8adb0a6e1dec9cb8cdf11562a7c43280130612032c54582b92215004e00c800115f61d6c7078a8a800b000c00c80010c7a00140138703031a2ed400b88a10c02004c06f800b0676005417c855100361f643ad84bf17c21bc414a401b8006000400c82f9008a253c5768adb176223341aa80770de21eea00ac0171146225c31e8019176a179c012802c8027009c0c680150026006a016c7510fb24b1c3ad4025802e22ac432889f225218f400c8bb50002009457d8a8b0ef6383c184838f068e442c3da8a9f05721c8c06540138006009c0c68019000200142f38551110e0294016802f00260acc56d401380060014013818d005a01e403b8355015a0be400b88ab10ca004c00087030bce0064017894f0eb62a2c05a910b03f207cc0a48da7015614c2017c00305f2005c45188970c7a00645da80010e0601148f5872906e21fcc119402d85f200642d8804514b9005600280270026063403980171156202ca90831b002a15449138886802b000c009806102c20cec0c6808100e6009c00b863d00322ed40008703000a179c04180151bce412c2ef884d0e464ddc113401585721d2c017875a802703dc009816314623222009c0f700260054007802d009626840c9831500a9012e02680f700260054007802d000a26840c9805507f6012c07b80191072064c3e28523013e09da026c5511071012e0028355004e006407b802d120a12cc37184f3021e28840c98bc2805b000c0138005003253dca6a92cf0b76134c045801501ee0eec443807707e615445e48a21021e0a440f082772a3a193a013c003000a179c00c8001095e152c5dd816500b64704630949927061bc48748027026a1d6c9cc84ff2591009e00c863d010600040258347202207440569075211a05540559264800b000c00c8001031a00142a5805b23821c7c6309499014a4e0c378807b004e00b4025ca8d06b62a2a016c0030032000407183470096498456d802d15c9012e001800115ba2b9c016c2b3005a0bd2013c019000204d43a8875b177e498427f8371043e0bca002c18d009a0dc40018001031a01343c280190eb61f6401385511072005c44f88830e0600143f99507052a2024378871b070a012a026c003004e154441c818d002e228c43b889f225218f400c8bb500021c0c002804515162bb456d838b068e2b94023829505121c6c025cbcb06a5011e001800100322b6c4a8894d129e0c1cb6e930d153e19d4343868309b21cb4af6877d07b2019c0169221070a0e6c1f480790de2095c92e4045800600042a880171146225c31e8019176a1c0cb47829504661bc44269138804f06340138073008a005c455880b113e44a400c87510eb60dc493c9247043e033a022c01700320094017c8ab1016219444f912915f62a2ca56837f153e03840674027831a006e00b88ab10ca227c89480190036009457d8a8b295a442c1bf8347153e0ae462780ca804b005c44f91290002007452f85191519007620f8a2d1509006e00180190c7a020c00b88a3112e22847308601113e44a45da80010e061d442d887d90eb60dc43bd95af0dee1c9c8e1924710521fcc394827d0e8a063c04d81c51c7d005e001863d00322ed41b08000800b0634001800100320be400b801d0c6e1c0c31e8bb50aae228473080251156219401781f1000a1c8c00d8a5f15f60b048858a8c8037000c00c863705f20004381863d176a155c4508e61004a020c00d40258ea21f643ad877b2c09006e3bd91d10f2a0cec1a386f1001625bc5424017800a13b400c863d05f2020c00b801b062a104200dc0190c7a0be4041800509da005c023804b2021005e00180db001a17044c2805b077500160018001003218f417c80830036001406d8181002e0094007804d00b640441dd800d07a60f440d68089012100960018207003218f417c80830036001406d95cb01b2016c00683d103fa0a12002c01b003218f417c808303e200bc00f800501ee03ac01295850372024a012c137015a21240138954800b006431e82f90106006c0178005003f139c69c8ddd0a1237b2002c00305f2007400c801f000a0f6c05680b10c2600bc0f8863d01061ccc78e804506320f5c23b82ab143a0092022c0b1015a0d4c1e983d508620aac3768570803f000c00c801d05f20f6c01780010e0618f45da8557113e44a40f8801b010602f4ac282c5028e27ac0c0814f078605440aa84f31cb6400418c83d30556007c0f7815905de08fc1a082e0803f080c5e78245003d00be31e802e803b03ec03394688037000c00d801d0a9603ec38f88ed28d1007600d82f9003200740228043179e010402182c514620194279831507f1019600c810f00a1007600d81cf003900d609b89650289007610381810102007401a405f815a1ccc25a89a0806b0204a16847d0bbd006e001801b006a000c00c863d05f2020c00d80ad00120364219806d07ea059439984f302a60a3a025c1fd000600d602d95cb0011006e00c863d05f2020c00080150082011c022804300b60b145e78a21062a043c0828d150176024200cc0030002006463d83150a22104c266801b0102005402381ff00be) (ReplayFast.packedGroup 6 0x7ac8088067200e07bc7bd85a92032173c9968e81006e06846d8801100c63e9c0db88f1102e207440f882110860764437885b27f63ae40f687f102b6044480d831100ba131c112405d874a1bdc2fe401183d606840f78f7b202236c49968069002202740508eb91e3a561402e848b09c213b41e8822507960352034c1eb20220b7403481ed044d01a60f5901905ba09ec2e781ef1ef64cb474080371b62056c088901b046e205c42180691f4e06dc0cf821b00724002034c1eb265a0b746d8815b033601a4a0e958480d34cb43f8800480c707ac8088db100c607b403487f10362056c0cd405d825e0174111406383d64cb4a0d958480bb023499681eb00c63e9c02e8e81203200dc10e8a4680c715942b080b900ce4cb40f781eb0bce36c4ac28e8107f200dc05f81110f3e1e3c87280e11fde048403140e18b52070407088572139018e031829d271a105c51040bfa00e16a49708237103e21bc1d2896f0232010ca16408d81f202340f581f11f4d023604680370cea019c2d4817703d618dc2e881b700ba42745238817103e208410c80bf1086216c91b827b1e3a36c48038daf012240041c688d70fd203fc0828561044a17f41e7952f0e5613ec26e41058226014c23c82ac81f34cb40f58e8081c30b7418840bd820e02f206cd18d02ad02f60ab918d038502260f28fee81030794719406f8446019c1e883f680b30f44111402180b2033200ac06f0042005415e9496802b09ec1a58af304f6005415f406f8042012c037808118760f2c54540818aa20bdc15e808100da0d3454382ff054d02060b382bf098e08c403a80a500920cec07c824a80df0bdc037964915e6059c330822d15c901be15e815c8043012c29a802106760cf413f800b0465008685188ab10ca154cb6a8363057259240cb8bb500422a2a025c04b011201bc04080bd01b201b41a296d501960d3417f829281b30cf4b6a9649019502f607080d92da9020605e8c7b010103661a18140817b01bc0258c7b00aa069410081fa80df022406c809b0aa201bc0774089809602241a28731079602f41b1885d225206a41e580548113012c0828a1b07960222082c3cb036a020205ec2bd0195012e08280bd0146068c0778b87098e5a8402580b900aa02943f381dc834715440d1806f879601ba051c0a3079602ea05ec1050aa608a405e80bb0aa201be0b1886300dd08a60828229045d08ce0a48252845f0304117805507160254012c22700ae06e4062802504a508be117820101a108be852889f225204d402a4229ac92041608280810796036463d80e12c8e0a5a000d613000105fe0bf80008007000c1b280008167000400180b2844b000c1af8000825f0004001812e84470004001835c8443000ca8c406f8002000c037421f80060ef210ac3570001021e00180868427000c45341118002000c08842118002000c19c414b8006052c000420f866e0002104c80d0001081e0008003062d080e472800084030c0c0004173800605ca05bc0b7000107fe11180008043008400041fb80061c0a0fcce05000107d65d7800083e7594c00041f185b200020f6c0030e0106be0d7800083cb28fc00041e38cf600020f0c0030901077e4f2800083bb577400041dba69e00020ebc2cb000107464c98000839f0b0c00041cb9a5600020e4c32b0001071600080030569070e1c88000837f218400041bb932a00020d9d5c3000106b600182a9000106ae001842a835358e400041a5ac5600020cdc001000609820ccc0032a29065e0018b0c832b000c47641938006090c0004191800625620c7c003048200020c6c001000606620c0c003047600020bad4cd000105c6a65800082d708d4000415da89600020acd3a10001055e9218000829f4d64000414d91fe00020a2c8f50001050e98c8000826b4bbc000413396120002095d1950001049611280008237000c3f74113a7ce0002084c5f10001041e33e8000820b000c63640fd8c7e000207bc641000103d6001862d000103ce001893a81df000c56b40e380063432070c0031a2503660018d0e81a3000c0b540cb80062b6a060c003126d02f600189bc8177000c54a40b5800624ca055c0031235028e0018c68813f000c477409b8006286204ac00315a502463508000811f17bc000408b80061eca044c00314a5021600187848103000c56e407b8cfe000203bc6a3000100ae015800080db025400040658d4a0002030c00317d501560018a808097000c00084c705be2e1c05280b906163092023c63705f9011600184df09ca1202017c7dd000100b60008c61099a1c74a9940278a0a51a2012c10b13410076001930a803757b43be401981be378c00540178efa089a00ac0530015004e09b824a800b015c04d8227007206e418740018006001400085131776136c91a81630c7a00c418c8aff01e2274c0a38a410aa2055a000c0030002001427a8019002a2b6c9cb88ab10ca228c43b889f225214d43ad801305f20134545838b068e442c57282b9161a2bb402382331099005600180130aa20be400c80010e4e00543c2853506e21fcc14a82330de22134a3b40158026005417c828b00890056b238000802700545468003002600543a8800115ba14d4b47800509c63aa44238aa10572032a00ac00300261c9c00284f509ca000400a878523a20cec00581610172)) (q (ReplayFast.packedGroup 6 0x422c0f581fd03ee3f8c74c8f8f0c42029c05489792255010e002801901ee14f42ad88a511ae024433a80650bce22ac40588650396154c3c7802b0002008c112822300ba14446c58073019e0acc05c80a50e86122cb2d852d070e0974005804306761ccc1b187350572257a030c02b2021016e00285350291016600290212015015e463800c806f179c03b4023844a016200cc01902c600640b38005006e1d3402b90a2803300dc00c81650fb2008c3a690a500af227c894813506e1008e00c8371000a0afc005833b01be00640b287d9006e1e0409a8799121e20243008867033900665e8803700ae008c03a805b214a227c451912910ee47cc09c801906960014859882300e6039c0e9807e80330f2c036803700ae016c852889f225247cc09c80230aa20f2c00c405b804615441e589d100b601b400cc8630031016e1e589d10275008e00280570796034c01187bd02760002011c037214a227c8948135000a0f2c011854701e2208c0004057800a0f2c01b87d70faa015c41688630aa210f40ff87b680af001429a841d02b10156112899f044500de01b8055235e058c02ac005006e0bdc02a83710e9a14d40d28729004a11c44044055800a00dc1e5837102ce206c87b875b00161c9c19d8f3b03b606744044037806e0f2c3a88371020e015c39882df0e5100de02a82970047015401b80230f7900de0028535006e151c4db8731069e07e45dd84f70f6d00de002853501ee1dec01b838100b6243c48a8e6122f61e5485286f1236210f202dc73118d6491202bc00505aa055a01bc03700090156002875106e200dc3a6405182ce0672025c22302264032006c00d00ce0a0201dc005028a231a011c005066a100c7a0810701b1006611181df0226423200bc2250061001600b8085002e0014b24808a802f012c002c0550032058c0778023000a14dc2ad889f225200ec0e18060800b015402880190f1e00140588137021600ac0f282072022005c111400580a2001202ac167003101460288023061200640b380ef0a6e1efc19f805480a3058c00c403d8056079478e401980a200f40778019247a019c28685450646030426382bf0162092c05c80eb107e1df409e806b012a04bc02a81f3050223442f38142803300f402880ef0f1e032c00c80d105c64e7a00cc019057d014601e83cb01362f44068805101c6015c0bd80a280af48d419d80d7004501461e5809b027500f601e85370046156c44f91292d2a070c02a403d8aa6008c3c7808300760c740188309044a00f402b80ba807b008c0188067063a0c243c785131c46034c19880f104720404056807f024d00ee29b802311e6156a011c02307960212013c78f0055008e0428bbb01a2027c85288a511ae228c43b88971142180427b8537015603cc0428c7b016a451437b8109036612ec8cf80650e8a187401e80fd045500760bc95c101e900063c78001003a020c044401d8046007401d80bd1875008e00e82c1000200ec52c816300620894028401d8f1e020c07b805b0a9603ec0138023003a422a02dc03b06de1f5c0df8001031600ec3a6405181e2040c2898128807700ec028853d27322284730889f225213fc45188970265014629e803b006e00043c7808301ee1bc437b80510de24e64455886504063fbc1b1904f03ee0cec005827880a3009c21e403b806e0004851889f114244a4730803b029e05b201dc53d01ee05b44d6877b039252b43ca8c2d17e21bc4af682270f8a1df201bd0a3114a235c0fa40018f1e000405e801e8003000407b8083004e0ae401b836f055e1f5a01bc00101ee020c01390a3114a235c0488037020e10f201bc0370ef602da01bc6f7020e05b2013c0fb00460644845401f803e0c240a7890910ca0ae48de401f8002007c013824f150d009e00f800117de2a1c00492d323620b5c4888b1f186230ec44b95ae803f00ac29e80f70572156c45588a510ca235c1b1815700ca0cec33a81e50012082400881d480130cec91a8d028003079400f82690012020c000802320210006000801f02d5008e1128067004d00762df818f095e0712000c001001309a415f400184ce007c0008a210cb607940418f1d03ca081c088813f134240446d88223044a03141e890cb044e00dc4f64001803e0024041825104ce09a40b18891003a06f40008513025900767708f5b1de63c9c01d81e7234d002600f826904a20b8c00e800909e2007c0118051144200c41e58147146208941b5807d2932034c0344023859a099c00f801d00120a64011873b0dc60a3c02d81e5031e0a3c0888a231eca0264124405b8e3e526402d854b0ab20654110862f0c520cb200ec01f02460074939850b0a2e102c020c1e520210076091850b06d100260f282070012045c08f812100c60104128801d0bbe01a606e88c4803b148c951400980c6010400f8f650f5209a429184e7095e12cc294818f003a1c8400487ab03ca073c059406384ce01ba00fc71704ce1d7c3b08269003e07940888199057e018a00fc01f0ea61d8c133875f0ec22854034806f83ca0442034c0410f51007e38b8267059e1d7c3b08753142a09a43b1873f0a4635d46f68d5d0076007c00e8ddd00d23c0c16287ab1042192c42d8d85062a24e2034cded1aea06dca0d8d84803f007c0cc82c480c7036c02ec22500dd00de2df80f48023) (q (ReplayFast.packedGroup 6 0x15428880050992221c0dc87430cea5b7448988d70e2645d4048863702fd0016001800f2d421cdc0878011000e007402a84b507ba0294058877d0e8619d400a802f0ab60014452807311ae00dc02e4015800602c408783dd2d421cdc00e8055096a1df42958529006a019c9e2800d15d21c4c0f284b08023000c087800f07ba5a842a8800d0676002c443805b00362a1a003c0030226003cb508223021e0f742a88007001641cc443805b03c5001e001800f2d42006400185510022221c06f810f001e5a8411183dd03c608040eb821500660e640f28131097a001a008c003021e003c00a96a104460f740568013216a00640f181d7005e156c455886500220ae4389817303ca363200cc1e50095005600196a104460554018400f8006003c0b384c705be2e1c46d807501720cec00a8885018e01ac00c85e7003e023c02b401f801a2a2c572878100f100660068781002e2a2c03c8ae4802f0034095804315050056001800f02ce2e1c02880c5039a00344918059129d003e036800f002e0074011822500320794af68f1d02aa00540c2818306d900560018db100ce043c00a958500ee102c1644015800636c40878551015a2684193836d053e005415040198006005c036810f0aa2002c0b0828f110e031411e89a0802f01b4007810f001a088c6f2901112ae005c10781e3005e156c44f803102aa3b4c00c8fe305d20b9c10b804f15050066001855103d207ac44383c50236018a00bc00312ae379c2a8800b02c235dc4cc8326801f000c17b80250072088c18f9010801b5924001c00d0a8a005c001802b02ce0afc26383230062004c1e6812e801b005c0018225003a0034007806500bd003600680178006005c00c8167044a007401f802900f6017a00cc1650032005c00f4019800600f42a282bf098e012405280df002e01144478323005a201c010401780060f2c0b180168007000c08980650032059c0f28f188033079400c40078446001a00cc00304460182001c0270005005620580708013002400c40018002005400c40058566001203cc799000901de438800480df319c00c406983ba0062032c00103a1018e4ce800480bf057c002405983760062027d63b000901368ee8018808b219c002404382ea0012020c171000900ce5d88004805f14d4002402d80022552015c001136100a60008ae680370d1c00c401186c60062007c001185d00360008c3c8007001400e80670006003c0f28871202a066c00d801102960034311901880230494008401b82c6024a006c001020e2a32001c1e5003a124c01680830162081c00783d1000600342898115003600041e8801d0926079401680831b62003c001800d1e3a04fc86580ad040e02c43098161026e019c01c832706da0c34146829f08be2ecc4b3825b0356025a001c01d092600b405280730816000c26d8028800702b40f282070162007424980831b620f44399802b001e4054001877d0412069c0c9819b0e7900b60f28207014a003c00e849300ba01cc01484db02c603a2014c029000900ae0c3800f07a200340398005003a124c0528029856600fa007c1e5003a124c016800f00563a02007c0ad040e007420683d10052003c08680c5049201c40099441008200bc019404187a2007420680c5021a01c424981af005636c2019c2070492081489b8270805302c4103801d07a2124c2f38409005a00cc05c80130052184c124805f049612d489785d9027e432c37581ad02de05f2009c049002500ce0028001019a593c4058c3d11ba050a016c01d08120ffc20685e709260f4405281e5005a000c06280c3006618dc0208fa900c900ce002835910e200cc1054041800a00040528359035a16dc3148211006638e46d89019035e03940aa90a3099e30f2019c0830eaa00cc027811c805b00140f2802d003a0ffc1e88eb3086a00bc75b403f80022bd2016c005014a00741ff840d09260f4405c80c9005a071c45c802f82f206b2016c02b2b09009e00e84930055007601f802f057e0794808802b000a007415f803102aa07947fe8da7017200fc052964f01620314013852d084e00b417882ec805b0074018815503ca3ff444682bb2bd1009e192815a803b00fc0588041004e1c442928043085214b4294886d102600fc1e8801d049207840228bed005a05a4109401d804e1c4429280430f5614a440983d10039010e017803f8082131c01383d1007e1c44294838701da002c00ec15300da0074015403f898e00cc0dc84c9005500ce26388870aa200aa013c02702c600c2017c1370061009e000800503ca0c54040807914be08040268a57043e566200fc00115dd0076288899f0eaa021a003c0591cfd0006000801d02ce001407b81e51e2d000600c801d00021e3c2a28167098e0c8c01880b1031a060499689711ac2019c2b18eed040e00cc77e8309038a3c4401f81890496184c16f81cf102e23a478c80071de900760138001800a03dc000854502ce10bc7af4001800a006401786750002010411180230086007424581e51e3a36c40a8815500aa400439b8d9c803b001400080410446089428880230a5211ec0f28019000a000407b878f202e3ae400e801f015e08747d3402f800a03dc3c781e5202e40640cd8623005d010e00c80050a7a03dc3c785530056156c45281cb11ae019404880432022) (ReplayFast.packedGroup 3 0xc00082bf00160cec0b38075098e5a840028551001a014c17b80130172001c97c80c700d600242f38057025e023c2b68a9f00762b92004c00d002e4d2c0208ae4800f000c0b38075057e131c17b8013041a02c42a8801d0f2212d4a984001800a00340008a87001a2a6c0a6891710ca01bc52c400180060014000800d005e156c44f88a52252235c0038a79020e04d40238090800f0014017855b115621940068007001201345254007805e0692000c003000a00340008a9b14f22a7c017855b113e44a403440058006003c39b810f07ba5a842a88011000e00740128023044a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35961 : (runProg 6 (evenMask 217) (s35961,get4 s35961 0) p35961).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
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
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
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
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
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
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h24 h40 h63 h64 h78 h79 h84 h87 h90 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have good : Claims4 f s35961 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3382,(R (R Z7666 u24 24) u64 64),(R u1 Z3 1)⟩,⟨Z1140,Z4592,Z1140,Z1140⟩,⟨Z1876,(R Z5539 u87 87),Z1876,Z1876⟩,⟨Z2654,(R Z6758 u40 40),Z2654,Z2654⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3677,(R Z7829 u64 64),(R (R Z188 u72 72) u84 84)⟩,⟨Z1365,(R (R Z4971 u12 12) u87 87),Z1365,Z1365⟩,⟨Z2038,Z5708,Z2038,Z2038⟩,⟨(R u63 Z2801 63),(R (R Z6981 u24 24) u64 64),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u107 Z542 107),Z3873,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1515 u77 77),(R (R Z5316 u22 22) u84 84),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u43 Z2250 43),Z5820,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2971 u26 26),(R Z7323 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4336 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1671,(R (R Z5426 u22 22) u87 87),Z1671,Z1671⟩,⟨(R u49 Z2505 49),Z6386,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u63 (R u45 Z3121 45) 63),Z7450,(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3496,Z7693,(R u65 Z28 65)⟩,⟨(R Z1169 u24 24),Z4640,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z1918 109),(R Z5560 u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2694 49),(R Z6800 u40 40),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3759,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1398,(R Z5000 u12 12),Z1398,Z1398⟩,⟨(R Z2097 u72 72),Z5733,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z7036 u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z608,(R (R Z4064 u12 12) u22 22),Z608,Z608⟩,⟨(R u78 Z1553 78),(R (R Z5336 u84 84) u87 87),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R (R u45 Z2312 45) u47 47),Z5858,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z2993,(R Z7344 u16 16),Z2993,Z2993⟩⟩,⟨⟨Z959,(R Z4396 u87 87),Z959,Z959⟩,⟨Z1749,(R Z5457 u22 22),Z1749,Z1749⟩,⟨Z2522,(R Z6454 u24 24),Z2522,Z2522⟩,⟨Z3195,(R Z7504 u24 24),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3557,(R Z7748 u40 40),(R u65 Z62 65)⟩,⟨(R u90 Z1286 90),Z4714,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z1970,(R Z5582 u87 87),Z1970,Z1970⟩,⟨Z2748,(R Z6842 u40 40),Z2748,Z2748⟩⟩,⟨⟨(R Z326 u15 15),Z3810,(R Z326 u15 15),(R Z326 u15 15)⟩,⟨Z1431,(R Z5018 u12 12),Z1431,Z1431⟩,⟨Z2195,Z5762,Z2195,Z2195⟩,⟨Z2880,Z7128,Z2880,Z2880⟩⟩,⟨⟨(R u78 Z713 78),(R Z4102 u12 12),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u63 Z1576 63),(R Z5374 u84 84),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u109 Z2357 109),Z6058,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3054,(R Z7372 u16 16),Z3054,Z3054⟩⟩,⟨⟨Z1004,Z4488,Z1004,Z1004⟩,⟨Z1781,(R Z5478 u22 22),Z1781,Z1781⟩,⟨(R u113 Z2554 113),Z6554,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3303,(R Z7560 u64 64),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,(R Z7784 u40 40),(R u65 Z116 65)⟩,⟨(R u90 Z1345 90),(R (R (R Z4952 u12 12) u22 22) u87 87),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z1991,Z5676,Z1991,Z1991⟩,⟨Z2775,(R Z6872 u40 40),Z2775,Z2775⟩⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),Z3842,(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨Z1468,(R Z5037 u12 12),Z1468,Z1468⟩,⟨(R u107 Z2228 107),Z5786,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2916,(R (R Z7187 u16 16) u64 64),Z2916,Z2916⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z4270 u84 84),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R Z5400 u84 84),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨Z2476,(R (R Z6246 u16 16) u24 24),Z2476,Z2476⟩,⟨Z3093,(R (R Z7396 u16 16) u64 64),Z3093,Z3093⟩⟩,⟨⟨Z1093,Z4553,Z1093,Z1093⟩,⟨Z1847,(R Z5503 u22 22),Z1847,Z1847⟩,⟨(R u113 Z2616 113),(R Z6658 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3320,(R Z7618 u40 40),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3397,(R (R Z7673 u24 24) u40 40),(R u1 Z9 1)⟩,⟨Z1146,Z4609,Z1146,Z1146⟩,⟨Z1880,(R Z5544 u87 87),Z1880,Z1880⟩,⟨Z2665,(R Z6776 u16 16),Z2665,Z2665⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3686,(R (R Z7836 u40 40) u64 64),(R (R Z193 u72 72) u84 84)⟩,⟨Z1383,(R (R Z4975 u12 12) u87 87),Z1383,Z1383⟩,⟨(R Z2047 u111 111),Z5713,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u63 Z2807 63),(R Z6995 u40 40),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z3879,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1523,(R (R Z5320 u22 22) u84 84),Z1523,Z1523⟩,⟨(R u107 Z2272 107),Z5826,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2978,(R (R Z7332 u16 16) u24 24),Z2978,Z2978⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z4348 u22 22),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1675,(R Z5443 u22 22),Z1675,Z1675⟩,⟨(R u113 Z2509 113),Z6406,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 Z3150 109),(R Z7467 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3506,(R (R Z7722 u40 40) u64 64),(R u65 Z34 65)⟩,⟨(R (R Z1249 u84 84) u87 87),Z4664,(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨(R u109 Z1931 109),(R Z5566 u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2714 113),(R Z6812 u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z260 8),Z3763,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1403,(R Z5005 u12 12),Z1403,Z1403⟩,⟨(R Z2101 u72 72),Z5744,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2868,(R (R Z7067 u16 16) u64 64),Z2868,Z2868⟩⟩,⟨⟨Z614,(R Z4077 u12 12),Z614,Z614⟩,⟨(R u90 (R u78 Z1557 78) 90),(R Z5354 u84 84),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u109 Z2322 109),Z5866,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u43 Z3007 43),(R Z7353 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z4406 u87 87),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1768,(R Z5461 u22 22),Z1768,Z1768⟩,⟨(R u49 Z2526 49),(R Z6474 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3206,Z7517,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3581,(R Z7757 u40 40),(R u65 Z66 65)⟩,⟨Z1306,(R (R (R Z4937 u12 12) u22 22) u84 84),Z1306,Z1306⟩,⟨Z1976,Z5655,Z1976,Z1976⟩,⟨(R Z2757 u22 22),Z6849,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u8 Z354 8),Z3816,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R Z1439 u12 12) u26 26),(R Z5023 u12 12),(R (R Z1439 u12 12) u26 26),(R (R Z1439 u12 12) u26 26)⟩,⟨Z2202,Z5768,Z2202,Z2202⟩,⟨Z2884,(R Z7139 u40 40),Z2884,Z2884⟩⟩,⟨⟨(R u78 (R Z719 u77 77) 78),(R Z4107 u12 12),(R u78 (R Z719 u77 77) 78),(R u78 (R Z719 u77 77) 78)⟩,⟨Z1583,(R Z5380 u84 84),Z1583,Z1583⟩,⟨(R u109 Z2361 109),(R Z6078 u40 40),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3075 u64 64),(R (R Z7376 u16 16) u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z1014 u24 24),Z4502,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u43 Z1793 43),(R Z5483 u22 22),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2558 113),Z6582,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3307,(R (R Z7577 u24 24) u64 64),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,(R Z7795 u64 64),(R u65 Z126 65)⟩,⟨(R u90 Z1349 90),(R (R Z4957 u12 12) u22 22),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z1995,Z5682,Z1995,Z1995⟩,⟨Z2780,(R Z6882 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u90 Z488 90),Z3848,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1475,(R Z5042 u12 12),Z1475,Z1475⟩,⟨(R u107 Z2233 107),Z5796,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2930 113),(R Z7264 u64 64),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u79 Z809 79),(R Z4290 u84 84),(R u79 Z809 79),(R u79 Z809 79)⟩,⟨Z1655,(R Z5405 u84 84),Z1655,Z1655⟩,⟨Z2481,(R (R Z6290 u16 16) u64 64),Z2481,Z2481⟩,⟨Z3097,Z7401,Z3097,Z3097⟩⟩,⟨⟨Z1124,Z4557,Z1124,Z1124⟩,⟨(R Z1858 u40 40),(R Z5523 u87 87),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2634,Z6674,Z2634,Z2634⟩,⟨Z3325,(R Z7640 u24 24),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,(R (R (R Z7677 u24 24) u40 40) u64 64),(R u65 Z20 65)⟩,⟨Z1161,Z4614,Z1161,Z1161⟩,⟨Z1884,(R Z5549 u87 87),Z1884,Z1884⟩,⟨(R Z2676 u84 84),Z6783,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u1 Z200 1),Z3713,(R Z7845 u64 64),(R u1 Z200 1)⟩,⟨Z1389,(R Z4992 u12 12),Z1389,Z1389⟩,⟨Z2078,Z5719,Z2078,Z2078⟩,⟨(R Z2834 u127 127),(R Z7015 u64 64),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u107 Z558 107),Z3883,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R Z5324 u22 22) u84 84),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2276 107),Z5833,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2984,(R (R Z7336 u16 16) u24 24),Z2984,Z2984⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4360 u22 22),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5447 u22 22),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2513 113),Z6422,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3163,(R Z7482 u64 64),Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3519,(R Z7735 u40 40),(R u1 Z38 1)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4684,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1953,(R Z5572 u87 87),Z1953,Z1953⟩,⟨(R u113 Z2725 113),(R Z6822 u24 24),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3769,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1409,(R Z5009 u12 12),Z1409,Z1409⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5753,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2872,(R Z7110 u24 24),Z2872,Z2872⟩⟩,⟨⟨(R u45 Z637 45),(R Z4084 u12 12),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u78 Z1561 78),(R Z5360 u84 84),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨Z2329,(R Z6005 u40 40),Z2329,Z2329⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z7357 u16 16),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R Z988 u87 87),(R Z4414 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1772,(R Z5467 u22 22),Z1772,Z1772⟩,⟨(R u49 Z2530 49),(R (R Z6490 u24 24) u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3210,Z7528,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3598,(R Z7767 u64 64),(R u65 Z70 65)⟩,⟨(R u90 Z1337 90),(R (R Z4942 u12 12) u84 84),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z1982,Z5660,Z1982,Z1982⟩,⟨Z2762,(R Z6862 u64 64),Z2762,Z2762⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z3826,(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨Z1449,(R Z5027 u12 12),Z1449,Z1449⟩,⟨Z2206,Z5774,Z2206,Z2206⟩,⟨Z2888,(R Z7157 u64 64),Z2888,Z2888⟩⟩,⟨⟨(R u79 Z755 79),(R Z4111 u12 12),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u79 Z1601 79),(R Z5391 u84 84),(R u79 Z1601 79),(R u79 Z1601 79)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6098 u64 64),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3080,(R (R Z7383 u16 16) u40 40),Z3080,Z3080⟩⟩,⟨⟨(R Z1065 u22 22),Z4514,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u107 Z1815 107),(R Z5491 u22 22),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2579 49),(R Z6597 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3311 u127 127),Z7589,(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨Z139,Z3641,(R Z7803 u40 40),Z139⟩,⟨(R u90 Z1354 90),(R (R Z4961 u12 12) u22 22),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R (R Z2020 u40 40) u47 47),Z5693,(R (R Z2020 u40 40) u47 47),(R (R Z2020 u40 40) u47 47)⟩,⟨Z2784,(R Z6924 u16 16),Z2784,Z2784⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3859,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1490,(R Z5047 u12 12),Z1490,Z1490⟩,⟨(R u107 Z2240 107),Z5802,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2946,(R (R Z7301 u16 16) u40 40),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z816 78),(R Z4302 u84 84),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1659,(R Z5412 u84 84),Z1659,Z1659⟩,⟨(R Z2485 u111 111),(R Z6326 u40 40),(R Z2485 u111 111),(R Z2485 u111 111)⟩,⟨Z3101,Z7408,Z3101,Z3101⟩⟩,⟨⟨Z1131,Z4570,Z1131,Z1131⟩,⟨Z1864,(R Z5529 u87 87),Z1864,Z1864⟩,⟨Z2646,(R Z6698 u64 64),Z2646,Z2646⟩,⟨Z3333,(R Z7653 u24 24),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,(R (R Z7686 u24 24) u64 64),(R u65 Z24 65)⟩,⟨Z1165,Z4630,Z1165,Z1165⟩,⟨Z1888,(R Z5554 u87 87),Z1888,Z1888⟩,⟨(R Z2680 u84 84),(R Z6792 u64 64),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u65 Z226 65),Z3733,(R Z7851 u64 64),(R u65 Z226 65)⟩,⟨Z1393,(R Z4996 u12 12),Z1393,Z1393⟩,⟨Z2086,Z5723,Z2086,Z2086⟩,⟨(R (R Z2838 u87 87) u127 127),(R (R Z7026 u40 40) u64 64),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨Z602,(R (R Z4058 u12 12) u84 84),Z602,Z602⟩,⟨(R u78 Z1548 78),(R (R Z5330 u84 84) u87 87),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2299 45),Z5841,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2989,(R (R Z7340 u16 16) u24 24),Z2989,Z2989⟩⟩,⟨⟨Z936,(R Z4380 u87 87),Z936,Z936⟩,⟨Z1731,(R Z5451 u22 22),Z1731,Z1731⟩,⟨(R u113 Z2517 113),Z6438,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3182 u64 64),(R Z7489 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3525,(R Z7740 u64 64),(R u1 Z42 1)⟩,⟨(R Z1279 u26 26),Z4698,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z1965 u40 40),(R Z5577 u87 87),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2736,(R (R Z6828 u24 24) u64 64),Z2736,Z2736⟩⟩,⟨⟨Z300,Z3795,Z300,Z300⟩,⟨Z1413,(R Z5014 u12 12),Z1413,Z1413⟩,⟨Z2175,Z5757,Z2175,Z2175⟩,⟨Z2876,(R (R Z7117 u24 24) u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u78 Z709 78),(R Z4092 u12 12),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u78 Z1565 78),(R Z5368 u84 84),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u45 Z2334 45),(R Z6026 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u107 Z3041 107),(R (R Z7364 u16 16) u40 40),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z997,Z4476,Z997,Z997⟩,⟨Z1777,(R Z5473 u22 22),Z1777,Z1777⟩,⟨(R u113 Z2550 113),Z6526,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R Z7538 u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3604,(R Z7776 u40 40),(R u1 Z89 1)⟩,⟨(R u90 Z1341 90),(R (R Z4947 u12 12) u84 84),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z1987,Z5668,Z1987,Z1987⟩,⟨Z2770,(R Z6868 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z434 65),Z3830,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1458,(R Z5032 u12 12),Z1458,Z1458⟩,⟨(R u43 Z2222 43),Z5779,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2892,(R Z7171 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u111 111),(R (R Z4254 u22 22) u84 84),(R (R u79 (R Z772 u77 77) 79) u111 111),(R (R u79 (R Z772 u77 77) 79) u111 111)⟩,⟨Z1625,(R Z5395 u84 84),Z1625,Z1625⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6182,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3087,(R (R (R Z7387 u16 16) u40 40) u64 64),Z3087,Z3087⟩⟩,⟨⟨Z1078,Z4536,Z1078,Z1078⟩,⟨(R u107 Z1828 107),(R Z5497 u22 22),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2604 113),Z6634,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R Z3315 u127 127),(R Z7604 u64 64),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3656,(R Z7816 u64 64),(R u8 Z160 8)⟩,⟨(R u90 Z1359 90),(R (R Z4967 u12 12) u87 87),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨Z2025,Z5700,Z2025,Z2025⟩,⟨(R u63 Z2792 63),(R Z6945 u64 64),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u78 Z503 78),Z3863,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1505,(R Z5052 u12 12),Z1505,Z1505⟩,⟨(R u43 Z2244 43),Z5809,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2960,(R (R Z7314 u16 16) u40 40),Z2960,Z2960⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4316 u22 22) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1666,(R (R Z5422 u22 22) u87 87),Z1666,Z1666⟩,⟨(R u49 Z2492 49),(R Z6354 u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3105,(R Z7429 u24 24),Z3105,Z3105⟩⟩,⟨⟨Z1135,Z4580,Z1135,Z1135⟩,⟨Z1870,(R Z5535 u87 87),Z1870,Z1870⟩,⟨Z2650,(R Z6725 u40 40),Z2650,Z2650⟩,⟨Z3372,(R (R Z7659 u24 24) u64 64),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3392,(R (R Z7667 u24 24) u40 40),(R u1 Z4 1)⟩,⟨Z1142,Z4600,Z1142,Z1142⟩,⟨Z1877,(R Z5540 u87 87),Z1877,Z1877⟩,⟨Z2659,(R (R Z6767 u16 16) u24 24),Z2659,Z2659⟩⟩,⟨⟨(R Z189 u72 72),Z3680,(R Z7831 u64 64),(R Z189 u72 72)⟩,⟨Z1368,(R (R Z4972 u12 12) u87 87),Z1368,Z1368⟩,⟨(R Z2043 u111 111),Z5709,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u63 Z2802 63),Z6982,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u107 (R u79 Z545 79) 107),Z3874,(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨(R Z1516 u77 77),(R (R Z5317 u22 22) u84 84),(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u107 Z2269 107),Z5823,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z2972 u26 26),(R Z7324 u16 16),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4338 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1672,(R (R Z5427 u22 22) u87 87),Z1672,Z1672⟩,⟨(R u113 Z2506 113),Z6394,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 Z3137 109),(R Z7452 u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,(R Z7696 u64 64),(R u65 Z29 65)⟩,⟨(R Z1173 u24 24),Z4644,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z1924 109),(R Z5561 u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2708 113),Z6801,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3760,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1399,(R Z5002 u12 12),Z1399,Z1399⟩,⟨(R Z2098 u72 72),Z5739,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z7056 u16 16) u24 24),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z611,(R (R Z4066 u12 12) u87 87),Z611,Z611⟩,⟨Z1554,(R (R Z5338 u84 84) u87 87),Z1554,Z1554⟩,⟨(R u109 Z2314 109),Z5860,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2999,(R Z7345 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z960,(R Z4398 u87 87),Z960,Z960⟩,⟨Z1754,(R Z5458 u22 22),Z1754,Z1754⟩,⟨(R u49 Z2523 49),(R Z6458 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3198,(R (R Z7506 u24 24) u40 40),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3559,(R Z7753 u64 64),(R u65 Z63 65)⟩,⟨(R u90 Z1287 90),Z4716,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z1972,(R Z5584 u87 87),Z1972,Z1972⟩,⟨Z2751,Z6843,Z2751,Z2751⟩⟩,⟨⟨(R u79 Z341 79),Z3811,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1434 u12 12) u26 26),(R Z5019 u12 12),(R (R Z1434 u12 12) u26 26),(R (R Z1434 u12 12) u26 26)⟩,⟨Z2196,Z5763,Z2196,Z2196⟩,⟨Z2881,Z7130,Z2881,Z2881⟩⟩,⟨⟨(R u78 Z714 78),(R Z4104 u12 12),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1577,(R Z5375 u84 84),Z1577,Z1577⟩,⟨(R u109 Z2358 109),Z6062,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3067,(R Z7373 u16 16),Z3067,Z3067⟩⟩,⟨⟨Z1005,Z4496,Z1005,Z1005⟩,⟨Z1782,(R Z5479 u22 22),Z1782,Z1782⟩,⟨(R u113 Z2555 113),(R Z6566 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3304,(R Z7565 u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,(R (R Z7786 u40 40) u64 64),(R u65 Z117 65)⟩,⟨(R u90 Z1346 90),(R (R Z4954 u12 12) u22 22),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z1992,Z5677,Z1992,Z1992⟩,⟨Z2776,(R (R Z6873 u40 40) u64 64),Z2776,Z2776⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3843,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1469,(R Z5038 u12 12),Z1469,Z1469⟩,⟨(R u107 Z2229 107),Z5790,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2921 113),(R (R Z7232 u24 24) u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u79 (R u78 Z804 78) 79),(R Z4272 u84 84),(R u79 (R u78 Z804 78) 79),(R u79 (R u78 Z804 78) 79)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5401 u84 84),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨Z2478,(R (R Z6270 u16 16) u40 40),Z2478,Z2478⟩,⟨Z3094,(R (R Z7397 u16 16) u64 64),Z3094,Z3094⟩⟩,⟨⟨(R Z1094 u87 87),Z4554,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1851,(R Z5506 u22 22),Z1851,Z1851⟩,⟨(R u113 Z2617 113),(R Z6666 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3321,(R (R Z7622 u40 40) u64 64),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3399,(R (R Z7674 u24 24) u40 40),(R u1 Z12 1)⟩,⟨Z1147,Z4610,Z1147,Z1147⟩,⟨Z1881,(R Z5545 u87 87),Z1881,Z1881⟩,⟨Z2666,(R (R Z6778 u16 16) u64 64),Z2666,Z2666⟩⟩,⟨⟨Z194,Z3707,(R (R Z7839 u40 40) u64 64),Z194⟩,⟨Z1385,(R (R Z4976 u12 12) u87 87),Z1385,Z1385⟩,⟨(R Z2048 u111 111),Z5714,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2810,(R Z7003 u40 40),Z2810,Z2810⟩⟩,⟨⟨(R u107 Z554 107),Z3880,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R Z5321 u22 22) u84 84),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2273 107),Z5828,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u90 Z2979 90),(R (R Z7333 u16 16) u24 24),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z4352 u22 22),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1677,(R Z5444 u22 22),Z1677,Z1677⟩,⟨(R u113 Z2510 113),Z6410,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 Z3151 109),(R Z7473 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z35,Z3510,(R Z7731 u64 64),Z35⟩,⟨(R (R (R Z1250 u72 72) u84 84) u87 87),Z4668,(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨Z1939,(R Z5567 u87 87),Z1939,Z1939⟩,⟨(R u113 Z2718 113),(R Z6817 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3764,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1404,(R Z5006 u12 12),Z1404,Z1404⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5745,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2869,(R Z7081 u64 64),Z2869,Z2869⟩⟩,⟨⟨Z615,(R Z4078 u12 12),Z615,Z615⟩,⟨(R u90 Z1558 90),(R Z5355 u84 84),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u109 Z2323 109),Z5978,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u43 Z3009 43),(R Z7354 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z4408 u87 87),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1769,(R Z5462 u22 22),Z1769,Z1769⟩,⟨(R u49 Z2527 49),(R Z6478 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3207,Z7522,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3582,(R (R Z7758 u40 40) u64 64),(R u65 Z67 65)⟩,⟨(R u90 Z1334 90),(R (R (R Z4938 u12 12) u84 84) u87 87),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z1979,Z5657,Z1979,Z1979⟩,⟨(R Z2758 u22 22),(R Z6850 u40 40),(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3817,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u90 Z1440 90),(R Z5024 u12 12),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2203,Z5769,Z2203,Z2203⟩,⟨Z2885,(R Z7144 u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u78 (R Z720 u77 77) 78),(R Z4108 u12 12),(R u78 (R Z720 u77 77) 78),(R u78 (R Z720 u77 77) 78)⟩,⟨(R u63 Z1585 63),(R Z5386 u84 84),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6082,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3077 u64 64),(R (R Z7377 u16 16) u40 40),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z1042,Z4504,Z1042,Z1042⟩,⟨(R u43 Z1801 43),(R Z5486 u22 22),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2574,Z6586,Z2574,Z2574⟩,⟨Z3308,Z7583,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,(R Z7796 u64 64),(R u65 Z127 65)⟩,⟨(R u90 Z1350 90),(R (R Z4958 u12 12) u22 22),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z1996,Z5683,Z1996,Z1996⟩,⟨Z2781,(R Z6883 u64 64),Z2781,Z2781⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3849,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1477,(R Z5043 u12 12),Z1477,Z1477⟩,⟨(R u107 Z2234 107),Z5797,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2934 113),(R Z7286 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u79 Z810 79),(R Z4294 u84 84),(R u79 Z810 79),(R u79 Z810 79)⟩,⟨Z1656,(R Z5406 u84 84),Z1656,Z1656⟩,⟨(R Z2482 u111 111),Z6298,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨Z3098,Z7404,Z3098,Z3098⟩⟩,⟨⟨Z1125,Z4560,Z1125,Z1125⟩,⟨(R Z1859 u40 40),(R Z5524 u87 87),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2639,Z6682,Z2639,Z2639⟩,⟨Z3326,(R (R Z7642 u24 24) u64 64),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3418,(R Z7678 u24 24),(R u65 Z21 65)⟩,⟨Z1162,Z4616,Z1162,Z1162⟩,⟨Z1885,(R Z5551 u87 87),Z1885,Z1885⟩,⟨(R Z2677 u84 84),(R Z6787 u40 40),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u1 Z206 1),Z3716,(R Z7847 u64 64),(R u1 Z206 1)⟩,⟨Z1390,(R Z4993 u12 12),Z1390,Z1390⟩,⟨Z2080,Z5720,Z2080,Z2080⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z7016 u40 40),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨Z596,Z3884,Z596,Z596⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R Z5325 u22 22) u84 84),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2277 107),Z5835,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u90 Z2985 90),(R (R (R Z7337 u16 16) u24 24) u40 40),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u90 Z926 90),(R Z4362 u22 22),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5448 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2514 113),(R Z6426 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3176,(R Z7485 u64 64),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,Z7737,(R u1 Z39 1)⟩,⟨(R Z1275 u26 26),Z4686,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z1960,(R Z5573 u87 87),Z1960,Z1960⟩,⟨(R u113 Z2726 113),(R (R Z6823 u24 24) u40 40),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3773,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1410,(R Z5010 u12 12),Z1410,Z1410⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5754,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2873,(R Z7111 u24 24),Z2873,Z2873⟩⟩,⟨⟨(R u45 Z638 45),(R Z4086 u12 12),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R Z5361 u84 84),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u45 Z2330 45),(R Z6006 u40 40),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3028 107),(R Z7360 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z991,(R Z4416 u87 87),Z991,Z991⟩,⟨Z1773,(R Z5468 u22 22),Z1773,Z1773⟩,⟨(R u49 Z2531 49),Z6498,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),(R Z7530 u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3599,(R Z7768 u64 64),(R u65 Z71 65)⟩,⟨(R u90 Z1338 90),(R (R Z4944 u12 12) u84 84),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z1983,Z5661,Z1983,Z1983⟩,⟨Z2763,(R Z6863 u40 40),Z2763,Z2763⟩⟩,⟨⟨Z406,Z3827,Z406,Z406⟩,⟨(R u90 Z1451 90),(R Z5029 u12 12),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2212 43),Z5775,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2889,(R (R Z7162 u40 40) u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u79 Z756 79),(R Z4112 u12 12),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u79 Z1604 79),(R Z5392 u84 84),(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨Z2435,Z6118,Z2435,Z2435⟩,⟨Z3082,(R (R Z7384 u16 16) u40 40),Z3082,Z3082⟩⟩,⟨⟨(R Z1067 u22 22),Z4516,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u107 Z1818 107),(R Z5492 u22 22),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2588 49),(R Z6598 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R Z3312 u127 127),Z7593,(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨Z141,Z3642,(R Z7805 u40 40),Z141⟩,⟨(R u90 Z1355 90),(R (R Z4962 u12 12) u22 22),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R (R Z2021 u40 40) u47 47),Z5694,(R (R Z2021 u40 40) u47 47),(R (R Z2021 u40 40) u47 47)⟩,⟨Z2786,(R (R Z6926 u16 16) u40 40),Z2786,Z2786⟩⟩,⟨⟨(R u78 Z498 78),Z3860,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1492,(R Z5048 u12 12),Z1492,Z1492⟩,⟨(R (R u107 Z2241 107) u111 111),Z5804,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z2947,(R (R Z7306 u16 16) u64 64),Z2947,Z2947⟩⟩,⟨⟨(R u78 Z819 78),(R Z4304 u84 84),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1660,(R Z5415 u84 84),Z1660,Z1660⟩,⟨(R Z2486 u111 111),Z6330,(R Z2486 u111 111),(R Z2486 u111 111)⟩,⟨Z3102,(R Z7410 u64 64),Z3102,Z3102⟩⟩,⟨⟨Z1132,Z4572,Z1132,Z1132⟩,⟨Z1866,(R Z5530 u87 87),Z1866,Z1866⟩,⟨Z2647,(R Z6706 u64 64),Z2647,Z2647⟩,⟨Z3337,(R (R Z7654 u24 24) u40 40),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R (R Z7687 u24 24) u64 64),(R u65 Z25 65)⟩,⟨Z1166,Z4632,Z1166,Z1166⟩,⟨Z1889,(R Z5555 u87 87),Z1889,Z1889⟩,⟨Z2681,(R Z6794 u24 24),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z227 65),Z3735,(R Z7852 u64 64),(R u65 Z227 65)⟩,⟨Z1394,(R Z4997 u12 12),Z1394,Z1394⟩,⟨Z2087,Z5726,Z2087,Z2087⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z7030 u64 64),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z603,(R (R Z4060 u12 12) u84 84),Z603,Z603⟩,⟨(R u90 Z1550 90),(R (R Z5331 u84 84) u87 87),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u45 Z2300 45),Z5844,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u90 Z2990 90),(R (R Z7341 u16 16) u24 24),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z941,(R Z4384 u87 87),Z941,Z941⟩,⟨Z1742,(R Z5452 u22 22),Z1742,Z1742⟩,⟨(R u113 Z2518 113),Z6442,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3185,(R Z7501 u24 24),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3536,Z7741,(R u1 Z43 1)⟩,⟨(R u90 Z1281 90),Z4700,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z1966 u40 40),(R Z5578 u87 87),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2737,(R Z6833 u40 40),Z2737,Z2737⟩⟩,⟨⟨(R u8 Z306 8),Z3797,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1418,(R Z5015 u12 12),Z1418,Z1418⟩,⟨Z2176,Z5758,Z2176,Z2176⟩,⟨Z2877,Z7118,Z2877,Z2877⟩⟩,⟨⟨(R u78 Z710 78),(R Z4096 u12 12),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1572,(R Z5369 u84 84),Z1572,Z1572⟩,⟨(R u45 Z2335 45),Z6046,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3045 107),(R Z7367 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z998,Z4480,Z998,Z998⟩,⟨Z1778,(R Z5474 u22 22),Z1778,Z1778⟩,⟨(R u113 Z2551 113),(R Z6530 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u63 (R Z3237 u47 47) 63),(R Z7552 u40 40),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R Z7781 u64 64),(R u1 Z91 1)⟩,⟨(R u90 Z1342 90),(R (R Z4948 u12 12) u84 84),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z1988,Z5670,Z1988,Z1988⟩,⟨Z2772,(R Z6869 u40 40),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z440 65),Z3831,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1464 u84 84),(R Z5033 u12 12),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u43 Z2223 43),Z5780,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2893,(R (R Z7176 u16 16) u24 24),Z2893,Z2893⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u111 111),(R (R Z4256 u22 22) u84 84),(R (R u79 (R Z773 u77 77) 79) u111 111),(R (R u79 (R Z773 u77 77) 79) u111 111)⟩,⟨Z1626,(R Z5397 u84 84),Z1626,Z1626⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R Z6186 u24 24),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64)⟩,⟨Z3089,(R (R Z7391 u16 16) u64 64),Z3089,Z3089⟩⟩,⟨⟨(R Z1089 u87 87),Z4540,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u107 Z1830 107),(R Z5499 u22 22),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2605 113),Z6646,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3316,(R Z7611 u64 64),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3668,(R (R Z7822 u40 40) u64 64),(R Z165 u12 12)⟩,⟨Z1360,(R (R Z4968 u12 12) u87 87),Z1360,Z1360⟩,⟨Z2026,Z5702,Z2026,Z2026⟩,⟨(R u63 Z2795 63),(R Z6958 u64 64),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3864,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1507,(R Z5054 u12 12),Z1507,Z1507⟩,⟨(R u43 Z2245 43),Z5812,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2963,(R (R Z7319 u16 16) u64 64),Z2963,Z2963⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4326 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1668,(R (R Z5423 u22 22) u87 87),Z1668,Z1668⟩,⟨(R u49 Z2495 49),Z6366,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u63 (R u45 Z3108 45) 63),(R (R Z7433 u24 24) u64 64),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨Z1136,Z4582,Z1136,Z1136⟩,⟨Z1873,(R Z5536 u87 87),Z1873,Z1873⟩,⟨Z2651,(R Z6730 u64 64),Z2651,Z2651⟩,⟨Z3375,(R Z7660 u24 24),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3393,(R Z7669 u24 24),(R u1 Z5 1)⟩,⟨Z1143,Z4604,Z1143,Z1143⟩,⟨Z1878,(R Z5542 u87 87),Z1878,Z1878⟩,⟨Z2660,(R Z6771 u16 16),Z2660,Z2660⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3682,(R Z7832 u64 64),(R (R Z190 u72 72) u84 84)⟩,⟨Z1369,(R (R Z4973 u12 12) u87 87),Z1369,Z1369⟩,⟨(R Z2044 u111 111),Z5711,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u63 Z2804 63),(R Z6991 u64 64),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u107 Z547 107),Z3875,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1517 u77 77),(R (R Z5318 u22 22) u84 84),(R Z1517 u77 77),(R Z1517 u77 77)⟩,⟨(R u107 Z2270 107),Z5824,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2973,(R (R Z7326 u16 16) u40 40),Z2973,Z2973⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4344 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1673,(R (R Z5428 u22 22) u87 87),Z1673,Z1673⟩,⟨(R u113 Z2507 113),(R Z6398 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 Z3139 109),(R Z7455 u40 40),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3500,(R Z7704 u64 64),(R u65 Z30 65)⟩,⟨Z1242,Z4652,Z1242,Z1242⟩,⟨(R u109 Z1925 109),(R Z5563 u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2712 113),Z6803,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z247,Z3761,Z247,Z247⟩,⟨Z1400,(R Z5003 u12 12),Z1400,Z1400⟩,⟨(R Z2099 u72 72),Z5741,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z7060 u16 16),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z612,(R (R Z4068 u12 12) u87 87),Z612,Z612⟩,⟨(R u78 Z1555 78),(R Z5352 u84 84),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u109 Z2315 109),Z5863,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3002 43),(R (R Z7347 u16 16) u40 40),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z962,(R Z4400 u87 87),Z962,Z962⟩,⟨Z1755,(R Z5459 u22 22),Z1755,Z1755⟩,⟨(R u49 Z2524 49),(R Z6466 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3199,(R Z7507 u24 24),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3560,(R Z7754 u40 40),(R u65 Z64 65)⟩,⟨(R u90 Z1290 90),Z4722,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z1973,Z5653,Z1973,Z1973⟩,⟨Z2755,Z6845,Z2755,Z2755⟩⟩,⟨⟨(R u79 Z344 79),Z3813,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1435 u26 26),(R Z5021 u12 12),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2198,Z5765,Z2198,Z2198⟩,⟨Z2882,Z7134,Z2882,Z2882⟩⟩,⟨⟨(R u78 Z715 78),(R Z4105 u12 12),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u63 Z1579 63),(R Z5377 u84 84),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6066,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3073 u64 64),(R Z7374 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z1009,Z4498,Z1009,Z1009⟩,⟨(R u43 Z1789 43),(R Z5481 u22 22),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),Z6574,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3305,(R Z7570 u24 24),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,(R Z7790 u64 64),(R u65 Z118 65)⟩,⟨(R u90 Z1347 90),(R (R Z4955 u12 12) u22 22),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z1993,Z5678,Z1993,Z1993⟩,⟨Z2778,(R Z6877 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),Z3845,(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨Z1471,(R Z5039 u12 12),Z1471,Z1471⟩,⟨(R u107 Z2230 107),Z5793,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2924 113),(R (R Z7237 u24 24) u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u79 (R u78 Z806 78) 79),(R Z4276 u84 84),(R u79 (R u78 Z806 78) 79),(R u79 (R u78 Z806 78) 79)⟩,⟨Z1652,(R Z5403 u84 84),Z1652,Z1652⟩,⟨Z2479,(R Z6274 u16 16),Z2479,Z2479⟩,⟨Z3095,(R Z7399 u24 24),Z3095,Z3095⟩⟩,⟨⟨Z1122,Z4555,Z1122,Z1122⟩,⟨Z1853,(R Z5521 u87 87),Z1853,Z1853⟩,⟨Z2626,(R (R Z6669 u40 40) u64 64),Z2626,Z2626⟩,⟨Z3322,(R Z7626 u64 64),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3412,(R (R Z7675 u24 24) u40 40),(R u1 Z18 1)⟩,⟨Z1159,Z4611,Z1159,Z1159⟩,⟨Z1882,(R Z5546 u87 87),Z1882,Z1882⟩,⟨Z2671,Z6779,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z195 1),Z3708,(R (R Z7841 u40 40) u64 64),(R u1 Z195 1)⟩,⟨Z1387,(R (R Z4977 u12 12) u87 87),Z1387,Z1387⟩,⟨Z2076,Z5715,Z2076,Z2076⟩,⟨Z2816,(R Z7008 u64 64),Z2816,Z2816⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z3881,(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨(R (R Z1541 u22 22) u26 26),(R (R Z5322 u22 22) u84 84),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u107 Z2274 107),Z5829,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u90 Z2982 90),(R (R Z7334 u16 16) u24 24),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z906 u22 22),(R Z4356 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5445 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),Z6414,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3153 u127 127),(R Z7474 u40 40),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3512,Z7733,(R u1 Z36 1)⟩,⟨(R (R Z1251 u72 72) u87 87),Z4676,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z1943,(R Z5569 u87 87),Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R Z6819 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3765,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1407,(R Z5007 u12 12),Z1407,Z1407⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5748,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2870,Z7092,Z2870,Z2870⟩⟩,⟨⟨Z616,(R Z4079 u12 12),Z616,Z616⟩,⟨(R u78 Z1559 78),(R Z5358 u84 84),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2325 109),(R Z5982 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R Z7355 u16 16),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z4410 u87 87),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1770,(R Z5464 u22 22),Z1770,Z1770⟩,⟨(R u49 Z2528 49),(R Z6486 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3208,(R Z7525 u40 40),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3585,(R Z7762 u64 64),(R u65 Z68 65)⟩,⟨(R u90 Z1335 90),(R (R Z4940 u12 12) u84 84),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z1980,Z5658,Z1980,Z1980⟩,⟨(R Z2759 u22 22),(R Z6855 u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),Z3818,(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨(R u90 Z1442 90),(R Z5025 u12 12),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2204,Z5771,Z2204,Z2204⟩,⟨Z2886,(R Z7146 u40 40),Z2886,Z2886⟩⟩,⟨⟨(R u78 (R Z721 u77 77) 78),(R Z4109 u12 12),(R u78 (R Z721 u77 77) 78),(R u78 (R Z721 u77 77) 78)⟩,⟨(R u63 Z1587 63),(R Z5387 u84 84),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u109 Z2363 109),Z6086,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3078 u64 64),(R Z7380 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z1063 u22 22),Z4506,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u43 Z1802 43),(R Z5488 u22 22),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2575,Z6590,Z2575,Z2575⟩,⟨Z3309,(R Z7587 u64 64),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,(R Z7797 u40 40),(R u65 Z128 65)⟩,⟨(R u90 Z1351 90),(R (R Z4959 u12 12) u22 22),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R (R Z2017 u40 40) u47 47),Z5685,(R (R Z2017 u40 40) u47 47),(R (R Z2017 u40 40) u47 47)⟩,⟨Z2782,(R Z6900 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R u78 Z492 78),Z3854,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1487,(R Z5044 u12 12),Z1487,Z1487⟩,⟨(R u107 Z2238 107),Z5799,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2937 113),(R (R Z7295 u16 16) u24 24),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u79 Z813 79),(R Z4296 u84 84),(R u79 Z813 79),(R u79 Z813 79)⟩,⟨Z1657,(R Z5408 u84 84),Z1657,Z1657⟩,⟨(R Z2483 u111 111),(R Z6302 u24 24),(R Z2483 u111 111),(R Z2483 u111 111)⟩,⟨Z3099,(R Z7405 u40 40),Z3099,Z3099⟩⟩,⟨⟨Z1127,Z4566,Z1127,Z1127⟩,⟨(R Z1862 u40 40),(R Z5526 u87 87),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2640,(R Z6686 u64 64),Z2640,Z2640⟩,⟨Z3327,(R Z7647 u24 24),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3447,(R (R Z7681 u24 24) u64 64),(R u65 Z22 65)⟩,⟨Z1163,Z4626,Z1163,Z1163⟩,⟨Z1886,(R Z5552 u87 87),Z1886,Z1886⟩,⟨(R Z2678 u84 84),Z6788,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u1 Z213 1),Z3719,(R Z7848 u64 64),(R u1 Z213 1)⟩,⟨Z1391,(R Z4994 u12 12),Z1391,Z1391⟩,⟨Z2081,Z5721,Z2081,Z2081⟩,⟨(R Z2836 u87 87),(R Z7021 u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z597,Z3885,Z597,Z597⟩,⟨(R u90 Z1546 90),(R (R Z5328 u84 84) u87 87),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u107 Z2278 107),Z5839,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u90 Z2987 90),(R (R Z7338 u16 16) u24 24),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u90 Z927 90),(R Z4364 u22 22),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5449 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2515 113),Z6430,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3179 u64 64),(R Z7487 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3522,Z7738,(R u1 Z40 1)⟩,⟨(R Z1276 u26 26),Z4688,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z1962,(R Z5574 u87 87),Z1962,Z1962⟩,⟨Z2731,(R Z6824 u24 24),Z2731,Z2731⟩⟩,⟨⟨(R u78 Z293 78),Z3793,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1411,(R Z5012 u12 12),Z1411,Z1411⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5755,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2874,(R (R Z7112 u24 24) u40 40),Z2874,Z2874⟩⟩,⟨⟨(R (R Z639 u14 14) u15 15),(R Z4088 u12 12),(R (R Z639 u14 14) u15 15),(R (R Z639 u14 14) u15 15)⟩,⟨(R u90 Z1563 90),(R Z5363 u84 84),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u45 Z2331 45),Z6014,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3033 107),(R (R Z7361 u16 16) u64 64),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z992,Z4472,Z992,Z992⟩,⟨Z1774,(R Z5470 u22 22),Z1774,Z1774⟩,⟨(R u49 Z2532 49),Z6506,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),(R Z7533 u40 40),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3601,(R Z7770 u40 40),Z87⟩,⟨(R u90 Z1339 90),(R (R Z4945 u12 12) u84 84),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z1985,Z5663,Z1985,Z1985⟩,⟨Z2764,Z6864,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z414 1),Z3828,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1452 90),(R Z5030 u12 12),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2213 43),Z5776,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2890,(R Z7166 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u79 Z758 79),(R Z4114 u12 12),(R u79 Z758 79),(R u79 Z758 79)⟩,⟨(R u79 Z1610 79),(R Z5393 u84 84),(R u79 Z1610 79),(R u79 Z1610 79)⟩,⟨(R (R (R Z2456 u40 40) u47 47) u64 64),(R Z6122 u24 24),(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64)⟩,⟨Z3083,(R (R Z7385 u16 16) u40 40),Z3083,Z3083⟩⟩,⟨⟨Z1076,Z4524,Z1076,Z1076⟩,⟨(R u107 Z1819 107),(R Z5494 u22 22),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2602 113),(R Z6626 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R Z3313 u127 127),(R Z7596 u64 64),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3653,(R (R Z7807 u40 40) u64 64),(R u8 Z148 8)⟩,⟨(R u90 Z1356 90),(R (R Z4963 u12 12) u22 22),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R Z2022 u47 47),Z5698,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2787,(R (R Z6931 u16 16) u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u90 Z501 90),Z3861,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1496,(R Z5049 u12 12),Z1496,Z1496⟩,⟨Z2242,Z5805,Z2242,Z2242⟩,⟨Z2952,(R (R Z7308 u16 16) u24 24),Z2952,Z2952⟩⟩,⟨⟨Z822,(R Z4306 u84 84),Z822,Z822⟩,⟨Z1662,(R (R Z5419 u22 22) u87 87),Z1662,Z1662⟩,⟨(R u49 Z2490 49),(R Z6346 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3103,(R Z7422 u64 64),Z3103,Z3103⟩⟩,⟨⟨Z1133,Z4576,Z1133,Z1133⟩,⟨Z1867,(R Z5533 u87 87),Z1867,Z1867⟩,⟨Z2648,(R Z6710 u64 64),Z2648,Z2648⟩,⟨Z3341,(R Z7656 u24 24),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3493,Z7688,(R u65 Z26 65)⟩,⟨Z1167,Z4636,Z1167,Z1167⟩,⟨(R u45 Z1892 45),(R Z5556 u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2682 49),Z6795,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1395,(R Z4998 u12 12),Z1395,Z1395⟩,⟨Z2089,Z5729,Z2089,Z2089⟩,⟨Z2840,(R Z7033 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z604,(R (R Z4061 u12 12) u22 22),Z604,Z604⟩,⟨(R u90 (R u78 Z1551 78) 90),(R (R Z5333 u84 84) u87 87),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u45 Z2309 45),Z5853,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u90 Z2991 90),(R (R (R Z7342 u16 16) u24 24) u64 64),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z957,(R Z4388 u87 87),Z957,Z957⟩,⟨Z1746,(R Z5454 u22 22),Z1746,Z1746⟩,⟨(R u113 Z2519 113),(R Z6446 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3186,(R Z7502 u24 24),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3540,Z7746,(R u1 Z44 1)⟩,⟨(R u90 Z1283 90),Z4704,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R Z1967 u40 40),(R Z5579 u87 87),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2742,Z6834,Z2742,Z2742⟩⟩,⟨⟨(R u8 Z307 8),Z3799,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1420,(R Z5016 u12 12),Z1420,Z1420⟩,⟨Z2177,Z5759,Z2177,Z2177⟩,⟨Z2878,Z7125,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z711 78),(R Z4098 u12 12),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1573,(R Z5370 u84 84),Z1573,Z1573⟩,⟨(R u45 Z2337 45),Z6050,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3047 u127 127),(R (R Z7369 u16 16) u64 64),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z999,Z4482,Z999,Z999⟩,⟨Z1779,(R Z5475 u22 22),Z1779,Z1779⟩,⟨(R u113 Z2552 113),Z6534,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3301,(R Z7553 u40 40),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3614,(R Z7782 u40 40),(R u1 Z100 1)⟩,⟨(R u90 Z1343 90),(R (R Z4949 u12 12) u84 84),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z1989,Z5673,Z1989,Z1989⟩,⟨Z2773,(R Z6870 u40 40),Z2773,Z2773⟩⟩,⟨⟨(R Z455 u77 77),Z3832,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1466,(R Z5034 u12 12),Z1466,Z1466⟩,⟨(R (R u43 Z2225 43) u47 47),Z5781,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u49 Z2898 49),(R Z7180 u16 16),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u111 111),(R (R Z4260 u84 84) u87 87),(R (R u79 (R Z774 u77 77) 79) u111 111),(R (R u79 (R Z774 u77 77) 79) u111 111)⟩,⟨(R (R Z1647 u24 24) u64 64),(R Z5398 u84 84),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R Z6230 u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64)⟩,⟨Z3090,(R Z7392 u16 16),Z3090,Z3090⟩⟩,⟨⟨(R Z1090 u87 87),Z4544,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1837,(R Z5500 u22 22),Z1837,Z1837⟩,⟨(R u113 Z2612 113),(R Z6650 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3317,(R Z7612 u40 40),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z176,Z3672,(R Z7826 u64 64),Z176⟩,⟨Z1361,(R (R Z4969 u12 12) u87 87),Z1361,Z1361⟩,⟨Z2029,Z5703,Z2029,Z2029⟩,⟨(R u63 Z2796 63),(R Z6965 u40 40),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u90 Z505 90),Z3866,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1510,(R (R (R Z5313 u22 22) u84 84) u87 87),Z1510,Z1510⟩,⟨(R u43 Z2247 43),Z5814,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2968 u26 26),(R (R Z7320 u16 16) u24 24),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4328 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1669,(R (R Z5424 u22 22) u87 87),Z1669,Z1669⟩,⟨(R u49 Z2496 49),Z6374,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u45 Z3115 45),(R Z7443 u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1137,Z4584,Z1137,Z1137⟩,⟨Z1874,(R Z5537 u87 87),Z1874,Z1874⟩,⟨Z2652,(R Z6742 u40 40),Z2652,Z2652⟩,⟨Z3378,(R (R Z7661 u24 24) u40 40),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3395,(R (R Z7672 u24 24) u64 64),(R u1 Z8 1)⟩,⟨Z1145,Z4608,Z1145,Z1145⟩,⟨Z1879,(R Z5543 u87 87),Z1879,Z1879⟩,⟨Z2662,(R (R Z6773 u16 16) u40 40),Z2662,Z2662⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3684,(R Z7833 u40 40),(R (R Z192 u72 72) u84 84)⟩,⟨Z1371,(R (R Z4974 u12 12) u87 87),Z1371,Z1371⟩,⟨(R Z2046 u111 111),Z5712,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u63 Z2805 63),Z6992,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u107 Z548 107),Z3878,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1519,(R (R Z5319 u22 22) u84 84),Z1519,Z1519⟩,⟨(R u107 Z2271 107),Z5825,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u90 Z2976 90),(R (R Z7331 u16 16) u64 64),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z883,(R Z4346 u22 22),Z883,Z883⟩,⟨Z1674,(R (R Z5429 u22 22) u87 87),Z1674,Z1674⟩,⟨(R u113 Z2508 113),(R Z6402 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 Z3141 109),(R Z7460 u64 64),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,(R Z7711 u64 64),(R u65 Z32 65)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u87 87),Z4656,(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87)⟩,⟨(R u109 Z1930 109),(R Z5564 u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2713 113),(R Z6805 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3762,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1401,(R Z5004 u12 12),Z1401,Z1401⟩,⟨(R Z2100 u72 72),Z5743,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2867,(R (R Z7062 u16 16) u40 40),Z2867,Z2867⟩⟩,⟨⟨Z613,(R Z4076 u12 12),Z613,Z613⟩,⟨(R u90 Z1556 90),(R Z5353 u84 84),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u109 Z2316 109),Z5864,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R (R Z7352 u16 16) u64 64),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨Z982,(R Z4404 u87 87),Z982,Z982⟩,⟨Z1756,(R Z5460 u22 22),Z1756,Z1756⟩,⟨(R u49 Z2525 49),(R (R Z6470 u24 24) u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3205,(R (R Z7511 u24 24) u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,(R Z7755 u40 40),(R u65 Z65 65)⟩,⟨Z1292,Z4724,Z1292,Z1292⟩,⟨Z1975,Z5654,Z1975,Z1975⟩,⟨(R Z2756 u22 22),(R Z6847 u64 64),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3814,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z1437 u12 12) u26 26),(R Z5022 u12 12),(R (R Z1437 u12 12) u26 26),(R (R Z1437 u12 12) u26 26)⟩,⟨Z2201,Z5766,Z2201,Z2201⟩,⟨Z2883,Z7135,Z2883,Z2883⟩⟩,⟨⟨(R u78 (R Z718 u77 77) 78),(R Z4106 u12 12),(R u78 (R Z718 u77 77) 78),(R u78 (R Z718 u77 77) 78)⟩,⟨(R u63 Z1581 63),(R Z5378 u84 84),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u109 Z2360 109),Z6074,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3074 u64 64),(R Z7375 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z1012 u24 24),Z4500,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u43 Z1792 43),(R Z5482 u22 22),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2557 113),(R Z6578 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3306,(R (R Z7572 u24 24) u40 40),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3620,(R Z7793 u64 64),(R u65 Z125 65)⟩,⟨(R u90 Z1348 90),(R (R Z4956 u12 12) u22 22),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z1994,Z5681,Z1994,Z1994⟩,⟨Z2779,(R Z6880 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u78 Z486 78),Z3847,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1474,(R Z5040 u12 12),Z1474,Z1474⟩,⟨(R u107 Z2232 107),Z5794,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2928 113),(R Z7256 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u79 (R u78 Z807 78) 79),(R Z4280 u84 84),(R u79 (R u78 Z807 78) 79),(R u79 (R u78 Z807 78) 79)⟩,⟨Z1653,(R Z5404 u84 84),Z1653,Z1653⟩,⟨Z2480,(R Z6278 u16 16),Z2480,Z2480⟩,⟨Z3096,Z7400,Z3096,Z3096⟩⟩,⟨⟨Z1123,Z4556,Z1123,Z1123⟩,⟨Z1857,(R Z5522 u87 87),Z1857,Z1857⟩,⟨Z2628,(R (R Z6670 u40 40) u64 64),Z2628,Z2628⟩,⟨Z3324,(R Z7635 u24 24),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3415,(R (R Z7676 u24 24) u40 40),(R u65 Z19 65)⟩,⟨Z1160,Z4612,Z1160,Z1160⟩,⟨Z1883,(R Z5548 u87 87),Z1883,Z1883⟩,⟨Z2675,(R Z6781 u24 24),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z199 1),Z3712,(R (R Z7842 u40 40) u64 64),(R u1 Z199 1)⟩,⟨Z1388,(R Z4991 u12 12),Z1388,Z1388⟩,⟨Z2077,Z5718,Z2077,Z2077⟩,⟨Z2819,(R Z7010 u40 40),Z2819,Z2819⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z3882,(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨(R (R Z1542 u14 14) u26 26),(R (R Z5323 u22 22) u84 84),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u107 Z2275 107),Z5830,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2983,(R (R Z7335 u16 16) u24 24),Z2983,Z2983⟩⟩,⟨⟨(R Z907 u26 26),(R Z4358 u22 22),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5446 u22 22),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2512 113),Z6418,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3158,(R (R Z7478 u40 40) u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3517,Z7734,(R u1 Z37 1)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u87 87),Z4680,(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,⟨Z1949,(R Z5570 u87 87),Z1949,Z1949⟩,⟨(R u113 Z2720 113),(R Z6820 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3767,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1408,(R Z5008 u12 12),Z1408,Z1408⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5750,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2871,(R Z7101 u40 40),Z2871,Z2871⟩⟩,⟨⟨Z617,(R Z4080 u12 12),Z617,Z617⟩,⟨Z1560,(R Z5359 u84 84),Z1560,Z1560⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z5994,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R (R Z7356 u16 16) u40 40),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R Z986 u84 84),(R Z4412 u87 87),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1771,(R Z5465 u22 22),Z1771,Z1771⟩,⟨(R u49 Z2529 49),(R (R Z6489 u24 24) u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3209,Z7526,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,(R Z7765 u64 64),(R u65 Z69 65)⟩,⟨(R u90 Z1336 90),(R (R Z4941 u12 12) u84 84),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z1981,Z5659,Z1981,Z1981⟩,⟨(R Z2760 u22 22),(R Z6857 u40 40),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z3823,(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨(R u90 Z1443 90),(R Z5026 u12 12),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2205,Z5772,Z2205,Z2205⟩,⟨Z2887,(R Z7151 u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4110 u12 12),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u63 Z1590 63),(R Z5388 u84 84),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6094,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3079,(R (R Z7382 u16 16) u64 64),Z3079,Z3079⟩⟩,⟨⟨(R Z1064 u22 22),Z4508,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1807,(R Z5490 u22 22),Z1807,Z1807⟩,⟨(R u49 Z2576 49),Z6594,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3310,Z7588,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,(R Z7802 u64 64),(R u65 Z130 65)⟩,⟨(R u90 Z1353 90),(R (R Z4960 u12 12) u22 22),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R (R Z2018 u40 40) u47 47),Z5691,(R (R Z2018 u40 40) u47 47),(R (R Z2018 u40 40) u47 47)⟩,⟨Z2783,(R (R Z6920 u16 16) u24 24),Z2783,Z2783⟩⟩,⟨⟨(R u78 Z496 78),Z3858,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1488,(R Z5045 u12 12),Z1488,Z1488⟩,⟨(R u107 Z2239 107),Z5800,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2942,(R Z7299 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u78 Z815 78),(R Z4300 u84 84),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1658,(R Z5410 u84 84),Z1658,Z1658⟩,⟨(R Z2484 u111 111),Z6306,(R Z2484 u111 111),(R Z2484 u111 111)⟩,⟨Z3100,Z7406,Z3100,Z3100⟩⟩,⟨⟨Z1128,Z4568,Z1128,Z1128⟩,⟨(R Z1863 u40 40),(R Z5527 u87 87),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2645,Z6694,Z2645,Z2645⟩,⟨Z3328,(R (R Z7651 u24 24) u64 64),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R (R Z7684 u24 24) u64 64),(R u65 Z23 65)⟩,⟨Z1164,Z4628,Z1164,Z1164⟩,⟨Z1887,(R Z5553 u87 87),Z1887,Z1887⟩,⟨(R Z2679 u84 84),Z6790,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u65 Z221 65),Z3721,(R Z7850 u64 64),(R u65 Z221 65)⟩,⟨Z1392,(R Z4995 u12 12),Z1392,Z1392⟩,⟨Z2083,Z5722,Z2083,Z2083⟩,⟨(R (R Z2837 u87 87) u127 127),(R Z7022 u40 40),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨Z599,Z3886,Z599,Z599⟩,⟨Z1547,(R (R Z5329 u84 84) u87 87),Z1547,Z1547⟩,⟨Z2294,Z5840,Z2294,Z2294⟩,⟨(R u90 Z2988 90),(R (R Z7339 u16 16) u24 24),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4376 u87 87),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5450 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2516 113),Z6434,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3181 u64 64),(R Z7488 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,Z7739,(R u1 Z41 1)⟩,⟨(R Z1278 u26 26),Z4696,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z1964 u40 40),(R Z5575 u87 87),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2734,(R Z6825 u24 24),Z2734,Z2734⟩⟩,⟨⟨(R Z296 u72 72),Z3794,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1412,(R Z5013 u12 12),Z1412,Z1412⟩,⟨Z2155,Z5756,Z2155,Z2155⟩,⟨Z2875,(R Z7114 u24 24),Z2875,Z2875⟩⟩,⟨⟨(R u78 Z708 78),(R Z4090 u12 12),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z5367 u84 84),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u45 Z2332 45),Z6022,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3035 107),(R Z7362 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z993,Z4474,Z993,Z993⟩,⟨Z1775,(R Z5471 u22 22),Z1775,Z1775⟩,⟨(R u113 Z2549 113),Z6518,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),Z7534,(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3602,(R Z7775 u64 64),Z88⟩,⟨(R u90 Z1340 90),(R (R Z4946 u12 12) u84 84),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z1986,Z5667,Z1986,Z1986⟩,⟨Z2769,Z6865,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z417 1),Z3829,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u90 Z1455 90),(R Z5031 u12 12),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2214 43),Z5777,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2891,(R Z7169 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u79 Z767 79),(R Z4116 u12 12),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5394 u84 84),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),(R Z6166 u64 64),(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩,⟨Z3085,(R (R Z7386 u16 16) u40 40),Z3085,Z3085⟩⟩,⟨⟨Z1077,Z4532,Z1077,Z1077⟩,⟨(R u107 Z1827 107),(R Z5496 u22 22),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2603 113),(R Z6630 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R Z3314 u127 127),(R Z7599 u40 40),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3654,(R Z7811 u64 64),(R u8 Z154 8)⟩,⟨(R u90 Z1358 90),(R (R Z4964 u12 12) u22 22),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨Z2023,Z5699,Z2023,Z2023⟩,⟨(R u63 Z2789 63),Z6932,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3862,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1503,(R Z5051 u12 12),Z1503,Z1503⟩,⟨(R u43 Z2243 43),Z5808,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2958,(R Z7312 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4314 u22 22) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1665,(R (R Z5420 u22 22) u87 87),Z1665,Z1665⟩,⟨(R u49 Z2491 49),Z6350,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3104,(R Z7424 u24 24),Z3104,Z3104⟩⟩,⟨⟨Z1134,Z4578,Z1134,Z1134⟩,⟨Z1869,(R Z5534 u87 87),Z1869,Z1869⟩,⟨Z2649,Z6722,Z2649,Z2649⟩,⟨Z3357,(R Z7657 u24 24),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,Z7689,(R u65 Z27 65)⟩,⟨Z1168,Z4638,Z1168,Z1168⟩,⟨Z1913,(R Z5557 u87 87),Z1913,Z1913⟩,⟨(R u49 Z2688 49),Z6796,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3758,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1397,(R Z4999 u12 12),Z1397,Z1397⟩,⟨Z2092,Z5730,Z2092,Z2092⟩,⟨Z2841,(R Z7035 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z605,(R (R Z4063 u12 12) u22 22),Z605,Z605⟩,⟨(R u90 Z1552 90),(R (R Z5335 u84 84) u87 87),(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u45 Z2311 45),Z5854,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u90 Z2992 90),(R Z7343 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z958,(R Z4392 u87 87),Z958,Z958⟩,⟨Z1748,(R Z5455 u22 22),Z1748,Z1748⟩,⟨(R u113 Z2521 113),(R Z6450 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3189,(R Z7503 u24 24),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3553,(R Z7747 u64 64),(R u1 Z45 1)⟩,⟨(R u90 Z1284 90),Z4712,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z1969 u40 40),(R Z5581 u87 87),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2745,(R Z6838 u64 64),Z2745,Z2745⟩⟩,⟨⟨(R u8 Z310 8),Z3800,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1422,(R Z5017 u12 12),Z1422,Z1422⟩,⟨Z2178,Z5761,Z2178,Z2178⟩,⟨Z2879,(R Z7127 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R u78 Z712 78),(R Z4100 u12 12),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1574,(R Z5371 u84 84),Z1574,Z1574⟩,⟨(R u109 Z2356 109),(R Z6054 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3052,(R (R Z7371 u16 16) u40 40),Z3052,Z3052⟩⟩,⟨⟨Z1003,Z4484,Z1003,Z1003⟩,⟨Z1780,(R Z5477 u22 22),Z1780,Z1780⟩,⟨(R u113 Z2553 113),Z6542,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3302,(R (R Z7556 u40 40) u64 64),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,(R Z7783 u40 40),(R u65 Z115 65)⟩,⟨(R u90 Z1344 90),(R (R Z4950 u12 12) u84 84),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z1990,Z5675,Z1990,Z1990⟩,⟨Z2774,(R Z6871 u40 40),Z2774,Z2774⟩⟩,⟨⟨Z459,Z3835,Z459,Z459⟩,⟨Z1467,(R Z5036 u12 12),Z1467,Z1467⟩,⟨(R u107 Z2226 107),Z5784,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u49 Z2902 49),(R (R Z7182 u16 16) u40 40),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R u79 Z775 79) u111 111),(R Z4266 u84 84),(R (R u79 Z775 79) u111 111),(R (R u79 Z775 79) u111 111)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5399 u84 84),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2475,(R Z6242 u16 16),Z2475,Z2475⟩,⟨Z3091,(R (R Z7394 u16 16) u64 64),Z3091,Z3091⟩⟩,⟨⟨(R Z1091 u87 87),Z4548,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1840,(R Z5501 u22 22),Z1840,Z1840⟩,⟨(R u113 Z2614 113),(R Z6654 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3318,(R Z7617 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z182,Z3675,Z7828,Z182⟩,⟨Z1362,(R (R Z4970 u12 12) u87 87),Z1362,Z1362⟩,⟨Z2032,Z5705,Z2032,Z2032⟩,⟨Z2797,(R (R Z6976 u24 24) u40 40),Z2797,Z2797⟩⟩,⟨⟨(R u43 Z528 43),Z3868,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R Z1513 u77 77),(R (R Z5315 u22 22) u84 84),(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨(R u43 Z2248 43),Z5817,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2970 u26 26),(R Z7321 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4334 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1670,(R (R Z5425 u22 22) u87 87),Z1670,Z1670⟩,⟨(R u49 Z2499 49),(R Z6378 u40 40),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u63 (R u45 Z3117 45) 63),Z7448,(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨Z1138,Z4589,Z1138,Z1138⟩,⟨Z1875,(R Z5538 u87 87),Z1875,Z1875⟩,⟨Z2653,(R Z6747 u64 64),Z2653,Z2653⟩,⟨Z3380,(R Z7664 u24 24),Z3380,Z3380⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35961 ok35961)
