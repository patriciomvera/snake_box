import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s32119 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 711652306357305368) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7181017131) (lf 1080956277062172700) (lf 7181017131) (lf 7181017131)) (node (lf 5436465229) (lf 9150503893848021368884) (lf 5436465229) (lf 5436465229)) (node (lf 16443662515) (lf 765702107344224292) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476787339) (lf 1116999920575774750) (lf 11476787339) (lf 11476787339)) (node (lf 11363446580124630417428) (lf 1144052852273938460) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 2056413) (lf 9372081009808703979598) (lf 2056413) (lf 2056413)) (node (lf 16980599027) (lf 93469494558756) (lf 16980599027) (lf 16980599027))) (node (node (lf 98966248267922) (lf 1008918479804039244) (lf 98966248267922) (lf 98966248267922)) (node (lf 138551351550132) (lf 9372080983420424912926) (lf 138551351550132) (lf 138551351550132)) (node (lf 7047258181) (lf 103364831543304) (lf 7047258181) (lf 7047258181)) (node (lf 3408159) (lf 129754318340146) (lf 3408159) (lf 3408159))) (node (node (lf 106113677910169) (lf 112160387203096) (lf 106113677910169) (lf 106113677910169)) (node (lf 7047094341) (lf 9150593961442522431532) (lf 7047094341) (lf 7047094341)) (node (lf 9224444023324234301610) (lf 1062952875548573708) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539285))) (node (node (node (lf 1089541) (lf 918823944382414872) (lf 1089541) (lf 1089541)) (node (lf 103915460059277) (lf 16107044892) (lf 103915460059277) (lf 103915460059277)) (node (lf 132506252353741) (lf 8855301946572114755638) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104664576181) (lf 1062942981286101034) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1171471) (lf 810742501865848876) (lf 1171471) (lf 1171471)) (node (lf 1098981675319459988) (lf 9150359766565317345310) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 761933) (lf 950363984375562252) (lf 761933) (lf 761933)) (node (lf 139104664395965) (lf 12617809956) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12282224791) (lf 1144046259834699888) (lf 12282224791) (lf 12282224791)) (node (lf 140200686117047) (lf 9297969753449839362088) (lf 140200686117047) (lf 140200686117047)) (node (lf 7449944167) (lf 91268592222216) (lf 7449944167) (lf 7449944167)) (node (lf 3195179) (lf 16375513144) (lf 3195179) (lf 3195179))) (node (node (lf 1400995) (lf 7084369463003828371480) (lf 1400995) (lf 1400995)) (node (lf 13893197963) (lf 113261912113206) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091597) (lf 738678309751390228) (lf 139104396091597) (lf 139104396091597)) (lf 3473761))) (node (node (node (lf 11074183301) (lf 1335324) (lf 11074183301) (lf 11074183301)) (node (lf 1581229) (lf 1008906378532012060) (lf 1581229) (lf 1581229)) (node (lf 581655) (lf 8855355995265201438784) (lf 581655) (lf 581655)) (node (lf 16712130803) (lf 1310776) (lf 16712130803) (lf 16712130803))) (node (node (lf 14027071631) (lf 16107462768) (lf 14027071631) (lf 14027071631)) (node (lf 31339772813353) (lf 8264952079822667284510) (lf 31339772813353) (lf 31339772813353)) (node (lf 1826975) (lf 116011094556710) (lf 1826975) (lf 1826975)) (node (lf 1148555359906676926) (lf 12617826342) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 972861642219094152) (lf 6198817661073102192664) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575613) (lf 8855446054063609479208) (lf 12953575613) (lf 12953575613)) (node (lf 8121098345) (lf 666609714423037964) (lf 8121098345) (lf 8121098345)) (node (lf 3391803) (lf 15839232108) (lf 3391803) (lf 3391803))) (node (node (lf 56628540153895) (lf 9298077831044803428376) (lf 56628540153895) (lf 56628540153895)) (node (lf 100344827939107644646129676) (lf 136353133035596) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203907735787) (lf 90169885884436) (lf 140203907735787) (lf 140203907735787)) (lf 3285391))) (node (node (node (lf 9740061028098481635332) (lf 138546787147804) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 819754100241744018) (lf 1135019264605519900) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 2023575) (lf 9298276011418640646208) (lf 2023575) (lf 2023575)) (node (lf 1693419988130267192) (lf 1098992669026058320) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 12013707411) (lf 1008913531129298998) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023593) (lf 9298023791147809767454) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925349) (lf 1062972120357503038) (lf 1925349) (lf 1925349)) (node (lf 3326221) (lf 114360618450986) (lf 3326221) (lf 3326221))) (node (node (lf 10478164980977407000588) (lf 7527028270378879615000) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 112163408068740) (lf 138550008840236) (lf 112163408068740) (lf 112163408068740)) (node (lf 1117024664621465768) (lf 846766899294666764) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3244363) (lf 129756331606096) (lf 3244363) (lf 3244363))) (node (node (lf 57728185999399) (lf 810734797835190300) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854107422429315212) (lf 139654889193596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722695761) (lf 9932570644) (lf 62129722695761) (lf 62129722695761)) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 774708756306296856) (lf 1335429) (lf 1335429)) (node (lf 1053936882281627786) (lf 819749693805658140) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7583965263) (lf 9298086853637220974644) (lf 7583965263) (lf 7583965263)) (node (lf 2007157) (lf 1044925284241702948) (lf 2007157) (lf 2007157))) (node (node (lf 1155085) (lf 1144021518340046878) (lf 1155085) (lf 1155085)) (node (lf 134702859460787) (lf 7084306415907579953182) (lf 134702859460787) (lf 134702859460787)) (node (lf 1728715) (lf 9372081019704308629600) (lf 1728715) (lf 1728715)) (node (lf 1144052860663513322) (lf 9002812838871671652388) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 2080579607) (lf 1144026468625399884) (lf 2080579607) (lf 2080579607)) (node (lf 1564735) (lf 105564391079976) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 1098966279136378888) (lf 7852564549) (lf 7852564549)) (node (lf 3522847) (lf 129754989428792) (lf 3522847) (lf 3522847))) (node (node (lf 123708011454623) (lf 136349643374616) (lf 123708011454623) (lf 123708011454623)) (node (lf 1477237857751449668) (lf 9372062976718496792620) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 68727060930637) (lf 107761535320076) (lf 68727060930637) (lf 68727060930637)) (lf 3473751))) (node (node (node (lf 1409392645) (lf 1008913529116033048) (lf 1409392645) (lf 1409392645)) (node (lf 15906218149) (lf 819754091852234780) (lf 15906218149) (lf 15906218149)) (node (lf 1080987069898670284) (lf 7600977392753112088630) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 139104664461493) (lf 103366039699506) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1216014782356905990) (lf 1116999921515298860) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 93696104730989123407855654) (lf 105563719991326) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6241755165) (lf 950349691261059092) (lf 6241755165) (lf 6241755165)) (node (lf 1139548160517701820) (lf 114360215797796) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 31337759301653) (lf 756688302966538264) (lf 31337759301653) (lf 31337759301653)) (node (lf 139650863194294) (lf 9297978760649094119464) (lf 139650863194294) (lf 139650863194294)) (node (lf 16040927463) (lf 9127264264) (lf 16040927463) (lf 16040927463)) (node (lf 3162419) (lf 1044942878306795588) (lf 3162419) (lf 3162419))) (node (node (lf 88255274378863047984037892) (lf 9297978751853001097240) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388921869) (lf 138550679928886) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127590573) (lf 103364831641620) (lf 139104127590573) (lf 139104127590573)) (lf 3162467))) (node (node (node (lf 2617319431) (lf 107214597963804) (lf 2617319431) (lf 2617319431)) (node (lf 16174817449) (lf 1144014369366392860) (lf 16174817449) (lf 16174817449)) (node (lf 1827033) (lf 8265069192104676802624) (lf 1827033) (lf 1827033)) (node (lf 17114783987) (lf 127555966599272) (lf 17114783987) (lf 17114783987))) (node (node (lf 14026907785) (lf 16912769148) (lf 14026907785) (lf 14026907785)) (node (lf 35737953558553) (lf 9371756724247253647390) (lf 35737953558553) (lf 35737953558553)) (node (lf 193520556818524) (lf 1044951123972915250) (lf 193520556818524) (lf 193520556818524)) (node (lf 3252619) (lf 846774597889441834) (lf 3252619) (lf 3252619))) (node (node (lf 2080612379) (lf 6715326495137909162008) (lf 2080612379) (lf 2080612379)) (node (lf 106115624304800) (lf 9298239969427482083368) (lf 106115624304800) (lf 106115624304800)) (node (lf 108807751488355205487820840) (lf 81373255860236) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375425) (lf 114361960628286) (lf 3375425) (lf 3375425))) (node (node (lf 100616656707719) (lf 9298086838244058185752) (lf 100616656707719) (lf 100616656707719)) (node (lf 130305886871693) (lf 131955220676686) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203907735759) (lf 9002776801278559600660) (lf 140203907735759) (lf 140203907735759)) (lf 3506545))) (node (node (node (lf 92919001325701) (lf 13087522846) (lf 92919001325701) (lf 92919001325701)) (node (lf 1089971177395601554) (lf 1117005965339246620) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16711884953) (lf 8855365009061525962828) (lf 16711884953) (lf 16711884953)) (node (lf 1121531563521933528) (lf 15570567272) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1220629) (lf 918841539252813888) (lf 1220629) (lf 1220629)) (node (lf 4228276267) (lf 9298077834343338311710) (lf 4228276267) (lf 4228276267)) (node (lf 1925351) (lf 1071984269629177960) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 103366038847538) (lf 3277077) (lf 3277077))) (node (node (lf 10551960982613777399830) (lf 9297915701458217795608) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630279) (lf 8855247897879028072492) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 6567806579146423091212) (lf 7315742763) (lf 7315742763)) (node (lf 3457357) (lf 134155988795496) (lf 3457357) (lf 3457357))) (node (node (lf 57727112224777) (lf 927828389891653660) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929465414) (lf 9150404814656219037748) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1657386792527921232) (lf 12617678868) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3506557)))) (node (node (node (node (lf 1335431) (lf 13087473688) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 1116987273641295900) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 9150666023434607001652) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727597867061) (lf 91270202982438) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9887797112474035109892) (lf 1008898686447255592) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 103915996881045) (lf 9150341752166807830558) (lf 103915996881045) (lf 103915996881045)) (node (lf 1663131) (lf 9372081032898448162936) (lf 1663131) (lf 1663131)) (node (lf 1711436586065756252) (lf 1071946878650089508) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 3691241495) (lf 1117015865977405536) (lf 3691241495) (lf 3691241495)) (node (lf 35738356211743) (lf 131952670539816) (lf 35738356211743) (lf 35738356211743)) (node (lf 15638241477) (lf 846766899026231304) (lf 15638241477) (lf 15638241477)) (node (lf 3260709) (lf 936853181466918968) (lf 3260709) (lf 3260709))) (node (node (lf 15101075617) (lf 7084360455804573614104) (lf 15101075617) (lf 15101075617)) (node (lf 1477237857751433224) (lf 113261777895476) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 110016824881924623630630988) (lf 9003074034455920082956) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3391835))) (node (node (node (lf 4630814725) (lf 1116999920173121560) (lf 4630814725) (lf 4630814725)) (node (lf 103915460010125) (lf 1008905279020367900) (lf 103915460010125) (lf 103915460010125)) (node (lf 7852302357) (lf 9371864823832450269238) (lf 7852302357) (lf 7852302357)) (node (lf 1135041812513980596) (lf 1062947379332612146) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13892706439) (lf 12886237248) (lf 13892706439) (lf 13892706439)) (node (lf 105015642841255) (lf 131951999451166) (lf 105015642841255) (lf 105015642841255)) (node (lf 16980353229) (lf 1044951121959649300) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902529118) (lf 134151425392676) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10330428896601853558792) (lf 864774695634042904) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139650796011678) (lf 8855301938875533361192) (lf 139650796011678) (lf 139650796011678)) (node (lf 16577847527) (lf 1062952875280138248) (lf 16577847527) (lf 16577847527)) (node (lf 3506485) (lf 1062963873886077008) (lf 3506485) (lf 3506485))) (node (node (lf 125905692598437) (lf 8265006119719660945432) (lf 125905692598437) (lf 125905692598437)) (node (lf 59928820162629) (lf 123158187999296) (lf 59928820162629) (lf 59928820162629)) (node (lf 8855504637150434525356) (lf 1062937482922655764) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3309923))) (node (node (node (lf 11208302727) (lf 112163272884252) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 1080969471201902620) (lf 1466419) (lf 1466419)) (node (lf 1728711) (lf 9371873836529263165504) (lf 1728711) (lf 1728711)) (node (lf 16577781943) (lf 1062953976402378814) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319049) (lf 1008905283517022260) (lf 1319049) (lf 1319049)) (node (lf 66524279136281) (lf 8855256897381701435422) (lf 66524279136281) (lf 66524279136281)) (node (lf 8302034753247350751392) (lf 1826872) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3547567) (lf 1098971775351849002) (lf 3547567) (lf 3547567))) (node (node (lf 253979) (lf 8264852997332330070040) (lf 253979) (lf 253979)) (node (lf 614467) (lf 98967589650476) (lf 614467) (lf 614467)) (node (lf 136905372803301) (lf 103364831576076) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506497) (lf 8560226106682844512324) (lf 3506497) (lf 3506497))) (node (node (lf 1035920284480454790) (lf 9150666008041444212760) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306960629957) (lf 136354475212896) (lf 130306960629957) (lf 130306960629957)) (node (lf 1144046262788374758) (lf 9002812830075578630164) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3408249))) (node (node (node (lf 1006739467) (lf 864780749256523806) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864371) (lf 1117015860944044060) (lf 64325255864371) (lf 64325255864371)) (node (lf 761883) (lf 9372026965513663807564) (lf 761883) (lf 761883)) (node (lf 8523849851) (lf 747687701855387684) (lf 8523849851) (lf 8523849851))) (node (node (lf 3556974613) (lf 1116998271643877440) (lf 3556974613) (lf 3556974613)) (node (lf 1414197357364723738) (lf 9371873817837565493278) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 1990891) (lf 720652915320127496) (lf 1990891) (lf 1990891)) (node (lf 3522841) (lf 11945836594) (lf 3522841) (lf 3522841))) (node (node (lf 88521357615255) (lf 7527046284777389129752) (lf 88521357615255) (lf 88521357615255)) (node (lf 15503843527) (lf 8264961094718503436332) (lf 15503843527) (lf 15503843527)) (node (lf 16846266603) (lf 846774595876175884) (lf 16846266603) (lf 16846266603)) (lf 3440975)) (node (node (lf 15637749927) (lf 1134993975837704220) (lf 15637749927) (lf 15637749927)) (node (lf 131405666967751) (lf 7600923348458071916596) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194345) (lf 8560226080294565445652) (lf 16175194345) (lf 16175194345)) (lf 3408255)))) (node (node (node (node (lf 1597579) (lf 819744752580083736) (lf 1597579) (lf 1597579)) (node (lf 11611234469) (lf 12885426204) (lf 11611234469) (lf 11611234469)) (node (lf 14027448525) (lf 9372062981116543303732) (lf 14027448525) (lf 14027448525)) (node (lf 7852564533) (lf 93469226237994) (lf 7852564533) (lf 7852564533))) (node (node (lf 13758472331) (lf 1116999921246863400) (lf 13758472331) (lf 13758472331)) (node (lf 846776247694688404) (lf 6715389548831227346974) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 794717) (lf 116011094310920) (lf 794717) (lf 794717)) (node (lf 139105067245805) (lf 936852087592583204) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282175639) (lf 1144037463741677664) (lf 12282175639) (lf 12282175639)) (node (lf 8523341879) (lf 7084360464600666636328) (lf 8523341879) (lf 8523341879)) (node (lf 15906676901) (lf 90169080578056) (lf 15906676901) (lf 15906676901)) (node (lf 3227943) (lf 1044949469739221048) (lf 3227943) (lf 3227943))) (node (node (lf 352291) (lf 8855247886883911794712) (lf 352291) (lf 352291)) (node (lf 99740291179273090748661770) (lf 138550545711156) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507057873101) (lf 93468018163726) (lf 132507057873101) (lf 132507057873101)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 1144021517937393688) (lf 13221568645) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 1144013269854748700) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 186924761907220) (lf 9298276005921082507318) (lf 186924761907220) (lf 186924761907220)) (node (lf 8121147447) (lf 114359947362360) (lf 8121147447) (lf 8121147447))) (node (node (lf 1171597) (lf 15033172003) (lf 1171597) (lf 1171597)) (node (lf 1107986125593821334) (lf 6715425577628246376478) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 778271) (lf 1826976) (lf 778271) (lf 778271)) (node (lf 115457101795695841518534718) (lf 1071947978161717286) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 119307280490633) (lf 1080947480969052184) (lf 119307280490633) (lf 119307280490633)) (node (lf 175926223028280) (lf 8855355982071061905448) (lf 175926223028280) (lf 175926223028280)) (node (lf 15503777959) (lf 114358336749576) (lf 15503777959) (lf 15503777959)) (node (lf 3522871) (lf 1071984267280367720) (lf 3522871) (lf 3522871))) (node (node (lf 8412490009117514285188) (lf 9371810764144247308312) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100344827939109294114947140) (lf 139650862661696) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826572574827) (lf 6567779561946705330196) (lf 69826572574827) (lf 69826572574827)) (lf 3195245))) (node (node (node (lf 13356032135) (lf 131954482479132) (lf 13356032135) (lf 13356032135)) (node (lf 92487031301390908245950482) (lf 927853678659469340) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2023647) (lf 9371954901322555981888) (lf 2023647) (lf 2023647)) (node (lf 1693419988264583272) (lf 1062957274937262148) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 936836692953890952) (lf 864791194952532022) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 31339638497305) (lf 7527136360068471586846) (lf 31339638497305) (lf 31339638497305)) (node (lf 876647) (lf 130856045215854) (lf 876647) (lf 876647)) (node (lf 3178765) (lf 1044938479052324906) (lf 3178765) (lf 3178765))) (node (node (lf 1279038238836817932) (lf 9371657641756916432920) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1613893) (lf 113261241024556) (lf 1613893) (lf 1613893)) (node (lf 1117024664621465828) (lf 1062937482385784844) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408201) (lf 129755526299716) (lf 3408201) (lf 3408201))) (node (node (lf 31338833174565) (lf 9372062965723380514840) (lf 31338833174565) (lf 31338833174565)) (node (lf 8707854109071898132676) (lf 138554572243056) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974385) (lf 936830091722686484) (lf 1974385) (lf 1974385)) (lf 3539321))) (node (node (node (lf 5033287691) (lf 1008895937332641822) (lf 5033287691) (lf 5033287691)) (node (lf 31339638464533) (lf 1135039055815114780) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696389844770045978) (lf 9150666037728258162766) (lf 12765696389844770045978) (lf 12765696389844770045978)) (node (lf 1040507) (lf 91270471270436) (lf 1040507) (lf 1040507))) (node (node (lf 99516071190675) (lf 1144019869408149568) (lf 99516071190675) (lf 99516071190675)) (node (lf 139101174472885) (lf 9150666011339979096094) (lf 139101174472885) (lf 139101174472885)) (node (lf 1990819) (lf 747685508200841224) (lf 1990819) (lf 1990819)) (node (lf 3473693) (lf 12617924658) (lf 3473693) (lf 3473693))) (node (node (lf 8191210140627843104910) (lf 9371720692151699734552) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7047012421) (lf 8265060173910305767468) (lf 7047012421) (lf 7047012421)) (node (lf 16040943819) (lf 9395699724) (lf 16040943819) (lf 16040943819)) (lf 3391829)) (node (node (lf 128104447385737) (lf 864783491727163420) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125297806) (lf 9298023803242437673012) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175145169) (lf 129752305074196) (lf 16175145169) (lf 16175145169)) (lf 3539327))))) (node (node (node (node (node (lf 1106053) (lf 734173610880778264) (lf 1106053) (lf 1106053)) (node (lf 10994736873683535806474) (lf 1116985074618007580) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53331750412365) (lf 9298077846437966217268) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577880243) (lf 90170691354660) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476885643) (lf 1134996726899245086) (lf 11476885643) (lf 11476885643)) (node (lf 11363716797751741530132) (lf 92369580261406) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1810587) (lf 9150666047623862812768) (lf 1810587) (lf 1810587)) (node (lf 16980599019) (lf 801730897383931940) (lf 16980599019) (lf 16980599019))) (node (node (lf 98966046916740) (lf 1080976073842098252) (lf 98966046916740) (lf 98966046916740)) (node (lf 138551351550124) (lf 94569274638376) (lf 138551351550124) (lf 138551351550124)) (node (lf 7047258149) (lf 936836692550746120) (lf 7047258149) (lf 7047258149)) (node (lf 3440927) (lf 134152364916786) (lf 3440927) (lf 3440927))) (node (node (lf 123705863954585) (lf 113259898847256) (lf 123705863954585) (lf 123705863954585)) (node (lf 5436383241) (lf 9371954890327439704108) (lf 5436383241) (lf 5436383241)) (node (lf 1941613) (lf 12617613324) (lf 1941613) (lf 1941613)) (lf 3359063))) (node (node (node (lf 872488965) (lf 918841536568459288) (lf 872488965) (lf 872488965)) (node (lf 130303739125901) (lf 16643981340) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101206733) (lf 9150449851752004452406) (lf 15101206733) (lf 15101206733)) (node (lf 139104933028069) (lf 1098971778305130538) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 43432789794823) (lf 878300894926897196) (lf 43432789794823) (lf 43432789794823)) (node (lf 1499191) (lf 9371720695450234617886) (lf 1499191) (lf 1499191)) (node (lf 1024093) (lf 1004407179904008204) (lf 1024093) (lf 1024093)) (node (lf 1139548161054703836) (lf 8560145024297365651492) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12282159239) (lf 1135043458626453624) (lf 12282159239) (lf 12282159239)) (node (lf 140200686117023) (lf 9371756729744811786280) (lf 140200686117023) (lf 140200686117023)) (node (lf 7047274567) (lf 846770197561163784) (lf 7047274567) (lf 7047274567)) (node (lf 3244331) (lf 1062953978281427006) (lf 3244331) (lf 3244331))) (node (node (lf 1466531) (lf 7527091320773662916632) (lf 1466531) (lf 1466531)) (node (lf 8634004080183119200394) (lf 123157516910646) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104396091565) (lf 765699907515662356) (lf 139104396091565) (lf 139104396091565)) (lf 3490145))) (node (node (node (lf 13221666949) (lf 1597468) (lf 13221666949) (lf 13221666949)) (node (lf 16174817453) (lf 1080963973643681820) (lf 16174817453) (lf 16174817453)) (node (lf 974871) (lf 9150503900445091135552) (lf 974871) (lf 974871)) (node (lf 17114800375) (lf 104466222415934) (lf 17114800375) (lf 17114800375))) (node (node (lf 1712271) (lf 16107724912) (lf 1712271) (lf 1712271)) (node (lf 31339772813337) (lf 8855247890182446678046) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843297) (lf 14161362986) (lf 1843297) (lf 1843297)) (node (lf 1148553160883421374) (lf 127554489745446) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 972865490711134344) (lf 6346391613663047041048) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 106115691421857) (lf 9150593959243499175976) (lf 106115691421857) (lf 106115691421857)) (node (lf 66528037642281) (lf 846758103201513484) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506491) (lf 15973449838) (lf 3506491) (lf 3506491))) (node (node (lf 10847144912192706764834) (lf 9371864807339775852568) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 100344827939109294114897932) (lf 138552156323916) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507192090831) (lf 6567806583544469602324) (lf 132507192090831) (lf 132507192090831)) (lf 3342703))) (node (node (node (lf 10268778631) (lf 138551552344092) (lf 10268778631) (lf 10268778631)) (node (lf 1089971177462849698) (lf 1144026463994478620) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 9076798002143725928598) (lf 9372062987713613070400) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1121531563521933528) (lf 13959954512) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12013723795) (lf 1135014320695902262) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023577) (lf 9371810767442782191646) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990885) (lf 14966833214) (lf 1990885) (lf 1990885)) (node (lf 3293455) (lf 127554758180906) (lf 3293455) (lf 3293455))) (node (node (lf 1279072873654419468) (lf 7600815246673852039192) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1026932878448541828) (lf 139649520484396) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1117024664621449384) (lf 7010501415318493364236) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3375437) (lf 130855843250256) (lf 3375437) (lf 3375437))) (node (node (lf 57727112241161) (lf 819741997224149020) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898083468) (lf 7084369478396991160372) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577312605488510992464) (lf 882808890990297108) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 878296495538143256) (lf 1597573) (lf 1597573)) (node (lf 1053936882281627786) (lf 918828887084204060) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62128917192783) (lf 9150593965840568942644) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727597867123) (lf 1062939682751217700) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 42333143932939) (lf 13087604776) (lf 42333143932939) (lf 42333143932939)) (node (lf 99517816152213) (lf 7527028273677414498334) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056403) (lf 9298276037806919712880) (lf 2056403) (lf 2056403)) (node (lf 2072701) (lf 97867541135396) (lf 2072701) (lf 2072701))) (node (node (lf 3691192343) (lf 1008919579315667022) (lf 3691192343) (lf 3691192343)) (node (lf 4362592311) (lf 112161460944936) (lf 4362592311) (lf 4362592311)) (node (lf 6778560549) (lf 10738532360) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 134153036005432) (lf 3178789) (lf 3178789))) (node (node (lf 12953329817) (lf 138548666662936) (lf 12953329817) (lf 12953329817)) (node (lf 1477224662940811272) (lf 100067638165556) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 68727060930605) (lf 8707800028486463782924) (lf 68727060930605) (lf 68727060930605)) (lf 3490135))) (node (node (node (lf 2483134469) (lf 1080947480969109528) (lf 2483134469) (lf 2483134469)) (node (lf 12684992653) (lf 864790088797028380) (lf 12684992653) (lf 12684992653)) (node (lf 1728707) (lf 8265060179407863906358) (lf 1728707) (lf 1728707)) (node (lf 1135043461982863588) (lf 855781796473192498) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10671480971) (lf 12080930868) (lf 10671480971) (lf 10671480971)) (node (lf 93696104730989123407855638) (lf 112160789856286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369885) (lf 950350790772703252) (lf 8389369885) (lf 8389369885)) (node (lf 9335178535360133824700) (lf 127554355527716) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 31337759285257) (lf 10200776728) (lf 31337759285257) (lf 31337759285257)) (node (lf 1144019871287656606) (lf 7527136365566029725736) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16577798375) (lf 882808890184990728) (lf 16577798375) (lf 16577798375)) (node (lf 3227955) (lf 1062957276816310340) (lf 3227955) (lf 3227955))) (node (node (lf 88255274414891845003001860) (lf 9371765728147973521432) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 59928551710789) (lf 139650191573046) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127393965) (lf 855771900063236116) (lf 139104127393965) (lf 139104127393965)) (lf 3195235))) (node (node (node (lf 2617368583) (lf 105564055535644) (lf 2617368583) (lf 2617368583)) (node (lf 1974441) (lf 918839882200645660) (lf 1974441) (lf 1974441)) (node (lf 1777863) (lf 8855365002464456196160) (lf 1777863) (lf 1777863)) (node (lf 16577880247) (lf 129754989854828) (lf 16577880247) (lf 16577880247))) (node (node (lf 1319053) (lf 16913031292) (lf 1319053) (lf 1319053)) (node (lf 66524816023607) (lf 7084369466302363254814) (lf 66524816023607) (lf 66524816023607)) (node (lf 193520556818512) (lf 14161510456) (lf 193520556818512) (lf 193520556818512)) (node (lf 3293443) (lf 8707664936990316838954) (lf 3293443) (lf 3293443))) (node (node (lf 237595) (lf 7084261376612771282968) (lf 237595) (lf 237595)) (node (lf 1597507) (lf 9372026945722454507560) (lf 1597507) (lf 1597507)) (node (lf 136905372803303) (lf 747685508469276684) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408193) (lf 127556100358206) (lf 3408193) (lf 3408193))) (node (node (lf 127005875314855) (lf 8855446045267516456984) (lf 127005875314855) (lf 127005875314855)) (node (lf 130306155323589) (lf 136353267253326) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773485263) (lf 801722101290909716) (lf 140203773485263) (lf 140203773485263)) (lf 3178869))) (node (node (node (lf 11342651529) (lf 878300893987373086) (lf 11342651529) (lf 11342651529)) (node (lf 1482805) (lf 1135020364117164060) (lf 1482805) (lf 1482805)) (node (lf 778333) (lf 9298086866831360507980) (lf 778333) (lf 778333)) (node (lf 136905708339416) (lf 15839002732) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1946329107) (lf 1008913531800387648) (lf 1946329107) (lf 1946329107)) (node (lf 1414164371210584090) (lf 9371864810638310735902) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 1990887) (lf 1099008065611399276) (lf 1990887) (lf 1990887)) (node (lf 3375385) (lf 855781789896474674) (lf 3375385) (lf 3375385))) (node (node (lf 10551960982613777399822) (lf 94568200896536) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 647239) (lf 9297969755648862617644) (lf 647239) (lf 647239)) (node (lf 7449960491) (lf 846770197829599244) (lf 7449960491) (lf 7449960491)) (node (lf 3490125) (lf 130857722298476) (lf 3490125) (lf 3490125))) (node (node (lf 57728185999369) (lf 1008893184392282140) (lf 57728185999369) (lf 57728185999369)) (node (lf 100948774286038799349235726) (lf 9297978767246163886132) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192107241) (lf 104463537258516) (lf 132507192107241) (lf 132507192107241)) (lf 3539325)))) (node (node (node (node (lf 1597575) (lf 810737553325326360) (lf 1597575) (lf 1597575)) (node (lf 59926403964965) (lf 1144008871808172060) (lf 59926403964965) (lf 59926403964965)) (node (lf 7584096337) (lf 9298239976024551850036) (lf 7584096337) (lf 7584096337)) (node (lf 8121131061) (lf 936839992696242214) (lf 8121131061) (lf 8121131061))) (node (node (lf 9887797121270128132100) (lf 1008898681950724136) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702859460773) (lf 9297915704756752678942) (lf 134702859460773) (lf 134702859460773)) (node (lf 2056347) (lf 950340894362599432) (lf 2056347) (lf 2056347)) (node (lf 1711436586065690716) (lf 1098968476816965668) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10268893331) (lf 1135030262339436640) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956087) (lf 138549740404776) (lf 69823350956087) (lf 69823350956087)) (node (lf 15638241445) (lf 7010501413119470108680) (lf 15638241445) (lf 15638241445)) (node (lf 3309861) (lf 12751192120) (lf 3309861) (lf 3309861))) (node (node (lf 1008911880453079192) (lf 7527082313574408159256) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1663051) (lf 123157382692916) (lf 1663051) (lf 1663051)) (node (lf 110016382146554406048989228) (lf 129751768203276) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3440987))) (node (node (node (lf 9463472261) (lf 1134996726496591896) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884133) (lf 1080962874132037660) (lf 130304812884133) (lf 130304812884133)) (node (lf 186924762103876) (lf 9150593966940080570422) (lf 186924762103876) (lf 186924762103876)) (node (lf 1135043461982748852) (lf 11946688562) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 13892837519) (lf 13087801408) (lf 13892837519) (lf 13892837519)) (node (lf 855784546461073558) (lf 136350046027806) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 794719) (lf 1062965520469164052) (lf 794719) (lf 794719)) (node (lf 14093884496544902398014) (lf 846770199574429734) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1261038683667218440) (lf 918817891967795224) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1581121) (lf 9150449844055423057960) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 12617580552) (lf 16040911047) (lf 16040911047)) (node (lf 3522869) (lf 1071971073140834384) (lf 3522869) (lf 3522869))) (node (node (lf 125906229469349) (lf 8855301930079440338968) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535388872717) (lf 131954281152576) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298240007368015970476) (lf 1071944682177413140) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3178857))) (node (node (node (lf 11208351879) (lf 123156241842204) (lf 11208351879) (lf 11208351879)) (node (lf 3691421747) (lf 1116998268757737500) (lf 3691421747) (lf 3691421747)) (node (lf 2023635) (lf 8855446067257749012544) (lf 2023635) (lf 2023635)) (node (lf 2039929) (lf 1071961175657136190) (lf 2039929) (lf 2039929))) (node (node (lf 14027071625) (lf 1008913530995081268) (lf 14027071625) (lf 14027071625)) (node (lf 35737953542185) (lf 9150404802561591132190) (lf 35737953542185) (lf 35737953542185)) (node (lf 1013431976714764448) (lf 116011631607876) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178761) (lf 11408965674) (lf 3178761) (lf 3178761))) (node (node (lf 10671579283) (lf 8855148807692109463576) (lf 10671579283) (lf 10671579283)) (node (lf 1614019) (lf 100067101294636) (lf 1614019) (lf 1614019)) (node (lf 132506789388457) (lf 882793497290637324) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522881) (lf 8707800059272789360708) (lf 3522881) (lf 3522881))) (node (node (lf 8486322021408760414342) (lf 9298239960631389061144) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 121509793800333) (lf 138553498501216) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080995317913796814) (lf 97866467393556) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3424633))) (node (node (node (lf 2885787659) (lf 878307491057238046) (lf 2885787659) (lf 2885787659)) (node (lf 29140480991253) (lf 1135030259721961500) (lf 29140480991253) (lf 29140480991253)) (node (lf 1007691) (lf 9298276018015710412876) (lf 1007691) (lf 1007691)) (node (lf 8389615723) (lf 846768000416923684) (lf 8389615723) (lf 8389615723))) (node (node (lf 1946329093) (lf 1116999922857476160) (lf 1946329093) (lf 1946329093)) (node (lf 1414197356559417370) (lf 8855446048566051340318) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 1925315) (lf 846753704886501384) (lf 1925315) (lf 1925315)) (node (lf 3375389) (lf 855787295239290930) (lf 3375389) (lf 3375389))) (node (node (lf 105014166282391) (lf 8264916047727113371672) (lf 105014166282391) (lf 105014166282391)) (node (lf 13893165191) (lf 9150404810258172526636) (lf 13893165191) (lf 13893165191)) (node (lf 15906726091) (lf 8707664920497642422284) (lf 15906726091) (lf 15906726091)) (lf 3457359)) (node (node (lf 128104447402121) (lf 1144001175226662940) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405532684431) (lf 8265006135112823734324) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194321) (lf 8707800032884510294036) (lf 16175194321) (lf 16175194321)) (lf 3441023)))) (node (node (node (node (lf 1335443) (lf 819738699561877528) (lf 1335443) (lf 1335443)) (node (lf 12684992683) (lf 13690830876) (lf 12684992683) (lf 12684992683)) (node (lf 132506252353743) (lf 9372080995515052818484) (lf 132506252353743) (lf 132506252353743)) (node (lf 112434676557187077582389300) (lf 103365502828586) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13758472325) (lf 1135014319756378152) (lf 13758472325) (lf 13758472325)) (node (lf 1098981675319574692) (lf 7527046288075924013086) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510321741) (lf 950340894631034892) (lf 6510321741) (lf 6510321741)) (node (lf 139105067245757) (lf 1044938478649671716) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10671546515) (lf 1117024659922944112) (lf 10671546515) (lf 10671546515)) (node (lf 8523341855) (lf 8264952085320225423400) (lf 8523341855) (lf 8523341855)) (node (lf 16443547845) (lf 747672308692598792) (lf 16443547845) (lf 16443547845)) (node (lf 3309863) (lf 15570108472) (lf 3309863) (lf 3309863))) (node (node (lf 417827) (lf 9150395792063801491480) (lf 417827) (lf 417827)) (node (lf 13893214411) (lf 139650057355316) (lf 13893214411) (lf 13893214411)) (node (lf 139104127639757) (lf 936852086116188174) (lf 139104127639757) (lf 139104127639757)) (lf 3375457))) (node (node (node (lf 10000375941) (lf 89620801110044) (lf 10000375941) (lf 10000375941)) (node (lf 12953428137) (lf 864791188308672540) (lf 12953428137) (lf 12953428137)) (node (lf 1531287651154952212) (lf 9372080996614564446262) (lf 1531287651154952212) (lf 1531287651154952212)) (node (lf 8523800691) (lf 127554087092280) (lf 8523800691) (lf 8523800691))) (node (node (lf 1171593) (lf 15033720928) (lf 1171593) (lf 1171593)) (node (lf 1107989974220062870) (lf 7084360459103108497438) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1843423) (lf 950357388916310052) (lf 1843423) (lf 1843423)) (node (lf 140204578824383) (lf 11140530214) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 720660063086346376) (lf 1116976278524887064) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 21475369022) (lf 9150503887250951602216) (lf 21475369022) (lf 21475369022)) (node (lf 1908841) (lf 127552476479496) (lf 1908841) (lf 1908841)) (node (lf 3178809) (lf 15570796648) (lf 3178809) (lf 3178809))) (node (node (lf 8412526037914533249156) (lf 8265060162915189489688) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344237589254090412032012) (lf 113263388508236) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826572574799) (lf 738671706507608084) (lf 69826572574799) (lf 69826572574799)) (lf 3244397))) (node (node (node (lf 7305658333200028598407) (lf 136352529055772) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100617462112403) (lf 1008918473160097820) (lf 100617462112403) (lf 100617462112403)) (node (lf 1826967) (lf 9150666030031676768320) (lf 1826967) (lf 1826967)) (node (lf 1693419988264583224) (lf 13154648132) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 3422724115) (lf 878307492667850806) (lf 3422724115) (lf 3422724115)) (node (lf 66524279119913) (lf 7600923336363444011038) (lf 66524279119913) (lf 66524279119913)) (node (lf 942183) (lf 134154580099188) (lf 942183) (lf 942183)) (node (lf 3195149) (lf 1062952877561839658) (lf 3195149) (lf 3195149))) (node (node (lf 10478164980977407000588) (lf 92369177608216) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 630853) (lf 123156845821996) (lf 630853) (lf 630853)) (node (lf 9150666052579048063144) (lf 1098966279404814348) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3424585) (lf 8707908152260916215888) (lf 3424585) (lf 3424585))) (node (node (lf 22542605918217) (lf 9372080980121890029592) (lf 22542605918217) (lf 22542605918217)) (node (lf 8117504253868195217548) (lf 139654083887216) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856946281) (lf 1044916484390191124) (lf 62129856946281) (lf 62129856946281)) (lf 3187075))) (node (node (node (lf 5033517067) (lf 1008913529518686238) (lf 5033517067) (lf 5033517067)) (node (lf 64325255864357) (lf 1144046255204073500) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827037) (lf 9298239990318203011150) (lf 1827037) (lf 1827037)) (node (lf 1007731) (lf 6567806592340562624548) (lf 1007731) (lf 1007731))) (node (node (lf 99516071190661) (lf 1144021520621748288) (lf 99516071190661) (lf 99516071190661)) (node (lf 139101174472877) (lf 9298239963929923944478) (lf 139101174472877) (lf 139101174472877)) (node (lf 8929278100447367282850) (lf 765699906710355976) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 104465550524466) (lf 3490077) (lf 3490077))) (node (node (lf 8191210140627843072142) (lf 98966247473176) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4765294601) (lf 9371864818334892130348) (lf 4765294601) (lf 4765294601)) (node (lf 16040943787) (lf 882808890453426188) (lf 16040943787) (lf 16040943787)) (lf 3424597)) (node (node (lf 15637749897) (lf 918826688060915740) (lf 15637749897) (lf 15637749897)) (node (lf 8781650092566125265038) (lf 9371810779537410097204) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1085498367919587536) (lf 130851816718356) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 107212987195422))))) (node (node (node (node (node (lf 1138821) (lf 711652308504789016) (lf 1138821) (lf 1138821)) (node (lf 94569476931722) (lf 1134999473395925020) (lf 94569476931722) (lf 94569476931722)) (node (lf 62127843434573) (lf 9371864822732938641460) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846315699) (lf 103365100175396) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624500363) (lf 1135014319085289502) (lf 13624500363) (lf 13624500363)) (node (lf 103915996995749) (lf 6641584558137745408030) (lf 103915996995749) (lf 103915996995749)) (node (lf 2056415) (lf 9372026976508780085344) (lf 2056415) (lf 2056415)) (node (lf 17114816755) (lf 846774597486788644) (lf 17114816755) (lf 17114816755))) (node (node (lf 98966248267908) (lf 1117004870861127756) (lf 98966248267908) (lf 98966248267908)) (node (lf 138551150149804) (lf 98967321215016) (lf 138551150149804) (lf 138551150149804)) (node (lf 7852630117) (lf 1044923083607834632) (lf 7852630117) (lf 7852630117)) (node (lf 3473695) (lf 104466221613112) (lf 3473695) (lf 3473695))) (node (node (lf 12953329823) (lf 123155503644696) (lf 12953329823) (lf 12953329823)) (node (lf 7046995977) (lf 9150666019036560490540) (lf 7046995977) (lf 7046995977)) (node (lf 68727060930667) (lf 7231979437793722482700) (lf 68727060930667) (lf 68727060930667)) (lf 3408215))) (node (node (node (lf 1409359877) (lf 927831143637172248) (lf 1409359877) (lf 1409359877)) (node (lf 12684992677) (lf 16912449564) (lf 12684992677) (lf 12684992677)) (node (lf 16174948557) (lf 9298023804341949300790) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028021) (lf 11409817642) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1215988393071165446) (lf 1008900885470511148) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 31339772796967) (lf 98966650126366) (lf 31339772796967) (lf 31339772796967)) (node (lf 761885) (lf 950367282910494732) (lf 761885) (lf 761885)) (node (lf 1139548161054703804) (lf 8707718976887310499876) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 6715326495144419672198) (lf 1144052856904466556) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 140200551833759) (lf 7084369471799921393704) (lf 140200551833759) (lf 140200551833759)) (node (lf 7047274535) (lf 1044909887320424456) (lf 7047274535) (lf 7047274535)) (node (lf 3309867) (lf 12752224318) (lf 3309867) (lf 3309867))) (node (node (lf 29140078370853) (lf 8264961083723387158552) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 131953610063926) (lf 1679437) (lf 1679437)) (node (lf 132507057627309) (lf 801728704534691860) (lf 132507057627309) (lf 132507057627309)) (lf 3514795))) (node (node (node (lf 13221798021) (lf 107214463729692) (lf 13221798021) (lf 13221798021)) (node (lf 1974445) (lf 1116992771199516700) (lf 1974445) (lf 1974445)) (node (lf 1540295950055555094) (lf 9298077853035035983936) (lf 1540295950055555094) (lf 1540295950055555094)) (node (lf 16712130791) (lf 107764757299268) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805682313) (lf 16644333688) (lf 10805682313) (lf 10805682313)) (node (lf 66524279136309) (lf 9150395795362336374814) (lf 66524279136309) (lf 66524279136309)) (node (lf 1585320401457348688) (lf 116011094655026) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9408965512754617893054) (lf 129753513033766) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 972865490711117960) (lf 86871619387416) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12953575585) (lf 9298167911833444024360) (lf 12953575585) (lf 12953575585)) (node (lf 7584161833) (lf 8707529812508821061644) (lf 7584161833) (lf 7584161833)) (node (lf 3522875) (lf 16376103028) (lf 3522875) (lf 3522875))) (node (node (lf 10847144904496058220550) (lf 8855364980474223640600) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130305886871749) (lf 139651667968076) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203907735783) (lf 765693304271880212) (lf 140203907735783) (lf 140203907735783)) (lf 3457393))) (node (node (node (lf 11342520455) (lf 139651063988252) (lf 11342520455) (lf 11342520455)) (node (lf 8929043885775664726162) (lf 1008919572671741980) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711950553) (lf 9372081002112122585152) (lf 16711950553) (lf 16711950553)) (node (lf 136905708437736) (lf 1071984265401319528) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12013756563) (lf 1144021519950659638) (lf 12013756563) (lf 12013756563)) (node (lf 66524279021593) (lf 8855355976573503766558) (lf 66524279021593) (lf 66524279021593)) (node (lf 1876163) (lf 1062965523690389572) (lf 1876163) (lf 1876163)) (node (lf 3326223) (lf 129753781469226) (lf 3326223) (lf 3326223))) (node (node (lf 1302559) (lf 8264898033328603856920) (lf 1302559) (lf 1302559)) (node (lf 125357547602052) (lf 7527082324569524437036) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449976939) (lf 90169349013516) (lf 7449976939) (lf 7449976939)) (node (lf 3391821) (lf 129757942218856) (lf 3391821) (lf 3391821))) (node (node (lf 31338833158153) (lf 864777994168942620) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695823) (lf 7527091336166825705524) (lf 1695823) (lf 1695823)) (node (lf 1657386792662171752) (lf 1062952876085444628) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3441021)))) (node (node (node (node (lf 1138823) (lf 10939990040) (lf 1138823) (lf 1138823)) (node (lf 128654337392778) (lf 1008900880973791260) (lf 128654337392778) (lf 128654337392778)) (node (lf 6510223437) (lf 9298167918430513791028) (lf 6510223437) (lf 6510223437)) (node (lf 8389566579) (lf 1098968479770247204) (lf 8389566579) (lf 8389566579))) (node (node (lf 42334217805837) (lf 810740302842593320) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322573477) (lf 8264898036627138740254) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728667) (lf 9372063014101892137072) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675347548) (lf 103365099323428) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3691175955) (lf 1080987063388209187) (lf 3691175955) (lf 3691175955)) (node (lf 4362592287) (lf 113260972589096) (lf 4362592287) (lf 4362592287)) (node (lf 15906709733) (lf 6125057697579801018376) (lf 15906709733) (lf 15906709733)) (node (lf 3195173) (lf 1540152) (lf 3195173) (lf 3195173))) (node (node (lf 15100813465) (lf 139648178307096) (lf 15100813465) (lf 15100813465)) (node (lf 1477237857080344584) (lf 105565196386356) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 62129722466349) (lf 114358605185036) (lf 62129722466349) (lf 62129722466349)) (lf 3539287))) (node (node (node (lf 4630618117) (lf 1080947480969371672) (lf 4630618117) (lf 4630618117)) (node (lf 15906349229) (lf 918833285130780700) (lf 15906349229) (lf 15906349229)) (node (lf 1990867) (lf 9150503894947532996662) (lf 1990867) (lf 1990867)) (node (lf 1135043461982863540) (lf 936846589766008882) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 13892706443) (lf 13087703092) (lf 13892706443) (lf 13892706443)) (node (lf 93696104703966975552176150) (lf 113260301500446) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101305037) (lf 116011094409236) (lf 15101305037) (lf 15101305037)) (node (lf 1139544861982818492) (lf 129753378816036) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1261021641035644936) (lf 810731499300290584) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 139650863194270) (lf 7600923341861002149928) (lf 139650863194270) (lf 139650863194270)) (node (lf 15638257863) (lf 936852085713534984) (lf 15638257863) (lf 15638257863)) (node (lf 3309875) (lf 13154877508) (lf 3309875) (lf 3309875))) (node (node (lf 88255274414894044026257412) (lf 7527136356769936703512) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 42336231399437) (lf 112163071557696) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298240007368016167116) (lf 936836693356052500) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3228003))) (node (node (node (lf 4764852231) (lf 107215269134364) (lf 4764852231) (lf 4764852231)) (node (lf 1974465) (lf 927847081589604380) (lf 1974465) (lf 1974465)) (node (lf 2023641) (lf 9150512907644345892928) (lf 2023641) (lf 2023641)) (node (lf 17114783975) (lf 134153036365940) (lf 17114783975) (lf 17114783975))) (node (node (lf 14027071629) (lf 17047249022) (lf 14027071629) (lf 14027071629)) (node (lf 31339772715033) (lf 7527091324072197799966) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709622460577) (lf 116011630624824) (lf 123709622460577) (lf 123709622460577)) (node (lf 3350935) (lf 9002812842170206535722) (lf 3350935) (lf 3350935))) (node (node (lf 2080595987) (lf 7526983234382605828120) (lf 2080595987) (lf 2080595987)) (node (lf 565315) (lf 9298275998224501112872) (lf 565315) (lf 565315)) (node (lf 132506789404841) (lf 801728703997820940) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440961) (lf 130854635290686) (lf 3440961) (lf 3440961))) (node (node (lf 819747502366670982) (lf 9298167903037351002136) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912724033677) (lf 138552290541646) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773452495) (lf 846774596413046804) (lf 140203773452495) (lf 140203773452495)) (lf 3252619))) (node (node (node (lf 756688309476966532) (lf 819744752982736926) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 31339638579237) (lf 1144027563506122780) (lf 31339638579237) (lf 31339638579237)) (node (lf 761931) (lf 9371873843126332932172) (lf 761931) (lf 761931)) (node (lf 136905574121688) (lf 15973220462) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 29139004497941) (lf 1080969474624847936) (lf 29139004497941) (lf 29139004497941)) (node (lf 1414197357364789290) (lf 9150512888952648220702) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 1892547) (lf 15839420524) (lf 1892547) (lf 1892547)) (node (lf 3408153) (lf 1062947375842525234) (lf 3408153) (lf 3408153))) (node (node (lf 10551960982613777367054) (lf 6641602569237720039448) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 843847) (lf 7527091331768779194412) (lf 843847) (lf 843847)) (node (lf 7181262891) (lf 7010528436916257636364) (lf 7181262891) (lf 7181262891)) (node (lf 3359055) (lf 134156257230956) (lf 3359055) (lf 3359055))) (node (node (lf 11342766245) (lf 1080950779503951900) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644900102929465358) (lf 9371765743541136310324) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194349) (lf 7674728321559367811092) (lf 16175194349) (lf 16175194349)) (lf 3359103)))) (node (node (node (node (lf 1204363) (lf 878300893584719896) (lf 1204363) (lf 1204363)) (node (lf 59926403964941) (lf 12080021532) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085573325) (lf 9372026952319524274228) (lf 123709085573325) (lf 123709085573325)) (node (lf 8389566565) (lf 1044926383753330726) (lf 8389566565) (lf 8389566565))) (node (node (lf 81000834017453136196747268) (lf 1008913530189774888) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 134702859460757) (lf 9371702681051725103134) (lf 134702859460757) (lf 134702859460757)) (node (lf 9224371956932425629850) (lf 950357387037261832) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050675347548) (lf 11006312484) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10671562903) (lf 1135030264486920288) (lf 10671562903) (lf 10671562903)) (node (lf 69823350956063) (lf 139649252048936) (lf 69823350956063) (lf 69823350956063)) (node (lf 16443613413) (lf 8560027915313891016712) (lf 16443613413) (lf 16443613413)) (node (lf 3162407) (lf 936856480001851448) (lf 3162407) (lf 3162407))) (node (node (lf 303139) (lf 7600869289869380583448) (lf 303139) (lf 303139)) (node (lf 5302231115) (lf 131953475846196) (lf 5302231115) (lf 5302231115)) (node (lf 110016824868412175078228012) (lf 130851279847436) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3490139))) (node (node (node (lf 10000343173) (lf 1135014318682636312) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 1116991671687872540) (lf 130303739076749) (lf 130303739076749)) (node (lf 186923151294484) (lf 9298167919530025418806) (lf 186923151294484) (lf 186923151294484)) (node (lf 2023543) (lf 12617777208) (lf 2023543) (lf 2023543))) (node (node (lf 9597722761) (lf 13691805772) (lf 9597722761) (lf 9597722761)) (node (lf 1107989974220161190) (lf 138549069316126) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 778319) (lf 14161182740) (lf 778319) (lf 778319)) (node (lf 14093884496544365527102) (lf 93469628776486) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1261038683667202056) (lf 927825091356753944) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 175926223028280) (lf 9371810772940340330536) (lf 175926223028280) (lf 175926223028280)) (node (lf 16040911015) (lf 8560145008904202862600) (lf 16040911015) (lf 16040911015)) (node (lf 3359031) (lf 13960183888) (lf 3359031) (lf 3359031))) (node (node (lf 6641602578041397330052) (lf 9150449835259330035736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 59928820162573) (lf 136352327729216) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007367613317292) (lf 1098966279941685268) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3342697))) (node (node (node (lf 13355835527) (lf 123158389325852) (lf 13355835527) (lf 13355835527)) (node (lf 63225610018867) (lf 1135012667535654940) (lf 63225610018867) (lf 63225610018867)) (node (lf 1728663) (lf 9150593972437638709312) (lf 1728663) (lf 1728663)) (node (lf 66528440393785) (lf 12751994942) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1712265) (lf 1080971125033140276) (lf 1712265) (lf 1712265)) (node (lf 35737953542169) (lf 9297978755151535980574) (lf 35737953542169) (lf 35737953542169)) (node (lf 1013431976714698912) (lf 116012436914256) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3211529) (lf 882808892466692138) (lf 3211529) (lf 3211529))) (node (node (lf 10671579275) (lf 9150296712871999160344) (lf 10671579275) (lf 10671579275)) (node (lf 1630403) (lf 105564659515436) (lf 1630403) (lf 1630403)) (node (lf 136904835899561) (lf 936836692819181580) (lf 136904835899561) (lf 136904835899561)) (node (lf 3547567) (lf 114362363281476) (lf 3547567) (lf 3547567))) (node (node (lf 1035927981061849222) (lf 9372026936926361485336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886822541) (lf 139653010145376) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144046262788374734) (lf 103364025581588) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3449251))) (node (node (node (lf 5033271307) (lf 918823944785068062) (lf 5033271307) (lf 5033271307)) (node (lf 64324987412517) (lf 1144037459110920220) (lf 64324987412517) (lf 64324987412517)) (node (lf 614427) (lf 9372062994310682837068) (lf 614427) (lf 614427)) (node (lf 1024123) (lf 8560036937906308562980) (lf 1024123) (lf 1024123))) (node (node (lf 3557007381) (lf 1135012670153392192) (lf 3557007381) (lf 3557007381)) (node (lf 11585104751532353863706) (lf 9298167906335885885470) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1925283) (lf 76974940848136) (lf 1925283) (lf 1925283)) (node (lf 3391773) (lf 1062952878098710578) (lf 3391773) (lf 3391773))) (node (node (lf 8191075032088930599054) (lf 8855211858086892765208) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1035941177349128326) (lf 9371765739143089799212) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726059) (lf 97865930522636) (lf 15906726059) (lf 15906726059)) (lf 3490127)) (node (node (lf 11342749833) (lf 11274616860) (lf 11342749833) (lf 11342749833)) (node (lf 8781650092566125297862) (lf 8855301945472603127860) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177961) (lf 127553281785876) (lf 16175177961) (lf 16175177961)) (lf 3473791)))) (node (node (node (node (lf 1597587) (lf 878301993096364056) (lf 1597587) (lf 1597587)) (node (lf 11611234445) (lf 13825064988) (lf 11611234445) (lf 11611234445)) (node (lf 15101206735) (lf 7527136373262611120182) (lf 15101206735) (lf 15101206735)) (node (lf 139104933028083) (lf 882798996190953514) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13758734477) (lf 1144021519011135528) (lf 13758734477) (lf 13758734477)) (node (lf 1098981675319574676) (lf 8264916051025648255006) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8389402717) (lf 950357387305697292) (lf 8389402717) (lf 8389402717)) (node (lf 139105067180221) (lf 1062952877159186468) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12282159251) (lf 1117024662070427760) (lf 12282159251) (lf 12282159251)) (node (lf 69823216672799) (lf 8855247895680004816936) (lf 69823216672799) (lf 69823216672799)) (node (lf 16443547813) (lf 8560036922513145774088) (lf 16443547813) (lf 16443547813)) (node (lf 3326247) (lf 1099008059235991608) (lf 3326247) (lf 3326247))) (node (node (lf 1351843) (lf 9297969744653746339864) (lf 1351843) (lf 1351843)) (node (lf 15772262603) (lf 105565330604086) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 12617629710) (lf 139104127639725) (lf 139104127639725)) (lf 3408225))) (node (node (node (lf 11074117765) (lf 107212987154460) (lf 11074117765) (lf 11074117765)) (node (lf 1417385) (lf 918834384642424860) (lf 1417385) (lf 1417385)) (node (lf 778263) (lf 7600977398250670227520) (lf 778263) (lf 778263)) (node (lf 8523800679) (lf 129753110380600) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026924169) (lf 15033172035) (lf 14026924169) (lf 14026924169)) (node (lf 9076653868811560468630) (lf 7527082316872943042590) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827023) (lf 116009483042852) (lf 1827023) (lf 1827023)) (node (lf 1148555360443678942) (lf 936852087726800934) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 7969714099905612644488) (lf 1134990677302804504) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 175926223028280) (lf 9298077839840896450600) (lf 175926223028280) (lf 175926223028280)) (node (lf 7584161895) (lf 720657313635139596) (lf 7584161895) (lf 7584161895)) (node (lf 3277113) (lf 1071986466303623276) (lf 3277113) (lf 3277113))) (node (node (lf 8412526040113556504708) (lf 8855355973274968883224) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100344827885064449117683724) (lf 123158993305676) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 69826438291535) (lf 846766899831537684) (lf 69826438291535) (lf 69826438291535)) (lf 3309933))) (node (node (node (lf 1122313) (lf 138546786885660) (lf 1122313) (lf 1122313)) (node (lf 133602945179827) (lf 1080976068271767580) (lf 133602945179827) (lf 133602945179827)) (node (lf 2023623) (lf 9298239982621621616704) (lf 2023623) (lf 2023623)) (node (lf 13872496543863466164280) (lf 1044949473497514064) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10109040946669330530323) (lf 918841538581725238) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 66524279119897) (lf 8855301933377975222302) (lf 66524279119897) (lf 66524279119897)) (node (lf 106994141370981130044981282) (lf 1728700) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 12617859114) (lf 3244301) (lf 3244301))) (node (node (lf 1279072873654468628) (lf 6641584554839210524696) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 6778626117) (lf 131952938975276) (lf 6778626117) (lf 6778626117)) (node (lf 1080992019110461608) (lf 10738565132) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3457353) (lf 127557308317776) (lf 3457353) (lf 3457353))) (node (node (lf 57727112241189) (lf 774706000279355420) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707800064226900869260) (lf 138555109113976) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856946257) (lf 1062930883168108564) (lf 62129856946257) (lf 62129856946257)) (lf 3219847))) (node (node (node (lf 11476770955) (lf 1080953531370700830) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864341) (lf 1135043453861691420) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810643) (lf 9372026966613175435342) (lf 1810643) (lf 1810643)) (node (lf 1007723) (lf 846770199440212004) (lf 1007723) (lf 1007723))) (node (node (lf 810731505810817156) (lf 1008918473160097827) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 139100905971885) (lf 9372026940224896368670) (lf 139100905971885) (lf 139100905971885)) (node (lf 1876069) (lf 801728703729385480) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 127555295051826) (lf 3522845) (lf 3522845))) (node (node (lf 8191210140077751713934) (lf 100065759117336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7047094343) (lf 8265069181109560524844) (lf 7047094343) (lf 7047094343)) (node (lf 16846250155) (lf 936852085981970444) (lf 16846250155) (lf 16846250155)) (lf 3473749)) (node (node (lf 1044928033423917192) (lf 927833887449874460) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8781650092016033906830) (lf 8265060178308352278580) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 134150351650836) (lf 7852679219) (lf 7852679219)) (lf 136352529055779))))) (node (node (node (node (node (lf 1204357) (lf 878288798956634136) (lf 1204357) (lf 1204357)) (node (lf 128654404575394) (lf 11543085084) (lf 128654404575394) (lf 128654404575394)) (node (lf 6510223439) (lf 9150512901047276126260) (lf 6510223439) (lf 6510223439)) (node (lf 9224480056519836713138) (lf 855774099891798052) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7453250302387237781643) (lf 1144003926154002462) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915996995733) (lf 6715371534432717832222) (lf 103915996995733) (lf 103915996995733)) (node (lf 1826971) (lf 9372063005305799114848) (lf 1826971) (lf 1826971)) (node (lf 17114816747) (lf 8707664933691781955620) (lf 17114816747) (lf 17114816747))) (node (node (lf 1237015) (lf 1135019269370642508) (lf 1237015) (lf 1237015)) (node (lf 1135012671898681516) (lf 100066832859176) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7315693605) (lf 1062937482117349384) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 114361826410552) (lf 3490079) (lf 3490079))) (node (node (lf 15100813471) (lf 131951596797976) (lf 15100813471) (lf 15100813471)) (node (lf 7047094281) (lf 9372026947921477763116) (lf 7047094281) (lf 7047094281)) (node (lf 62129722662989) (lf 8707718963693170966540) (lf 62129722662989) (lf 62129722662989)) (lf 3424599))) (node (node (node (lf 2483101701) (lf 1008895936929988632) (lf 2483101701) (lf 2483101701)) (node (lf 11611185293) (lf 17046683676) (lf 11611185293) (lf 11611185293)) (node (lf 16175079633) (lf 9371810780636921724982) (lf 16175079633) (lf 16175079633)) (node (lf 136905641205941) (lf 97867272749106) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1216014781350232070) (lf 1008913530458210348) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 93694038668630720082395158) (lf 100066161770526) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389369933) (lf 1098994316951322636) (lf 8389369933) (lf 8389369933)) (node (lf 1139548161054572732) (lf 104464611000356) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1253401) (lf 711652306021744664) (lf 1253401) (lf 1253401)) (node (lf 105565935550622) (lf 8264961092519480180776) (lf 105565935550622) (lf 105565935550622)) (node (lf 7449927719) (lf 1071931485487300616) (lf 7449927719) (lf 7449927719)) (node (lf 3326251) (lf 936856487249707076) (lf 3326251) (lf 3326251))) (node (node (lf 88255274414894044227608610) (lf 9150404799263056248856) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 44535388921925) (lf 136351656640566) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127590605) (lf 87970862792724) (lf 139104127590605) (lf 139104127590605)) (lf 3539297))) (node (node (node (lf 1006706695) (lf 100066497314844) (lf 1006706695) (lf 1006706695)) (node (lf 1581225) (lf 1135007169977434140) (lf 1581225) (lf 1581225)) (node (lf 1777875) (lf 9371864829330008408128) (lf 1777875) (lf 1777875)) (node (lf 16712130743) (lf 114361827065936) (lf 16712130743) (lf 16712130743))) (node (node (lf 1155209) (lf 16644595832) (lf 1155209) (lf 1155209)) (node (lf 35737953558569) (lf 9297969747952281223198) (lf 35737953558569) (lf 35737953558569)) (node (lf 1585320401457348688) (lf 950367285460631602) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195139) (lf 801734195918815274) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 6641539518842936737816) (lf 1269787) (lf 1269787)) (node (lf 12953559201) (lf 9371954888128416448552) (lf 12953559201) (lf 12953559201)) (node (lf 8121032745) (lf 9002677717688710758412) (lf 8121032745) (lf 8121032745)) (node (lf 3350935) (lf 107764890763326) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120682653817520134) (lf 9150512885654113337368) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713566560397) (lf 123159127523406) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192058063) (lf 846770198366470164) (lf 132507192058063) (lf 132507192058063)) (lf 3482023))) (node (node (node (lf 10268778629) (lf 878294296917508126) (lf 10268778629) (lf 10268778629)) (node (lf 1089970077883973778) (lf 1080977167783411740) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 15101272217) (lf 8265069198701746569292) (lf 15101272217) (lf 15101272217)) (node (lf 136905708437720) (lf 1099005863165591656) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 7748434236364146507923) (lf 918839888039215168) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94300641405253634983526424) (lf 9150503881753393463326) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1876131) (lf 14161576004) (lf 1876131) (lf 1876131)) (node (lf 3358995) (lf 130853293113386) (lf 3358995) (lf 3358995))) (node (node (lf 10551960965571011592206) (lf 9150341748868272947224) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1026932878448541828) (lf 8264952087519248678956) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315742795) (lf 846767998806310924) (lf 7315742795) (lf 7315742795)) (node (lf 3440973) (lf 130857453863016) (lf 3440973) (lf 3440973))) (node (node (lf 57728185999397) (lf 918821190502694940) (lf 57728185999397) (lf 57728185999397)) (node (lf 61028331806735) (lf 8264961099116549947444) (lf 61028331806735) (lf 61028331806735)) (node (lf 1657386792662138960) (lf 1098981673104474132) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3473789)))) (node (node (node (node (lf 1204359) (lf 10201096216) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 1080958476085461020) (lf 1417261) (lf 1417261)) (node (lf 7583965261) (lf 9371954894725486215220) (lf 7583965261) (lf 7583965261)) (node (lf 8389599349) (lf 11007164452) (lf 8389599349) (lf 8389599349))) (node (node (lf 9887652997285959254020) (lf 1008898681950502947) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 134702322573461) (lf 8855193846986918133790) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056395) (lf 9372081028500401651824) (lf 2056395) (lf 2056395)) (node (lf 1711436586065756268) (lf 1044925280483213348) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2080563207) (lf 1080987068958376032) (lf 2080563207) (lf 2080563207)) (node (lf 8523358271) (lf 123156577386536) (lf 8523358271) (lf 8523358271)) (node (lf 16443580645) (lf 738665109437841416) (lf 16443580645) (lf 16443580645)) (node (lf 3227941) (lf 882809985133166648) (lf 3227941) (lf 3227941))) (node (node (lf 123708011454617) (lf 6715425574329711493144) (lf 123708011454617) (lf 123708011454617)) (node (lf 1477237857751449608) (lf 112162266251316) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 68726792233005) (lf 127552744914956) (lf 68726792233005) (lf 68726792233005)) (lf 3359067))) (node (node (node (lf 2483200005) (lf 1080971123154092056) (lf 2483200005) (lf 2483200005)) (node (lf 15906218125) (lf 927840484519739420) (lf 15906218125) (lf 15906218125)) (node (lf 1728659) (lf 9298077847537477845046) (lf 1728659) (lf 1728659)) (node (lf 1117027414004498612) (lf 1044932980823097394) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10671480967) (lf 13087719478) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730989123407757334) (lf 123155906297886) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980386013) (lf 950367283447365652) (lf 16980386013) (lf 16980386013)) (node (lf 2089087) (lf 130852890460196) (lf 2089087) (lf 2089087))) (node (node (lf 1261038683667218452) (lf 819738698689249304) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1144019871287656606) (lf 8265006128515753967656) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15638257831) (lf 1044938476770623496) (lf 15638257831) (lf 15638257831)) (node (lf 3391797) (lf 1044949475376562256) (lf 3391797) (lf 3391797))) (node (node (lf 99517413531813) (lf 7600923333064909127704) (lf 99517413531813) (lf 99517413531813)) (node (lf 59928551710733) (lf 113262583201856) (lf 59928551710733) (lf 59928551710733)) (node (lf 9298240007368016167084) (lf 1044923084413141012) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3260771))) (node (node (node (lf 9597689991) (lf 112161125400604) (lf 9597689991) (lf 9597689991)) (node (lf 131954281644200) (lf 1008911876090232860) (lf 131954281644200) (lf 131954281644200)) (node (lf 1777815) (lf 9298086860234290741312) (lf 1777815) (lf 1777815)) (node (lf 17114783927) (lf 1540256) (lf 17114783927) (lf 17114783927))) (node (node (lf 1712269) (lf 864790095440904244) (lf 1712269) (lf 1712269)) (node (lf 66524279136297) (lf 8264961087021922041886) (lf 66524279136297) (lf 66524279136297)) (node (lf 1013431976714764496) (lf 127557509644344) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3514795) (lf 97867943788586) (lf 3514795) (lf 3514795))) (node (node (lf 2080595979) (lf 7600770210677578252312) (lf 2080595979) (lf 2080595979)) (node (lf 581699) (lf 9372080988917983051816) (lf 581699) (lf 581699)) (node (lf 136904835915945) (lf 87970325921804) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473729) (lf 134153170223166) (lf 3473729) (lf 3473729))) (node (node (lf 1035927981128999074) (lf 9371954879332323426328) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 130306155323533) (lf 131956428636256) (lf 130306155323533) (lf 130306155323533)) (node (lf 9372026984762366017742) (lf 8707664924895688933396) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3375481))) (node (node (node (lf 1138699) (lf 878301993499017246) (lf 1138699) (lf 1138699)) (node (lf 31339638579221) (lf 1080987063388209180) (lf 31339638579221) (lf 31339638579221)) (node (lf 1007709) (lf 9298239989218691383372) (lf 1007709) (lf 1007709)) (node (lf 2056315) (lf 16375873652) (lf 2056315) (lf 2056315))) (node (node (lf 1946361877) (lf 1080971125838446656) (lf 1946361877) (lf 1946361877)) (node (lf 1414197357364789274) (lf 9298086841542593069086) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 1892515) (lf 16376291444) (lf 1892515) (lf 1892515)) (node (lf 3424537) (lf 1098976173398360114) (lf 3424537) (lf 3424537))) (node (node (lf 86441664369572064459407374) (lf 6715389545532692463640) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 581639) (lf 7600878308063751618604) (lf 581639) (lf 581639)) (node (lf 16040960235) (lf 93467883945996) (lf 16040960235) (lf 16040960235)) (lf 3408207)) (node (node (lf 11342766217) (lf 1116979577059786780) (lf 11342766217) (lf 11342766217)) (node (lf 100949364644900102929432590) (lf 7527136372163099492404) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192074449) (lf 107762072190996) (lf 132507192074449) (lf 132507192074449)) (lf 3383707)))) (node (node (node (node (lf 1335435) (lf 819738698689306648) (lf 1335435) (lf 1335435)) (node (lf 59926403915789) (lf 12214255644) (lf 59926403915789) (lf 59926403915789)) (node (lf 132505178595533) (lf 9298276004821570879540) (lf 132505178595533) (lf 132505178595533)) (node (lf 8389566517) (lf 11141382182) (lf 8389566517) (lf 8389566517))) (node (node (lf 9887797121271134789636) (lf 1080956280485314600) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 134702322458773) (lf 94568603549726) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810525) (lf 116007603994632) (lf 1810525) (lf 1810525)) (node (lf 1711436585663037532) (lf 882808892064038948) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10268893319) (lf 1144037461594194016) (lf 10268893319) (lf 10268893319)) (node (lf 4228309023) (lf 6715425583125804515368) (lf 4228309023) (lf 4228309023)) (node (lf 15906676933) (lf 8781388844198808289288) (lf 15906676933) (lf 15906676933)) (node (lf 3211559) (lf 13153894456) (lf 3211559) (lf 3211559))) (node (node (lf 319523) (lf 8264952076524132401176) (lf 319523) (lf 319523)) (node (lf 7181295691) (lf 136351522422836) (lf 7181295691) (lf 7181295691)) (node (lf 139104396091627) (lf 90169483231246) (lf 139104396091627) (lf 139104396091627)) (lf 3539291))) (node (node (node (lf 11074084997) (lf 1144003925751349272) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884109) (lf 1135006070465789980) (lf 130304812884109) (lf 130304812884109)) (node (lf 186924762103828) (lf 9371954895824997842998) (lf 186924762103828) (lf 186924762103828)) (node (lf 8523817079) (lf 104464342564920) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805698701) (lf 13826023502) (lf 10805698701) (lf 10805698701)) (node (lf 1107989974220161174) (lf 139648580960286) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1040479) (lf 14161510560) (lf 1040479) (lf 1040479)) (node (lf 14093884494345342271550) (lf 1044926379994841126) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 88520954912905) (lf 1008889885857382424) (lf 88520954912905) (lf 88520954912905)) (node (lf 175926223028280) (lf 8265060171711282511912) (lf 175926223028280) (lf 175926223028280)) (node (lf 16577781927) (lf 7674728314962298044424) (lf 16577781927) (lf 16577781927)) (node (lf 3506487) (lf 1062977068025610344) (lf 3506487) (lf 3506487))) (node (node (lf 8412526040113757855906) (lf 9298023787849274884120) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 59928551661581) (lf 138551351017536) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 10738630676) (lf 1957999) (lf 1957999)) (lf 3178861))) (node (node (node (lf 11208417415) (lf 131952334995484) (lf 11208417415) (lf 11208417415)) (node (lf 7717969971) (lf 1144019866924613660) (lf 7717969971) (lf 7717969971)) (node (lf 1827015) (lf 9298167925027583557696) (lf 1827015) (lf 1827015)) (node (lf 66528306077753) (lf 936856485370658884) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1712289) (lf 1116999922052169780) (lf 1712289) (lf 1712289)) (node (lf 66524816023605) (lf 9371765731446508404766) (lf 66524816023605) (lf 66524816023605)) (node (lf 1013431976446263456) (lf 127557510332520) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3293449) (lf 936852087995236394) (lf 3293449) (lf 3293449))) (node (node (lf 86871821664394) (lf 9297870665461944008728) (lf 86871821664394) (lf 86871821664394)) (node (lf 1663171) (lf 112161729380396) (lf 1663171) (lf 1663171)) (node (lf 136905372803241) (lf 1044923083876270092) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375433) (lf 127556503011396) (lf 3375433) (lf 3375433))) (node (node (lf 1384489) (lf 9298275989428408090648) (lf 1384489) (lf 1384489)) (node (lf 130306960629901) (lf 136355548954736) (lf 130306960629901) (lf 130306960629901)) (node (lf 1144046262788341966) (lf 882786895388934164) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3506553))) (node (node (node (lf 2885804043) (lf 918841536971112478) (lf 2885804043) (lf 2885804043)) (node (lf 64324987412501) (lf 1117024657037197340) (lf 64324987412501) (lf 64324987412501)) (node (lf 1007643) (lf 9372081008709192351820) (lf 1007643) (lf 1007643)) (node (lf 8523833451) (lf 8781397866791225835556) (lf 8523833451) (lf 8523833451))) (node (node (lf 83417800140907063963435012) (lf 1135014321366990912) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106115557138605) (lf 9371954882630858309662) (lf 106115557138605) (lf 106115557138605)) (node (lf 1990851) (lf 738678308946083848) (lf 1990851) (lf 1990851)) (node (lf 3440925) (lf 1098981675117740082) (lf 3440925) (lf 3440925))) (node (node (lf 8191210140627843104918) (lf 9150359763266782461976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5436399685) (lf 7600977387255553949740) (lf 5436399685) (lf 5436399685)) (node (lf 16846282987) (lf 103363488710668) (lf 16846282987) (lf 16846282987)) (lf 3375445)) (node (node (lf 15637749925) (lf 819747494782369820) (lf 15637749925) (lf 15637749925)) (node (lf 8191291231262545068174) (lf 9150449850652492824628) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175177937) (lf 9003074038853966594068) (lf 16175177937) (lf 16175177937)) (lf 3506559)))) (node (node (node (node (lf 7158066364012550996100) (lf 878307490654584856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906218155) (lf 15033171996) (lf 15906218155) (lf 15906218155)) (node (lf 16174948559) (lf 7600923349557583544374) (lf 16174948559) (lf 16174948559)) (node (lf 136905641320629) (lf 1044928582776586282) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 918828891447050372) (lf 11544059948) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1098977826827436180) (lf 8855211861385427648542) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510321693) (lf 116011094343692) (lf 6510321693) (lf 6510321693)) (node (lf 139104664527037) (lf 1098981674178215972) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10671546503) (lf 1135039060579942512) (lf 10671546503) (lf 10671546503)) (node (lf 106115691372703) (lf 9150395800859894513704) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369543845) (lf 8781397851398063046664) (lf 15369543845) (lf 15369543845)) (node (lf 3162411) (lf 15838576696) (lf 3162411) (lf 3162411))) (node (node (lf 1368227) (lf 9371756720948718764056) (lf 1368227) (lf 1368227)) (node (lf 13758980235) (lf 112162400469046) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091621) (lf 129751902421006) (lf 139104396091621) (lf 139104396091621)) (lf 3440993))) (node (node (node (lf 13221601413) (lf 107213658325020) (lf 13221601413) (lf 13221601413)) (node (lf 16174653609) (lf 927841584031383580) (lf 16174653609) (lf 16174653609)) (node (lf 974919) (lf 8265060184905422045248) (lf 974919) (lf 974919)) (node (lf 8523800631) (lf 134151156957240) (lf 8523800631) (lf 8523800631))) (node (node (lf 1319055) (lf 15033983072) (lf 1319055) (lf 1319055)) (node (lf 35737953558581) (lf 7600869293167915466782) (lf 35737953558581) (lf 35737953558581)) (node (lf 2089183) (lf 1004407181514620964) (lf 2089183) (lf 2089183)) (node (lf 1148555360443547838) (lf 1062952877293404198) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 972865490711134356) (lf 1143997876691763224) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 21475369016) (lf 9371864816135868874792) (lf 21475369016) (lf 21475369016)) (node (lf 7584161893) (lf 6567707499954620760076) (lf 7584161893) (lf 7584161893)) (node (lf 3359035) (lf 1099008064067895404) (lf 3359035) (lf 3359035))) (node (node (lf 30239321546759) (lf 9150503878454858579992) (lf 30239321546759) (lf 30239321546759)) (node (lf 100344827939109294114947084) (lf 131955086458956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503521126143666995278) (lf 9002749779680795328532) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3342701))) (node (node (node (lf 2751668233) (lf 138549404860444) (lf 2751668233) (lf 2751668233)) (node (lf 133602945163411) (lf 1117004865827602460) (lf 133602945163411) (lf 133602945163411)) (node (lf 1630359) (lf 9372026958916594040896) (lf 1630359) (lf 1630359)) (node (lf 1693419988264484920) (lf 1062963872007028816) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 10403094675) (lf 1008906383028650038) (lf 10403094675) (lf 10403094675)) (node (lf 35737953443865) (lf 9150449838557864919070) (lf 35737953443865) (lf 35737953443865)) (node (lf 1892581) (lf 1827004) (lf 1892581) (lf 1892581)) (node (lf 3293453) (lf 8707718980185845383210) (lf 3293453) (lf 3293453))) (node (node (lf 1279072873654468620) (lf 7084306412609045069848) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 125358017388738) (lf 136350985551916) (lf 125358017388738) (lf 125358017388738)) (node (lf 1117020816129425576) (lf 6567779557548658819084) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3490121) (lf 9003074071839315427408) (lf 3490121) (lf 3490121))) (node (node (lf 31338833174537) (lf 10603446300) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707854109071898132620) (lf 139654620758136) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856913489) (lf 1098959680723943444) (lf 62129856913489) (lf 62129856913489)) (lf 3375485))) (node (node (node (lf 10403045515) (lf 1080971123556745246) (lf 10403045515) (lf 10403045515)) (node (lf 64324987297813) (lf 1144050653250650140) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810635) (lf 9298276019115222040654) (lf 1810635) (lf 1810635)) (node (lf 17114833147) (lf 7010528450110397169700) (lf 17114833147) (lf 17114833147))) (node (node (lf 83572884127876) (lf 1008918473160097859) (lf 83572884127876) (lf 83572884127876)) (node (lf 105565801316524) (lf 9298275992726942973982) (lf 105565801316524) (lf 105565801316524)) (node (lf 7315726437) (lf 87970057486344) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 9003074055346641010738) (lf 3359007) (lf 3359007))) (node (node (lf 10805829785) (lf 105563317338136) (lf 10805829785) (lf 10805829785)) (node (lf 7047012361) (lf 8855446056262632734764) (lf 7047012361) (lf 7047012361)) (node (lf 15772246187) (lf 1044938477039058956) (lf 15772246187) (lf 15772246187)) (lf 3490133)) (node (node (lf 3020251147) (lf 1008898681950502940) (lf 3020251147) (lf 3020251147)) (node (lf 1712209) (lf 8855355988668131672116) (lf 1712209) (lf 1712209)) (node (lf 7986896947) (lf 747687708834709540) (lf 7986896947) (lf 7986896947)) (lf 107212584484888))))))
set_option maxRecDepth 524288 in
private def p32119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a8a816c513036d3fee0a48671063605747fd902ca1af3fec3f650d589820c7c0d4804f02f506a6260831f20f206a40a9801ea17b19c485e8f72a1a7127c26450d184a20ada867c7510f4a1e8c26450cd899204243d381690e131d5438450cb9c6a393413d8e04a19312b421184d0a18f124c35350c5893e132409790c38f3e43063ea86eea17f16247b650bd9f16416a85dd00702d142e63f187e10d2542de33890b2a16b1d243a887ef0f4a1bfc3d1816908e21322859c31320ae417a84dc4b7093e426a858c4bf064605dc24986bea0f741ec37f50af8d0e1a1427d50ad802a027a855c42d0d0a181a834c4b3081a131a383c70720d20cea854c1112099429e3a4833aa14b14342d750a38112057a850c7a50f45427e2b785eb044142760708260a13741b426450998296057284bc15d212b403c3764ffd829204247fe8168a1273e4c097509182124132847c4af0d4d40662a890188cdb14a4286866ca11b187c31384faa107190c25f861d0c4619fc841508b81de409a844c50f0c61421e33a8690a10b094c77950838d7a42062e085c509f541fe234813ea0fb0b0c1555075896e41d283dc7ef0f3540b625b902ca0f3130418f9077824205da83ac4c90f361fbc816c6ff0fda40b2839c469202d406e25b901aa05f12ac817507182aa02ac0ba506785aa419a39cc7550e7141be7bb906d867241ae3d190698f4a1d42833c10901e204bc37586ed0fde1f8c37f877902d211c421b505d89324172832c79b20c71fbc3f6506189621684354505f896e18fc18986b2a0bb03c481d505b896e18fc18e86b2a05f0c5481750598d66415e3f687ef20ab1d2419c501b893a406c800505382a219d425c811104a60c5c17787410fc61c040b450518c7e0c4c81b5029897640a2827c7e30fc1413625c830d02a205a2825c7e50ef610da824c79d1eed411e3bf87a50fd21a42822c39120871de43acc7e30eb14106348903f9f2e3dda811c46920451dee3ea877aa07b129481dc43720733e7c7bb5037896e19c480086b3206b1f843f187f0a06710dc09790318ef21f8c376502f896e19c480087e10fc61c043f8902d82d2110c359502b8ef21f8c380502988ca4032813c437204b1dec3ea86f702b9408e0c09021822a04fa80fc5290d794076348901b89923e5e7cb87e0a033190c25f854b09f61a1c2e086bca02f046409f50158c3a188c27d50138f4a1c1a808cf9902b9403e3f186f4a01b12bc269500b8f461e943eb500986223e04803c339200b1bfc3f78748a007046432782b6a00319c43484fff82923e047fec15d0dfe3fee3f786f2835305540bb4031806206a229bc5390a6e118a7fcc57b0ba13fde32786be9feb13d4274805103a13fce286855a844314342d8420b834201f4110820a844715d403e822304150f8e041849483ab14d42bd83e303a93fc6077896a9fdf15d41034fe783463f9a7f6c56b0e213fae29781f11f911336225844d09993fa629485d09fcf03841478fba8e2301dc10146e98dd21f043884fe5810208221ebc7150e150f261e483d709293f8e10e807d040916562b485949fc308741054fdf80e602527eec30d06162ae27edc071011d3f66287855c8cdb17ac2ae46658cca11343364fd78ade16ba36dc7dd0db53f5625886a69fa71c8c1f98fb68d8f1b1c000436786a60f541b34fd1833a010414881bc8f9b0f441e284948e531f6c39446f182661b4636886f08e57123c1ef46ad8e561f3439146a58d4a12043564fcf86a60d9a7e6c05908c53f2e294855c8463067401e823103693f2602981d09f7306747dc47bf89ba1c5c3ee87aa8d9b1b343df47158fb61c5238cc19d008a147c0dd46c98f6e164a1f9c6c90e3101561aa805507e614cc1ba45738ae215cc24a47218e2e1f743904fc183da06747e481b909be13847e04fc9800600140e884e904113f1e2ba82088e771ca43ed873a9f8b1c7c36c436386a6011428f83629f870d4c022851f06c91c7e3ed871e9f8307441f1c00d04110f761f1847f07b93efe1cf83de8dbf1e6436f4fbd833a011428f81b88e1f1eec2bfc7cd0e1d02162bf808504153eee30082669f7314743008267000e06f23d6c6c90f5a13722dac57b041116ce2d984e10b693ede0cc804b03893ed63f786fe9f6714442ac4fb1888a1c0c3ea87869f5f1804146862e9eb7103c2a08f5a9f5b012429281c49f5702042ba820c9f531f4c3ea874c899b12ec26686bd091e0fd23aec7c70eb92a464a9854112a9158e2b18a910a822a3a2b1c5450a8e2be22b0c56309be15827d3c4bb08ca134a651c4bb082a0e6c1fb4ca19942328c2314fa58afa08227d0cfa10b9d3e8e0aa801e9f4315e42bb84949f3f1e747cec7e30ef1056e0ad8f9b8ef61f5437b4f998dea3e5e3f1879c8eeb0e541dd46cf8d9e1dd221ec443087a1aca7cac60504cd175e2bd820c8bab175c27485d49f271bfc3f786ea9f23193c1964f8f88d2050a7c6c6b31f171c1c3d287f6828b052c177413b828a113c09d4f898a4215ac2df4f878236054c0be4f858a1e15627c1c2d70671166e2cd85a709f53e0625c81491ef53dfe12982aa9efb094c1414f7b86223dca7bcc5df0bba3cda235c46b086d3dde259849909913dd67bb8f7518460b0c5fb4f77936a269c15f899a9eeb0b541648be89ee704440b44f7181c209927b7c1950351) (ReplayFast.packedGroup 6 0x1fa43b5c7a50ed5471e25591c6a39f1dfc3f451cd8c12199286cc4bb21b11d663ac8764a39705742188388a39304640a051c78d2203d482551c58c86199c335861f2031470e8218388a383442432e51bf8b123d028dec0ab015e007a890c4ab224145e6172805f0a8e45e28ddc4ab22cd132625984c8a3730b3c31c865aa36319d480e51ad8c6e19c42558611234f1f8434851a58fa219628bfc4b9021205a27c9c4a51f2545f62039170a267104c2f3509b85c2202a816c19d205917fe2ff824e96fb12bc8a948a38a861bfa405c4b32265202632f844321e51e8e074813e8deb0c3437f46838d061a0427d46ad8ea21e943d18f768bff2d5458186f50d5a11a42ff82df12d517fe37a86ad08d22d542328b03114617fc58184690cfe113422486bd093e17042e2814b10162024332844d089217c435e475b8faa1d6a5b9c0ef21323e6c21a48098c1240548458808914725cc450c05f05be467a2ffcb7305be17fc4bc46ad96aa1bd43568b0316fa19fc32184bf0d7a0b4c33386250c3a188c45088a321012df637a86ad0c8646645be480ba34a202a5bec2ff1e192de62cf91b08ddf1bbc3ea874d06712dce2ff91a68d5b2c0c5aa86ad22fe2d6a452d17706691bd65818b550dea426c5b988a522fa46944b548a58cfe113422486bd0b9216dc2338b81114a229c5be8547096a0dac8d68b7908020e541ad83e9236f46241c451ad8cfe12c48d651b58f4e46ce84c86fd8eaa1bf284dd09b22fa469c83b91a512ed469e4bc91a580be467e25280ef026a425484c509b88ce1ab48d24f9381de426237acb0316aa467c8be86f521362dcc8bf8a9d12e6017c08481331f26413284dd09b234d1bd65818b55236619fc37a90d316b546ce5818b55233e426c8d290d3895e43aa84dd17d21a62e24187909aa1a712cc86985ff0f461e7c4bc87a50faa017c2a387d70dde45e68bc8132a363165c27d51a981d242628cfd1a9097e467c0c6900ca33f2c0c5aa919f16b546be14a813ea35b168483086a305fe46ae3108629210146a65818b55233e46a283bc4b720ed46a65818b55234f46948bfc4bb095e45fa83bc67920ed46965c08b830a8e0b8431b8679061e468e32f87cf0fdb1fbc25b87ed0d65468625d900ca33f1ab45b9c67f0deb12cc8d086350dea0b848698547233d1bd68d0864f16e60c2c37a51a1897e1afc18486f5a2be1e8c3d287510de9457e25990d28deb45d45af46ad96c617fe0a5849f096619e418784c90f361e743d187ef0fc61e9439f87ed0dea1d4417782f120be1acc35a909902be457c0cd80db0bfe15ac03982030d5a09628cfd00b0cbd46762d086a4a337191c8ccc6250ccd465e33c84b7063218fc359518f893e19e40a5918ea32b191c33550e78cf20c6487351938c4a1992875c4bb030e43aa8c8c679231f0c6c83a518d859e18e432f518b86b60e427fbc4c1064a3fda8c4c76d0ead461e04d801ea30b03b425291838c2640ca8c0c4bb22ff109c267517d85c20b7c4bb517b81de40ca37fc4b9067a1d243a687ef0faa1bfc3e9816922f3110c32f5177a01e1d2a8bac2e1067945ce1ad8f56a2e30dac1c75027894a409a8b7c2c7067945b62348666a2d7067414d51698cd614b4231516781ea409a8b2c6430ccd458e1ad8388a2b303d40ae429d8536456414e46cb8e5a000600087990d95458624f8149219b12e4866515f85a60ce22dac1a10b6945761708e409ee712e418e8f72a2b707ac68c5159808206e28abc45f02791dfe3d2877ea2ab158473451538976119c0c684d292db0b7c169896c8edb1fbc3b65151895e453e25d818308ce134a7e3c1a11f8d453632190830cc642ac80c514b88ee11bc0ae5149825e451e860874ca28b03d430984a5086d450e3a9833e8f8b1f1c3e25141889e1184333513f89621684351513d8c8a152c331513b89621a8a89cc4bf0c861afa89bc0e9028e057289ac115098205fc0ba8143027e02ac07c9106a267434c898c7a30f4a1d4419f512f81de057285dc4b921751f8632d82b5856a1f82896c30d02120ce4802904ca22b3e0c88a912ba09e1d2a894c679224f0c6c7c6c4b71f19449621b9123a212196a82cc4b720b14486077910e8f5f052c3d7511f8c121a9288ec39b092943b6259849d0ce243b288dc31b1ca91de62518778a23303d42528613204d0ad63f187d085670acc23082b4a22f1bec3d287e88ef319c431b860f0ef1445633a91138c221a427c6cf8d02d1444632790f5897e43d2887c60f086d4436255860f211541de31b830f20b111ee241847b20ed442e25d90ea8ef310dc3bc877f0fc61e943e887f10fd2196435885db0d1944267ce87d0a20f019c031801ea20b184c32d50378c6e40da80ec4b3093a40723a0c7e30e81440e1ad84328e6b1fbc39a51018fa2196a87fd0630f9d43f61b587838fde1e0c22250a98c92193427d5007a00e42a287dc47720b51d4e3aa8752a1f31fd43b9c7c70ee543de2d0842507bd43d633f86bea1e703bc09750bd89720c7485e50f18c22196a7bfc639058a3dfa877c4b30c7219e418c90ed8d66419426450eb884e1352874c30b0671439e1298144a1cb150432f50e388261312870c52f0ab9437e20f83faa1bb191c33350db8ce2416a86cc4ad0842133a3e0c55121b213ea3d7c0ed02b91cf639e84dd0f821eba86cc5970d06)) (q (ReplayFast.packedGroup 6 0xfc1b052ad88c204fa955c49107bd4aa62ab9192a54f146c1b2516786d6459a952c4692547155c33552a1893210341ad9210a53f02c400f529d8aae199294dc3650a2e0f7a94cc54723194a5e93086aa8d93137436445678ace1e2a94ac6430cd51ece3d98548a52741ec2635291a03e1572947c06b02754a3633f928b8c861af2944c06b02854a1e2c186a2a50b112c22f8140a507155427d528188d2050293fc461028549f608a8142a4f70ffc2635279862e05448f452778ade16c293ac32502ed49ce3b987f50d6d41161ad84a1208a10d2938c5b70d6149be18d917ea4db00fc7e7526ba39e1a32934c4b7021618fc3b087f70d6143e61f490f90d61499e2308176a4cb1d6c1c55263894603c430b8436a4c3123c1f0525f8c9e0c94362520182a2480292ec671249718dc925525b8fe6042c3c252598c12199a92bc7730e0949560789032a4a71a0c24a52518cd214ec1c7524f85ba04bc926c4430cb5492e2dd86b0a493123c1ef83d9007e0d92923d031026949168a286132245181e325825d0c0d490e1f4924188e61ac287dcfb520c643ec7b9523f888a1d741c7523d8fe2413c8f851ad85ba46b291dc671247318dc3585237802a03f291ac50f1f0a48ce275862aa4630e44821d0430865039e08e80e6a45f10c432c522d8cf248ae31b86b2a45300e41b052278a2a16ba912c46509ad419e0919066a44711942674167821205240b352218ce21a3290fcf9f0865487624f84c90292486e3cd8fb502cd486683284c8a42f10d47ce879d099148561ad84350772484e3b4877ca3fb126430991fca42310d47ce879d098d470e250835b238610d2367c3e90bc61b3c3e4475987121d641dc520f81be05d2906c11b003d482e31b92098ce21aca903d14b0d2148161ad8e58a4071e143f986b881cf096c073463387360fd2316c63309c618b2880c60f094610dc8198f9d08864402900c679062e3e328ffc47507d547f62638f9f086d47ee08d80e6a3f31e0c3bb51f781420faa867c67f0d811e4e25480ef21e60d6c867478780021e4a32ac6550f0d47d632786bea3e7176c1f44809a1821e5c40451f18956421a8f6d1ed0cb147be022851f037947b621f8388a32319fc35e5167872a0fa286fc37f0cbd43561cd83f6a19f40c421a50c58b760fa285ac51106bd025e38986df012d422e32386688dab1b1c36a44c5859a1312833c11d003d40ee20285891ffb0ee41f4876d0ec51f062a587c09ff711a48e24fef894a459a0d4c12103513f8609090d49f5b12ac7fd47ef896643123f1c4b321691f7625c8ffc8fb7129484547d58966433a3e9c15123211f1e24c903a8f8712e483347b9857e3df23dac4bd21bd00c628580308f6312ac80047ab833e3fba3d4c1a11fdd1e960d08fe08e23065c38841d5834207523aac1e31f5905ae25c816a899712cc2654259833609620e2c1970389070e0cb81c28407066410141a7832a069a0d6c19503590fae25a83ea8d6712dc359416f897205ba0b3c4b902cd05b625c816c8d6b12dc35a46b1896e1ac235cc4b70d710fbe25a83ee87d312d41f443ed896a0fb20d5c19503551d163aa87448e671d54399478d8f4a1e323b0c7a50ec11bee3d286fa8ebf1e943af47918fba1e42363c7dd0d8d1c363ee870c8f331f743dc47698f8e1da23c2c7d50f091e5e3ea87d28f131f8c3c447658fc61d92397c7e30e5d1e2e3f7878a81bb1fbc06e473f8fde1cfa3a3c7470f851e563a387b48dc71e6437146d78f321b5a26ec7db0f5213723c9c7b109b91e463d584dc88f31e5c23c478f8f2611e23c6c79508f11e2e3c784788f131e4423c44458f1211123c3c78d08891e163c384448ec31e2c22246e78f0a11121ccc7610731037637380dca3d718dc893c67902a2449a0e3c197038d438e25990e2a3d304440b4c4b902d1131e25984c6a3cf04540bb46b7896e1ada7bdc4b91ef5407e25f901ea19312ec864519588d246528f2c191221542760d1909ca01b12fc8064fed83323fb27f2c1a11fc93f260cf8fc89f5706847d54faf8a3a3eba7ddc1a31f753ee61468fb89f4b06847d24f9583463e522ebc1a10bad06f60ce81bc837706740dd435f86a60d7a1b2c35306c9181e216860681cf10bc07341b7833a06da0dcc19d037106d60ce81b483a7067c0e942058342081226ac4bb09a9134e25d84d289a312ec26844cf8976133a0e8c19f03a1073e0cf81ce839b067c0e643a386ae0e8a1b0c35306c10fde25e83f689af12ec26b437586aa0dd2106c1a10419081e0d082068413068410443f9897a0fe21fac4bd07e90fee25e83fa87fb12f41fe46c5897e1b1235ec4bf0d791b0625f86c084cf068c1334269834609a2132c1a304c909860d1826084c7068c1314f7183463dc28f1c1191f1d05ee260817a82eb13040ba4177898205da0bcc4c102f11afe25f86be8d8712fc36151398cfe44e28f0c321222142ae32490aa844706841114feb833e3faa042c1a101093f0610c8fc09f0f13047c3513d8cce199489e86410f81477e34386850b8a4064846866482fb13040be51dd9d2a3c6c0ee8ebaa18716cc2c48e6a898b042c2598133218613128edc39b07bd407e326901ea3b319fc7fb518381e2460a2cbc5972151475e13e827f1d1941c62609070a38f185c8e351d5895642628ddc6172375474e0a490bca3a3) (ReplayFast.packedGroup 6 0x9040c5932c9f5f3ebc77c53e79afa3b5c10a8f30a7cb02e406783f6a7c7001400a80fea7c3000c00780fea7bf150448853dd82ae12529edc5190371242e4858413081a240a485c90f0812242a9ead3d51d963c929eacecb27aa4f661748edca7af06040bb53d58cfe1b041208e06a7a74f3c74653d1882a133a9e7cd8304223b729e6c18f23414f2e28e81b69cfb085c73e53c9807a06d29e3c0ef13354f161298ef0a787381c3604ecb868e3b2a982c14b1fdd3e667cc815e9ddf47845c54ecba7860bec33f86c11c0e3954744c2e91c493a1e1368e0e9cf73b4c1368e809c0f15ec10347afa60a1eba6b9ce3704da381a6b4c1f50369357e6b48d5f042608446b94d5f9d0e08546af4d699d9639ec10b8d689d0700540814db99d063bbc744827d1b713bbe13d82791ba13a0e7778dcb04fe3a0a9e1d1e105f2181471943c98ade0f240ab817b0166174a8e0c61323814f0628c81b6a77f00ec0814163895202340b0415982b211c40b153bd8936131a9ddc323237941a624d9068a77313b427985d2a76f13842e950fba1f61322156c19703360ab25b5cb6b0b1616245b24b6b980616345b553b5893a131a1f4c47307d14ece83186b08ed70e542dd83bf0ed61ac29d8d09523a9181613186050c061afa87fc65b21fe1ac29d7c45f023e0fdc9d6c3a1003d4eae1fd83f908be12440be51bda73e46f2222c773088946f68de8fa3a73e05ec0bc811f1f454d8e01e9362a75319e49b253a7891e0f628f4d2f323d14e961b980b107ed4e8e278862ea74318fc876539f82a6046c0bb51fb82a647ea9cec01504114e6e25885ab0d511cc68a280f50e614e6612989a88fdf042c3f7539782a612527bfc5a30d511cde7bf873724f14e5608581091571483608f920ca18b103c1ca836b218947ce207839523e648529bfc4ad26fd4e4e61c861717d1424e07781492125439e87387410fe2465a9c8c41d09a9499e93384d3271f113422790b08ec31d8432f5267890612041919267271b0c8c35f538b8b6e1af287ec4b521f94e263079122a69312b49a453878c1e39ba91fc4b506d648fa9c2c41d0ba547068e08436a70703bc6db517b894a042c8bd5381829245fa9bfc42309a94df62c4937b8cea1a4a9bcc35b1cb5448e89184329eff04447bf51f986d647e2819c0f120654dde27885b08e6f404c39b521389420d6c90953758c2246c27bfc3171efd4dce3c687e8a127044484991e8a6e3128c3079047a08e10da931c57f0db9480e251861724c61dec3f290869efb163c34947318e623df2375c4eb0c5d1976020846b8a3a06f21bcc31906362a9a098c3790eee1e047ce87830da21f44098837f0cb910e6084909322fd0dee2dd836b24050de6235843906f604c437586d10f061f641bc437b86f60e143c187cf0cb94dbe23784c8a6db4194263452b8a5a14ac231536b893210da9b4c40f20894d9e8848436a647143c9915365a67a131a9b1c519046a06f29b0c0b302e94d7e085812ea6bb184c2509124a6b70d6c21a5359a39e40029abc6370c7230da9aac7972182197c221812ea6a7001410453518fca1a529a7c58f1e7d40ce2519032a69b0d6c3fb534b8836135239cc7390ff11cc63bf8730a693108426a534797d2183c5f55345829612ac0af52b3893e4aca9a1c44b099d1fbe07687eea5ff03b497f5249895e10842d0924920c14d06338831b23e240d4359533fa24219c43079046a67b1fb43cd533b8a96199299cc6fb0e853e7e7cf9144a093403c8244105896216841ec4101820a001c0805309894a46d68da8f768e67052c9844283886e1e043998282a66f43cc98e86eca66b03bc3f753338c1e196a819c10b0c2e40ca8efc6430d7e477c3615331a3e24cbe8278700a25318dc0a4810922514cb65aa87ad83221eb2995c46521b94ca63c586f2a64f03bc252831d0fb94c9682786908f5b281c4b5932116b50e663d68398a647143435253219eee4c7e3ce931da01e3e4a98dc50d0cc94c6607791210f021bf48ea53178ce2471a98ac60f23614c4e0779306a6231e74987d00f23a94c2e07784a526154c3607792bf894a4afa985d01122bd4c26807815ca60f4754982cf9922bd4c0e07784a5062e1f72819c2c320654bf617c862525fa1a92980c6010c5d4bfe161812ea1f743ec3cd4417882e0fe297ec5f50cc94bee1ab849486f30de432e52f988664bde1ac83daa5eb17241fa52f3a0f63dda978c617210d4bbe0a8917ea5db3ed493c52eb8c8e4594190866b0d7e1b0c31392e98a5242ba973c6bf0d86459433586870d0a14a428784faa5cb3ddc18b81510f363ed48f4526f82a249ba971c58914154b860dc800303a14b7e2e685cb09f54b7607a91c2a5b7150431b84b7072a0dac2dd83e925721dc27b9c1491ee54b660a48168a5af0dd423152d58b124b4e1ad8f58a5a303d46f4520182224802967c7df0d19484e219921307851fde2508775242610ca3b5c76b0fed4b3621992cba2121962373d04f0dcd490e3b887f324854ae63ad8785071e041c95c52c9888619623b0c7610fad4b1e08890db258b18fc3c287f2a58710c41c852c18a360d7a3a2c2ef0e8a1faa95fd2b3257b3e6426452bb81d2050295cc05d02854ade08c8142a40f403c8279206a56b11cc1df52b3829205722cfc7e92142131a2cbc59f0b2d4ac61ca878aa55f))) (q (q (ReplayFast.packedGroup 6 0x154c85754cf8c7218dc61354cd8c1e184c5fc54cb86aa10ac2314a018a8e2802a64c49b21c54ab622692ac836f4f040db851d0d45531e0d1819f0571455e2259156a9630c34a5854c58fe21d04177504389421e22424c849108e007a2c3d04307110d76207858706ba0ee2944c1192511530e15082990c0209a2437c86d10de007aa60c883110a007a891c4a106b6184c89154bf8c6e19e42dd90f8953f16242c78a9ea713129c1ad9388a6bb03c49ae54bd894e183ca5dc35b210e52e68e78432a96f12dc3c154b5883a1344225844f07ee52ce2488174a6b712849ad54b186160c3c56b5415833e5052387c2170e1d52be24f90faa95b129c9be52ff82164bfaa55c6172039513e2ba944e9a2709f4689502f829240baa49c4bf292552a617c948ea94f19c482f53d1895a4f429ebc11527ad35a601b8d6881030204102527588ca45920cac12124e900c60ca80308f57087c3d54fe383423f8aa52c21f0f511de625b8778a423126490853cd88ce4f32933c18924cd197614b865ca94712bc91154a18cf20c3c91553ed82324fb2a4fc2cb201151ce07a92bea0270bbc3a1874120261fc4a3953ad8e0e05aa1fdc3fb07f20dcc9d6549da1c6104c3d087c50bd119263268649215e4204360549b897219d40a8878a8fc318dc3f090009ffb0e547fe503b872a129c81d549985420a64300862aa92f46ec23b91c6a92b05fc08a814320e2441a1f5c39507d5524e215835508d2190c2315491861622baa47c6250d495236035855ca08f185c823476b880a1daaa3fc35709e60d54276841d28fd522e1a98357095a108c1ec54898c1e3da2a43c465219152163218d34a907473c34754818d121252a3fc5d107e936fe6dc8ddf04da36faa3ec5d107f951ee0fa81b8a8f3124c35454778a8220c2a3ac5bb11994f7e9ef890ea7d74fac76b547382a251c618d86b328df110c0b4546d8016006404f946b884a0412a34c4bf08560d54a29c64f28a504161a983570209519e20f9462a8cb0d4c1ab84b10b420f82a31c35706aa4bd2a30c5a305fa1a92a2fc4991f32132aa2ec4692335516e0fb829ca8b307dc22d545782961f6aa2ac46908560d5432394538232118aa28c1210575513e10f85b0a89b03d42528ffea8971894973c46922c91e9603e87a4a3e702b41d083f68ae34fa42d685710d790bb61b584a906b603bc21a91c30eee1db48f942eb85da11dc17552838a9e4a0a34bc4650c864b9a347c68f08de1a5aa24c4672019511e8af9065a0ca465a83dc4c720f605aaa22c36507b1510e46488cb09f54b8629781ed0a264b82a12c1f7037132fe1028207000a32fa3aac1970ea932e60658cb899c70ccc25f84c1065a338a9edc009013d338ea128ce299c300f49ed4cbf89c206e2650c07d0409116e2898459807a06e222bccbf08ae116422d844919c23282a20c52f039d08260068208a87f144c0fc943d806e06e2a1dc7130dae0182670c21719c150e629781d2a86f0ac414f54358ad2080aa19cbb9231e2aa2a18cab5231e2892a17c75b22e150b62dd8bcca85714d40e754298b762872029c0530399164e2b28592a84f0c5418e8b9ca84b12fc260830d061e2ada9ffc4bf09824ffc55b831717553e261f38f88a847277ca10c7d3144d5056297941480a301440e8541f80a2507629781d0a83716ec5865419808e01827c5cf8b0d71480631f9200a82f0f5ca02408fa4c6023aa0ac1d1002613eaa09c4990fa550461868679093a41d2a07c32d056d50360249400a81707bc02894098a6a07420e3c049038d501e2b5820286cf145c01f8366a80b012ca005403962a0c6c54154018a4e07129ffc4c106f14ff63cd84caa7f7126c3e947958f2a1c729fcc5351f913a8e23384d29a6b11a43354d1384f23a7a154c2a903ce079469a42a99d4607ac68942a78552110c15353f7804e3dba9fac05900a60fda387c50727e61c3c2c953f380563dba9f8c0d509ad4fbe233818d21910fae1b5840707d54fb6233818f027d09963008264a7d315bc2d653d59b6e383c13c8e40a4a712c492952738a2200e41b250ff8a1a1454331506d880e131a03fc0df00fe007a76dc441098e41ec0b44ba1a32e2e82765c121063e06140bd4eb78b76431431f92729ceb127c83684c89ae3104c9b24d258a223f3a68ec54110b1345606280d307b5165e31b90fe879343d43248ecb0792165c00e93d523c209a477c489f913e3a3c73a81df1a29227e44f81d903ca347244fcd2503b63ada27ac7c50f410f26120889f049a068476581a309ea067400d801709ce4f5487a864d08a6118433f86c1097e35c476d86a90b62032c1e44edb8012005c258809e9d93145c28d86a4940315045004e7d8a822c722cbc5971d964fa41a44d6b9a0a38540ed8e0880db00d4036460587ee174a2cbcd6b09c23b2c87a864d08ba19fc36086050b2e1454353847f1cfa3b6a6b8ce851d9208446b84edb9d96181428c8edb279f4f3c75053eb9d3208446be53c385423ebe07082689db719fc10793c29abf035c7274605841e13849ea8ecb0cfe1b048f086a90d4a11fc314851d1db6381c3028d5e9db743d4326845d0cfe1b041268e7da7ca174a6b5d3d51d9643d433f86c1227242a42b7857b0d4a3ebc1a480cb27d2358676d8e7d1ad6084c6b04e7d842a39f276dcd811d3a084476d53e98666) (ReplayFast.packedGroup 6 0x56e423384a70f460464944860f23da0d6c59884330a8e1df40a1875d00ba5732ae7d5bf2b1a56e2ae6d2cd087e0e321c5c36b08020e2aae5c5412a730e54a9c55bfa62a56faae4c0e90275571e074928eab7356e4ae2c7a3176e56dcae1c1492219570628b85ae8ec30b4431c8760ab7b12acade55bf8f462ec2adec58f2ae2445c34950d588324352addc7a3176d56e63d1897eab6f1e8c50c55b5847a2d52ad9c6530ac239a4ad8c5410a8e2cc2ad7c317219956b627485aeab030b6cac055a789ce067427c95a6a9ff046409d92ad29fd52e62c18359297156ae5b58e6aa08f128c82350cd893a4332ad4d49b07260f7aa96c60f23d90ad6251860f2a5a0ad484355a78c560a7a8bbc33b22ee057aad2c165065e38da3dfc7bf2801527e1ad8a608f47527c3d18e4105962ea294dd29b07b5527e720949f0f46569423392b705c201ac58955a59c820b8c3d1898a80d301a407d813a8f9713743e55571895202340af549f8f462f4ca4f9570ab470cb472a549f8f46527c24f915f0f3a403cacd909905c203a49478b12ab4310648f95571a93e1e8cab8898aab370c3473a5571a2be54f63cd8fb52121527e51287a38f461abc18a8e5506660594196501382a2404a926c42507b944aea9e83388f471e8cacc912b2b36527c5d1512bab321e8c5ea912b2ad656643d1959b2ae24934170928f161d49360a48e352b420c2485d83390e9a1e5c307924cab43400c14495a0ab375664acd55a18c1e38faacfc08d12dd5676171833eab371e8c50f512bab0a1e8c89589372b3355bcac4c7a72a531d4cac4512b8f46183c8d8860f066654a489591f0ab2f1d4c19d55958f1a1d0aab6d56d0f11564e128829eab230e6c20c83deab1f54944c054bd9cde39a432b8e40970f16245c347a3a97a119c30784a3210e1f7c3f48fb50efe41343d1910eaae303a4ab8900f0e965622ac6c4672ac5562e251860f210d52f69bf94bcab130c3419d55878b161a3aa5ed4bd2b0b0b8c720552b86b654ac8b354bd9256052488694bc8e0f1c1c0b454bda97a260295ac4cd0b92106c23f848107ea117435e46f98df21bf43b487eb2569459e2009166aae30524ab855838946443aac0c5470cc14be63bf839325f155fe04e83dcaafb1504aaa557b8946421aabcc5410a8e2ce2abbc2e308711e8e08387a2aaeb0b8c4bd557388ce1342932d2650f3d55c6255815caadf12742644f838c263e0a8a1c639022255523ecd1430fb155b61d78692aad70cccab4c3011c9d559e253869308e60ee2ab2d11702bd558e21384d6a3db103c8f655618c263fbaaafca1501de25ea7f7c1491fdd557616582d705c6263aaadc2db2a8154aea959552aab30d6caa9555798420b3c59854d198422fd431c94d0aaab0dac3b051ed89420d6c2a091ecaaa71284219551f8eee1df483187692a3e1acaaa8cf512a9f145c1af554d8cfe0c9c35f50df8f0a1e5c86f5057a0ae5282aa5c32b1ca95526314862109f5551e250835b0866195c1c44f83861a054416b8f832a7b42eca9e874caa8b0fcc36e5163881e458aaa1c58d1eb147b6219877d1f3a1d743e891ecaa83150c330553f862a2632a9ec797249948ae186922aaa770d6ca98553986d61d62a5cd4b90d1d0f068e883c0aa6f137c2e955358c26183c609553385ba0b445f15113a2261f42a98ce57216a3972266c5c908364d2c26684ceaa5f193c35e504781e2411aa96c6390596196aa72c50d0ab1419e1ca904286e7129ca7241c98c1e1a42058c31517a9019600f906703920194058837300b554ae3b9877caa530c344d85527861a2ec2a92c2e322591d163a29086a90313dc27983572901548e27284ed0ab151f6276835509e60d5ca3e552180a2050aa8fc473077554760fa8458aa370aec159864b04cd1116862836b0889546682187f0aa2f0e541b587850f1d544e2a395129d933b241af551585ba0b445f555138c6e19e418d91a2aa2301040dd42f58a2a513a0cdc19903360bd29e1d3c30535543e0708266aa1b48045f34057839a073c02b8536a6ef074402b82b688db138c9bb43c38b1a39aa1dec3bd08da0f0aa85c25105e554261688becaa0f16cc7354b878b1e2e1aa77c44d089e0ada8fac44f089a0ae4a6394ee9c7b0c848fa4d079a0e38f2a82c4e109e218aa22cc51d044e1162683cdb10256341aa81c3ab0f15047615982bb023a099aa80c64f0d854b3e33a949b259d11262248494a9ff531c88354fd88064ef2a7dc519037953e6056929ea9ef14740dd54f586362f52a79c67f0d5153c631b9126a6bb0b749ae54ef8392007aa76c7df20c6436aa75c62d1bbd53a60d28ea0a9cf184c4ce54e58cea3df2a71c32106914886307858f24415386264879f0f2e430492754df816605e2a6ec0a107f9487e206835b243e131aa6dc58f0d1d460e16e9182a6cb10349b253a389c24e8a14cc19d05314ea6074935aa7170c6c9d4537d856a1982893c109224d4ae62a092b8a227413c8895183a6ba110c8c1522b894e4df4895d12b0675415631a938a9ebf0c5482a8fb520c648aa6f9cf5f1be610c47a952b58d2611bc95a505585c641528c1c4a12305536631b94d7862a0cf485d874908ee1fb2a6ac61129a71624347522b862a48ac23b917ea9a3448ca6882c50a823082a68c4a106b6184c96654bf872a0daca5f454d8a9a)) (q (ReplayFast.packedGroup 6 0x1504a4e51c3a59610da8c6c39b253602d41fb4b25a59a290c14a813a96330bfc521438ba56e405c033806301f2007c1cf80992535095632a806506fa12e41c58255187e12bc2339449221613446238c4107fe107431b8c3d07230dac2dd92b92485095632a839108ce0df4a2484af09a20ffc20e8255095201949b394cf22162c642a0918d164a470c96d8c1f251e0d6c18e80e926b6547c04695b4a38731448e1928ea31b15049d492db231a307a9d4d4cf0972309c6288111059e555258cc39106fa12bc32a846709a2107403293672892533c88584b918be3084625811106d64634a5b93a916314d9e32a806506fa4d9c1c884af08ce134494483ff083a53442a094e1a56e405c02e80e926d153465988c4b202e151c8e1c36b01d2470aa5fc61323d94d9e1c5806506fa442c5d84b2589722c940888b1884ab1954032825514ae4b6c526527f85b6544a7cfcf9f1eed197e2a382db0cbd46168c28a3aa3d7126430993672ab542ae8559080a31b0b3ca89439180ca2ec41c5c65500ca0e2c8c6806b2b650e2e0328bad0caa4634033836100d60174032840d0936131c3cf875b06b60e441c58e570a8e107c596518d80ca2eb48c68654a357113493f518dab924a828c2d29913f145769508a4aa287127c264879b1f6a49e48c78c26a1cb150c8c650df80ca2ec2521c67f20c128c633f92cd23561af232aca4314624dfc32a4f8581de10da5a0c08902b1257e084895e946301945d8930d069d257e16e91848cab01941be8a31221619544d689b3081e15044af89b9166a26bc20e953a966b103ca5f495f895e442c4d98541081e19fc80684d5089a107435e91ed135e16dc304839506d61a8c2c186ce8cab01945d6834f146201941be910b0caa04244af835b081e1504a9882ed083a47ac6284b19966a2cc4596863708891956084837d095e052403284b92aae1354184841d22fe1c0438187091f3a430458c8c3d094a03bc879836b0caa10da58cc0ef26b5290e032897e946301944bf834f00ca4c3461f84a901de28c251fc0ef256528c6a9387dc8c93192435f495fa3d6317a429c49901e2184ca70480b87364e923dfc40718951bfe28b8fce8deb1bd44af82db13211bd616e82e5163119de1098e1a869f019450c425580ca0df48858a5081634164adc833880cb0d3c03286f504aa01ac33b928f01d2052495f80b108ce4a240a181072b8a1c1a058c1650162568a33bc4b9022218e41658f8119fe437c381434f84aa0df4a2486f5251e03a403292bf2a4e0524155c33b0e96403c252815c84ab0d3c12a82ab05c654fc2f3c33b0e920dbe83194a0869f095415582e313190aae1be82ab00ca0524186834f0a821bfa1a7c30d2216261c157c14901de10e2155c2ab05c62614032825505560b8ca9f959685570954032880b016226140a48109217509561be86530cfe0aac2ec854104aa12bc73482ada03e53947c286a285570df412a910b2a4a261a12ad4d104aa01948af879b1f6a3e0472082e312f90956327806522be1e9c3a9837d0cfe1afc184833a80cb1bd40eb837d22ba2d04ac495a11486019416b8a1f095e4fbc233928909a256fc1ff841d10a6044431c90e50f9e1cd41558255055a298c52c836b296d0ab6088863921ca1f3c39a82af055a1f443b290630a82179c8d194b70d6e11bc2398677069e0dbc1b6835d0f7d179e2a0914280cb0df437a915d1682562452195a100ca12bc9f78467251213441ff841d0bce0b2c429ca49147a4b6c51f45e786fa2d0423386f52b12568494495bf2b4901961be86f522ba2d04ac48a432b4228c47208069251e03e41658a412512112caef80e914ea214c42a854129421fc43fa8f9d0f8a4d6c52d806514ca16ec2f34a43ab4229bc53d84af27de119c31b8a5d25121344521841d0222299c1b594b727531ddc9d4928eab43512450f529fa53e0fda032d5a100c9577e429885507fe102453291f300c95626aef95892b9d577e8ae8a20abbb010c95355d98c261f0aaebc41327f9574e3ea833aab9f104c265515d84961bd25a0ce4116370b8c495471d8e8e1c7237ad5d92ba64574ae7837d2bae1bd458d95dd0a822d2c5a094a123d612bc9f7846709a21fc43f984412af20ffc7ce875b2a8d5776329915496370b5c329856128922d0458d85411c92576e17e824e8deb1bd4a24830d02921bfc2a0907716951bd60a48b410a821bd2acbd15f2b2e1e9a899c541226557661be910b22ba2c3caebd5d32bab56248af55d3a2ba27d28a1c4b91492450c53651a38c6e468aae8c4b1013a16acac846e9808206d20d6c6e90359573e72082e105c6256a4aec2d705c20b8c4ae4d0b9a16383c0ed8e16a50f182494355cdaac22e4aae2c315175556fe1888315149156ee0d1819f057956e63a5900f229556de08392f3a5e64132ac2c4f50bcd442e257910aaaaf403422690f4a9a356144c2538981e228e2992c30922214b3633f913ea21f120435f437dab760df43d195cf0c1e56dc25191f10fd21dfc88780e9251e56ca69bd3ef17611d7632c92cd0f9e1f5c3c190a106ee131a1bfc67509464c921bec37d26fe1e8cae2860f236226c21bec7a3175a56fc3d184b9094e56e4ae7875d0c1e47b41ad8c2129a210cc08886390eee4e2496687832aae0dac1bf837d00d601a46258361083a34da3aed5cf2b7e) (q (ReplayFast.packedGroup 6 0x38d2a0bc51106c93bde23384d69d3f0f54a274e8589d215722d2c5a507b906aea0b81aa9b9b37346de8e9f04ee3a126e6cef71b9a09d46f34ef784fe09cc77b56098bba164ab03c5fd04b1071e15281c6ac0b07640d556039c9e0d0472a560182420fbc249817cabff0b2487455fd862a1f729afc2c926bd57ee02183daabf30c7475b55f786460f22af8c0bd2bd3054c0ba50c5863e04849eb818102a601fca8d844d1f920adc2758266a17316242558671218a42e43b75311831e3a8a923d24726b54b6e20e92da9d1339547448e328b2b084c2ca521ba43609e41398ef0a43737841368dd281ef036c07b507b9b6e09cc7194b239a662c861c28f2c851f0a3c7b8477996422c7c58e877916451ca60a4921b098d136e0a4907a838f1c5439481c709b60962713c3232bd21abcaf88a152bee12ac0c092ad01d24c442644e199c6e38641748e26abef060408a90b0a0171504871900b0cb157d63f490a1099557ce0c081150c8642c2af8cb9324ce2e6aaf7c46900ff050c09f804f006a01faaf6c0372bd7144c0dd55e987922e62af3c42f020539f62a38e7cabcb13dc005826702064ab415b55118c02098a0b7c15102220c5c0b74297852e5442af1c6fd02b143463cd873f21a20bba3f6c671062a0524383833b08861fb21f6c76d20c60fb232dc2e30cb5578618f83489f2f3ddc7cb91f0abbf191432084fb202a4612aeec5c9251936ee6dd82771d25571629b92d6ab8319fc84755bf866655747ba457d8afa081aadcc0ed0fb9523e17e948e893712d424d92b0ab6737f479082791d61569606f80fcab4310b431855898652556a920c33300c90fbe32786c487db0fbc1f6843f24814b6e05992db030e11fc24183f72b03117c0ba436f86de1e6aaadc115030605eaaabc4690232478c8398647232a43747f3955583f6507c15c554186220444a9dc1490e0d46de5ab910b16c2183c7378a0701de0d6c6db95dd1cb52d665ae91b716c62d5c2078541166a2d6420e953aa36f2d745ab954116c2403433f84af089a135435e83ff083a15041ad85b716b2459c1b591b6aa832d74a968b56aa7754ec5ab553f884e489289ad13502a65252a99c643254954c60c59288aa4f3e5435f551396ae16242ec868b2a0d4dde15984eb0c964ddaa7fc123056d539607787dca9a30544186816a82db0c540b654b791b252d608c8647298d51c684192cc82db418c7da816ca8df1e7482793f1893a19829d7c2d522594b6e0c394b4880b101496d53a983224fc29c5c11b275d4b1e25b92c685db1014176536fab820f6a2c0c39d0b014d9e14692fb8c0218c2938c369087e49c41fe52f5893a2fc2965c15120c63ed433c9470a53f0c542dd86b682db05ac0b6847708791fb63f687488d6f3ed483186b50d6e11dca3747e3862a1d243a887e320c642849b7843ca4ff185cac3526586ae0d4c1f047cb8ce21a4a30dc7cb0c3547fe1b883f6898b017c262518d8a360f628c2c5510cc9450e0b6816b088247fa88ec10902d94426a998991058a268278bcf17070a3c6a87bc39f010d43c62d392dea1bf10ac97d50a385c255027ccce811d5a08546b24d378232503a14cc1a30531308620c8bf387360fe25f8cf970d251efe24c84328cc319d432ac58b0d25105e2c58f4087170b5c878437d8736105a1bbc4bd22390d3e190897c84ab183c32c41398c9e0c8436140e7883e4bd2032c0650caa09549f780e7069e01ac09c8bf327de2cbc16d8547149e184c8a291090cc104e609c8655069e01ac033805d01ce0df412a84b100ca194c61085612b621efc209838b1f3e0ddc4fc438b9eee0e2c3cf84190eb645c45f84c2180ce12c421285a1164a0f7424783650a361aac596c24505fd04e609c834f0192195403580e700ca194c2b095b10f7e104c72e4b25896243da3ebc40724ca41b209cc655069e01ac0448b2502711efe5288f9f17e91d7620987be86ef184c265900b2b0104e61be825501ce019404e8b19145627e493f8a5681cf195412a93ef00ca2ec432a813900d60174073837d04aa0194329875d06ee1584ad8849f09921e7c3cb875b0fae104c72e91710832307c94c8b2c8ebb019c21285a118420f741b2875d0c524b348a14c2181121d74592c149093e3e64264475d80d612e451d918513f2044431c84990f9e151c831875d0c12465c9668a568273195412a93ef21be195409c92cb06ed1f5e610929916610e2e72e929b0826101c1cd8c4a86ef039c32a825500ca12e44268a3b1096294408886390932438c3cd879f0f061e5c1b4836b230a2934947806908320e6c8f980f9253d04e6073837d0caa095403284b9164a533c1259143147604e48c2811101d212643e787d10fae1e0c7ce90a1086a0ddc265413982761952073c65504aa4fbc0328bb10caa0d3c035837d04aa019469b95b300ce12c421285a1020a428c94d83dd09220e7c1b284e70716441c09c80e6a147127c264879d201e05248514d378caa0d3c035806700ba0df412a84b100ca27e424c85471a6e294420990e30f3e1d6c8b8838f149a0da420c918c9a6f019432a837d04aa1264425884d069e019c25884250716112c22681391462295c31b8d37253612441cf80e729fd34de4268099016a53fc073849127160fdc2038a4c869f195412a80651a6e0d3c32a92cb82764ae607492bea487) (ReplayFast.packedGroup 6 0x34269e093cb0d49341625291c09a0706449c84cfd831a3bda67dc4a529c933e6185908499ef052421c4cf1866a41ac26544cd899a1724240928a8f6703c4b36473b889a4602369c50d0bd616ba052c04b1f6e0294371871a8b6315bc2f685b0838f125433f8fa083875a447078cf91cb6340c67d9691008a083c28f81bd050a3ef40eb96871fa20854a3d81f703da070c36980cf19e2353c6ab8d5b1a7a35340e38d4a8da7397471c8e2d1cc234e46d68e13038f0a9432b812b01b61cea0e1c20f1f7a07b40fb851f28f601140de828504d6075c7e881c31b5e38bc6828e3b1c2a04ac01281c700921b4c03041c3841e3ef428f947b008a06f4142968703860e1c67b41c38bc213fc0eb8525070e33fc6848cfd0cae070c3d94d0399f2160c10796891c8a147c7de947b03ee340472480cf070e391a372c5dd0a4e0f9c05385bf0e8e1b9267cd6911c1e33e46818cfb042a35546ab8383019e39726aace4f19f6085410785131fa2355469e963d052638026aac20f28b133e66818cfb042a083c67c8d5519e251646824d55841e50fc0638d5683871c540eb8cf70a4a0a940e14d0387020e1467d82151a0633c406a8d549a07031c0678d029c0310c46ad4cf9ad22383a67bce0119f207b467b4e0183de07d46ff41c781b6071a67dd6911c0233ec7e18e1c99f75a447008e2303ee387cb46838519f5388eb488e010b06083c7de8e1d2d2a387c289963d08b606e4b4480410526388c6d15695ad1a33ecb488e01041e3ef41c28e1c9c4710c4711568dad22380410785831ad251ec28e851f1c463874063968905225a32b49c1f121c15a461098e24ad135a246a8568f8862396a33bc6771c9508862fa82208a9314942a4568d8862368aa3dc03728f55a2e71282111c1d386e70d82111c095a2672582151c355a1e149846a9f1f01ac7c75685831a0192880c0ef2201450e36f80928d6f0c5435b443d8fe21c0433c843d20991dbe3b78701228543460a590d0ad073fac332566dacda4d6a92fc1950926497ab40c4a501de0c343ee567f8c8e11a48ca8fd90ccd59f632782baa14f4b2c853567b82a21c1a1f6c3ed09954536234914cacf30b2c874567782921c1c19d84430e921d2c831900f22961acab3ac6810c0d59ce0c5928e9efb12ac7be567181de10d2b37c60f0f8d59b63bb876d22cd47460c88fa6a28f47443494f85894a3e1209ac33f228e04d2b35c4650312135ab34c18923414ca625b84a502963e4c33c9328a8230524a085117a22e1ec2b33c18d205159962349134a413052418a815f0de63ed483192d908864822ac3c66522da14ecac3534d8c1e4d32b31c03702755986287852b0ab957c608a817f20e257c4883565f8cea183c3c687e92af5597603581408af315e41d146638a22198ab2dc11320fd4a5e25885ab252d0a5e28e8296a21f190c8878fa68f2b068c0cf82b289b31c5438f8fb709b21c422a4c1c50f2a152239dc2710e755966251860f206d4bee3238469232a199c28792faacaf044c07c907eacab524c47d5587a55a46ac074805d2089491e16f80ef00be491a892c61305ba4492825c4a32096561ab29c30b0e8959462b48073012a56b67e28202aa275414a89442d885a099a568cac304a62b42a9ad5051589544e3078ac6aa0b184c30b8afea8a70c341858aa6a44f12fca2951b789be56b2861d505244d2d76a668c610c2e2fda5add5351916185c6084b5995520c5c5ce4a978232045419347ad96b61eb44b5818d16b11eb65ad8a0716ba2d7c2328b59030e2a5c0a487ad16a6424e32386671d4718243ed47ad8f5a2d545ac8187152e0b2418890928f5b049c3d68b5896bb049c5ac87ad16aa281c5ae8ea316c6052c8618b5323b244345b050c385c643a498e874a9d47028c5aa4b5d96aa0b8c8968a9696b34dfc5ac8b5d2a7e2d7a5aecb591d4646dc4b54b5996ba2d645af4b5d96ba2d5c81490c316c13a8eac68b5d1d4612b4257951316c1593e233818d25113de62be8e070d793ce679c8f791e5e176c7984f399e663ce42f08f3cac9b032c05c8174ac9702cc76556498c1e47c48e79582ac8f3c3475081d91d81483e08a8143292a02ec90756458be257fab21c15502e959067a286571e7558fe1a083451c9d475e6ea91d71e1558f60fb902cac770d1471a55278642193ca939002ac7334d428792e6a2b312948ac563788d2190c08a84c103063a8c23e84810906118c945805502e958d60c18ef68e770b9c39d9606ac6708946b456318a0e085c9f9562f8c6e402ab16c647056d58ae08c82b68cab12ac32a5629a0e6478c01a8102ac4f40d4a565625a3a21a52b11d04f0cc157beaf7817aac4311a408c864709764cac0c793ed262234d48f18fe708fa143c29582b903e61572a62c6790632094ca629196ac3f19d40a2561d86823c4aa47c5a3291d586e3f886b2ac3347c407482510c120a7ab0bc6712c1d585620a8bf2816318fc18980b0abff4064342928a8fab12743ea95feac270b4c19f47458cea1d121f6c3ed0f35584690c94a0825f042c168812eac1f0b2485953bd8c6e0b8c82c52499e823a841098edca31b10842d084af0d521a94924848f2319028e17190768003028c0008724a637115422381408faf0dac3eb449b8c4e4c6a201c403277a126c3cd4fd39fa61c42b06c6430d85582e6d48e4d04fa))))) (q (q (q (ReplayFast.packedGroup 6 0xe549f7887690cf22dc89396b320da11a4005842b003a0d5400c801320ea22147bb879b20c6219c43f8cd11112489c89c944b10de0c24b4f886a99a30c3c1cb48678666002c00e801900264bcc4448679061e1acc8cb863510de4a94a2a945d10ce3344169886aa5e711a421583550c86489caa65075ad66504c97995b7292541b633a849d2d8e41b4186815120ea4bce979811119c62392836d6c70016007400c801320da22243cd9063232e21bc671cce328a95b1e321849d20da1e7482790872d8318248b6506d893a41b2b59c1711021449e0b89127219a204299ec0e9258b04540bf813ea24f05c4408846909820454a65863528aa449c4728679061e4cf47bb5127893204547bb879b0f3a418c807919710ca4264074817f20fd433608a94929b67190cb6396b682e712bc232918082e305cc0b888b6908b0c3c3c4843c907f119486c47fb82164b148cb43978cf216ec35a417182e25a040b890910e121fe4186800b003a006400988650cf2449c90086b50c6a21242dd8859072e44b486682df254620fa1cbd3af108a218c31296cd08ca199a0b8c8430ff605c4329834b1f2603bc37b900f21821e749af915f0b7a19e41cb45bd9232239409096be872f12d47c986f3094a052c3c58397201e1d2c37b877b20c61cfc18786b503361acc19c85bd0c7614223fdc1710ca60d2c3fd883d1112052c33c830f094a1f6c7c993290de61bdc80783970e7e418c3bd874b05de1ad419c85fd0b7a142616a850882e3210c0058127003a03fc33a84a309ee13cc3458689096a052c7c980ef0de61bdc80786fd20c61e2c860874b0f3a1fac1ca935f22be1a4c2c1931d02e22464210c30f067505c633a8db309821a2c1a9835708561194b5988dd11ca12b41ec830f0d6a520421085b702e136ce31a864711ca0c3c359417188ca5adcb598171174a23942dd8db2a63b21dc43d8ce3095a34f20b9c1732d8220f40a5931d0f3a457cb64887aad834ebcb6096cf2d9b42447da879b2d025b32b67c643097e049c23281252d02218c8cd8844ad834244380904f219a49d4304957aa19b054418690cd21221c048078f9310a94cde0a891e882e705cc99b96cf2da23e4c07784a5201e5b043ce83251eee44e448a56d18016007400c80131092218c1929138ad9f05cc4218f93201e1e74ab788bead9b3ddc42a533782160b2499b830b02e641bc42a41738c861194b5b96b3020e5b1c0b988e310c60b2499b41738c861194b59800b003a0064009817310925b2e0a596c98fb643a6304927482e7190cb5b835306160b24874874b0e9a413c860957b26be10c472d81731e8d5b1e89c817320515b1616f833ead87094c1858eeaad83002c00e8019002623848da8848ad7f191cb5b56bd88ca5acab5dc42102094cce999860f06fe1f429d0c31327413a4e9338dbf8cfe34f2139cdb91b7e09bc1398e92ad6f12ec23294caabdb13b400996b683f307e4af646778cee3812b5cd63f06915ade12381d0ad6b191cb59c4c10242532a242c48b090a118aa3cc48328f1495616e92549c4708947114747895e133a393c7470e4d1b962b286e4ad63010414881b4a0770dac1ad903aa6cf14749b355f5843251ea978c04103710e6624e95f525e10db61b5836d07315abe5eb902917b15a4625a83950f165a42b56c6092b0d09562a08254ad570d6c50d43bb8ed20eea91ed20b0c1e48f2877c49f21de2e5ab54c2f9144945ae1298e329c3f439c4bd4b63a32e2d8a14ec2f90539384e0c28e4e853b1894a548241049a126c3328e13048e387c8b5829cad4f007408156a597be2f548148be09dfb101c45b4ec38aba151477e8f1b054a3b0ab51c1151f1d5a862588376ad3f0afc83743ed881616ec1f64739863218fc39c9196ad3b1dcc8b3569b8a82468a156c67f055904d60768134ad3311948cd5239820237821f4c36b081216ec1f49238ad2f03b42529124a5bb0dac96e56758c4259d2732c5411cc9186e96586f3213114267c296710a12186ab4ac2f92bc14a8e32392a2a0fb12441ec41bd800a06f239cc7390216094c83e4d0b9a162c0a951c465254538ae9148e5a9ae735cc71556918ec60efa9b9d37329595a3608a832902ed57163c487f08bcf0c3c2f343d787ae4fda856c03b215a03faa9bc2e3220154869b98692a9cb04046db545b8b7616247b55425830e54fa3fbc6090fed505e1929500a72f1e0c3bb9558a4533534914813aa723113435e52e9895a4c428e0c60f2a5545ee20e8cfca12b15bca9b9276a10b130c3d6506ba98e5522157c2e3055d4116252912e9f9b3f34ae2458786b610041b585869fab0b248bd4fb7831e4894a42931109024a2c2f7901f0c8658e47d7c2470ab93e8e0a487da9f4310bc9cb4e618136505a72ec1f3283d391e25184369c7304647f382b8851f18041474e159c2a079c6ff4e2f82325482716c6450a9619aa711c293279504b684a812c8fdf0b0c3f74e1f9f5e09a4150800728493876a2d829a9c271a047ea846c9c0313ac3288daf84ce0ada398c613058a1cc26d6c2c91ab7042c99b41258026007409294ca9aaf0c8415d4d558c86583497486be9a9f190caff8d349a9b010c1b04d4b831a54fa326c1cf285619348c84053839e014c0e684ed00063e8a69ec019003a055c86f4d058c72341269cc05f01de4112682c0f51a09) (ReplayFast.packedGroup 6 0x100e463806510d10fae4598013116e0fac2018842900f0c3cb2c4403903e109c0a584bb096a33f440a90d3095e5aec69e866f08060e54254878f10722114403481f8976205486984af1b7d20562138cfd102a207c0a59681106244344828823110120c648388851047061c9bf481f89ee13943158353104620c441a85a50c1e0c0c7a2481599fa052c25a8395095220543c7965f10691e3e254878e902b12a4418878f86b62dca201c905178a028c41143eb9166004c45b88bf102a210c0a58403119a53f4203879b0eda0fac05091670b6e1e74463879f0eb63e741b5881f0f1e5244aa38e74903f231c43494fd0f3a1e7c3ad8f9d080e0dacaa3959a880719e42014815916a22dc00988bf080e210c0a5849f09961e74807815f01125194463931511951696212809d0b491e3e192960083a71a4482791a4824b12fc257867f22a234f2009c843024a004c0a581d3102222fc77e878e84e709cc6dc827104ea36ea3fac79b29f91e3e077901109951e36a3a88d4838f4db48cb4171a5264b62009c013116e05c409281c7049a230a14ec4690c8e41cc7178e3921b9074e24c84a510a9004e45b80130f361e3414e812503a6246214ec0130fbe1e6c09284f309da176445b8171038e1abc2dd85cf053a1e3620584ca853b21543c688e121ce234c14e89150956198412088a68f1b176423484ed09ca5154a9888950aba151467441d3916e05c409281c70bb21e32009c8b70026418c2349197072e0c6c45796b510d1004e7da81250bb222dc0b881c70f1a176423484ed002654c4b3f40138bb213dc00e84ed09ca004c13488e524f2222443d81d31d8622723c6c4ed09ca3ebca42468982a2052c41e41c791d612643448fb520c61e340e388728f1b11a4b5a811511b6465cb2a468991d6101c9fe41c7a4f21f4c46d81192ca904960b888b7096a04940e393ef1a96599c47488ef11ee0e542c4884d0cea052c2539520838f0494232818f26223bdc24184ad038e1a2443b9311095a12eca2a88dd1f6e4804484468988ca04940c78ef72622120c0e38497279a12eca2a88b7096a0e547db8d4b124a207c0a590430f1a1c043f887e90d1249e447194ad17491a26005801d0032004c43791971111071e08a927d017a05d2092c8b7024a05c43448191038e128445b812502e21a243fa839508ca12d4005801d0032004c8d08815107a53040a580ef0cea1e3a40ac8b702e2049434484652342071c3fa9267102a509440fc86510c60e9445b84f309da13942e785ad28b6216240ac4652342499c49284a1072a12d40a580ef0f1f1e3c3bd935a8feb0e5423284b50ffe201c0a592672cd25ad44928839103a410c18c863f2c351a2623288730d1223a40c390c88d13207c42694250fe904960b888b7038e0494a518689103e109c42687f585da23ba344c19120510496459816503224744a9f8481024a1fd4492868910691fd633a8689105e20e43b9c5bb20751a263448772824b119425d86431c7a04923b9c86505da2482344c39502a212d493790430e01071e0b8800b003a16f441181c701fe4e0c42845bd88ca21220e3c19111d105c60b885bd038e054434484650ee61fd44338835103a5afc8cd8107102a4134380900f22b21ffa433c7f50ee61a2425d94552cce238a3fac7730d1216f40e3815102e222dc25a87f512020e546718f7b10ce1c02671c863201212a41638fff113603a40c6928e9203599c9f7890690cf12ec2578d3d0cde410a3fac2a308ca12ec0928643240220e23b9c68908ca12ec2de81c702a205c43b987f5103a049432190bd107121262568423099d1fd618696bf020e59ea3b9c6890b7a071c45b877309765154186800b003a00640098157109212ac3fa9493020e4b64380904f24ea18248f847f58cea1a2c25d8151096a10aca4088e5095a21141ca88dc8ee71a242de81c7116e1dcc088830d2a764fbc42840298cea12ac9a291d50d2600a403980931f8a50d23b9c67502a212d41ca90430e023dea344c17110ce20a42de81c70d12338c470468982a20c3408887068b7b219c0b888b70b7a1a24729817f219a1dcc48c867909825154470890f08d20454a658635096a21540a587f512020e54821961a8feb215487388d320fe03a43fa8915294e4c3c3f847f5a91e51b4a3247738982515486681150016007400c8013030640a47a6886510b2218c424883f1f4e4894a53885109060ffc3fa839506d605d43b991f69e9b43340c19029124a1304a2a84b502963d348368395284a247c5d29519294d41b69f78d4b12053d36a128920924b19e433a89249ca720a4a12882e8b7b0c3c18585bd0c86433441496bd10391a264338171116e12d4344882908ca1ffc0a584a5030e43248148823106a0e5433a93728d1317642608867116e13cc27690cd28aa173c344891911c2465c3fc875322de225443dc17f2d451a260c19029022a4334344892510ca41fc07491d510d7403c3a5833a8d13060c2609455219a0ccc2dd83291ca5071e4338171066622dc00583570856007400c84ed002621ec40384bb28aa21bc1858d4b10fe1a2425781571a7a071c33f886b11111a2645b886702e2201c344883c90d70cac2dd8f4c8d13004c00c800b003a530443d8d4b10fe128c33a84f309ee052c43594ad210e4c7430492750d1121ae25a87df0f16)) (q (ReplayFast.packedGroup 6 0x230c45f800b06ae0d5426d886901660fdc1ff8419276a09a445a44db81ce22cc46188bf00160d5c1aa84131a7e22d420c83f71086028418684da9a7f230c45f88cb1a3b104c9da82698f3a413ca56420d9022042490e884281cf039c43484ed09e622fc005835706aa08342e888cd07ea10649fd88b4841b22fc461841301ce21a4005835706aa083420c83f71086028439484db021204441848811115e57b44ae420d918622fc45a94c90f363ed469f88c3117e22d4a64879d209e232c2c48d1c81cf002c1ab84f309ee00741aa801909ca02cc0c28ecb2c7e0ff41fb891904d21064afb820d11964fa407388549a7f57dc8f0886924f222ba073c00b06ae0d5407384191186162445a4d1d917e12749bd4b59a8a62d62674c4a52b71338e0c293ba8e53127c3944a31a8d628c2670c02328312c6625587ca8b0f12842c3495d823259f2492c64f1ef1248ea3594709243190cb1c45958a0e1652369c56f0da5247e257934a8f471a2c3d14919a8fa002a488d47f0015243e1139458846b08d4670490ba8c6002a484d4670015241e8f08b18920b129c910490388ca4ea2480c4a124291bd64ae86f491d712bc7bf48e58522010407e48e39f6e2e4c4718321171657cc5528151061247a2471c6432c72521445688ab1aa92376998927891af19142978d3491ab137c275863082e3127c0b848d3893a574a45bc2f9173522a64cf80ef1471229eb1f8328913b226c9319630913700ac1da809281cb0a240728fba91333a3c0f18e70912b34a40ed8e94910b12c418248818682219243bc4e126a52196040886490df35046a382711a7d219e28393f690cb05e4431c1550409216e6c68f61042e3aa242cc1212a3521567288e3105d23882428c4ad2889136e24f84da909b0634ac6484588d2060493e482f862e0b0c67b401389e61394009481f896a0dac9cb4771889a46421f4c7710fe60fa240ec0ef0f8d004ea45881d00251fd60c8953e8f1b0c7431f8f8b1ee51db625681871f4d18ae8b3876d0fe9173e2ab91cc8b0b16ec31f86b086ff15148b8412581de4d7a009c35306ae108c25683da8017004c4638843116e002c0a5849f06fe102c263879d201e04944088407893e44ba092c585001622dc092840706fe004c0c5952309ee1394315849f0816131c3cf875b0f3a403c0a5815d06d615041c484311ccd16162e78125080e002c261842909621e3425f85848f1b002c45b849f06fe102c263879b20c60fac46645cf824a22dc005837f0816062c73143eb8cf2492a1bfc4071185002e45f8407024a004c27b84e506fe002c9e683eb1099002e203837f10b2049445b800b09e60074276882f103e247c43180ff0b9e24840778637225237ecb4b887f0f1a0624b4a963f174a0c646f5481fa63221621bfc4070026002c27b801d09ca207c07f837f0d1618ac42895231089214627b801309ca0dfc345862b0c1e101c45b93190d1613cc272885510a216b485f437f8016007440f80ff080e004c45b885b06fe20d407795230a8210241768df10846241a1bfc00b003a207c07f8407024a004c45b84f309da218c2e7952310ca03bc41c947706fd21962a08df490c712bc25d8e9290b7215442883532a4634748b94855aa46347420484231eb9207e092881f279a13cc27b84ed09ca510a40fc4f70026139409293cd0c56183c40f484d8c56207e0c78e6e903b02742d747fda06a1a4a2c2d5f71b7d14f619193d689bb063cac64407849a04921f5c60f123d0e6630781d2835f0c2c99b41a78956475437e87eb210d049609283eb034e242c21481af0026548c1a98399121e240c24c835b243e3d4432b8f14873304941f581a7121610a40d780132a460d4c2a08f5106970d6c45a41a787d6069c0d7834b0732126442c84b106a60d5c2a0840708570f8406783d8880f160ca4e4399824a21521a5c1a707d604941a5437f8b763d9a1a5c8bf094a052c25881af116e101ca2f808924ca160c92188c2835f004c46341a7824a004c1f59523116e0d2c215837f12221ff424c892308164ed433a83990f3a235c807904f210e1a4c33086150c1a1614454881d0a8a14f42ed889909ba06bc38581a727723aba40ec3531eae10c48ea885a86ff13dc272812500260fac315952306fe4f7ca44891486ff049445b801311660fac215952308160dfc2a084cb0f3e1d6c8be8f3b06a63c5c170889b0fff08f4181437f916e004c1f581250856102c1bf442b923a243c48f840706ff132c307837f0f39049600983eb2a4622cc45b881f0856049440e842b118e548c27b84e50c561ffc4049477291220d2404c54105c63e4c40486f68fff34743ff886305c6183c9be957a903b10ac46384bb2a4612bc33f8d3d1fee20723b0c36b02161d82422c35328ee20f67b48df508623d5a40ec83d28ee20741658f1a907b0b8c3c7c5411e35049627b84e5024a18ac3c7885b1246052c252883127de2412418c675096a0e549b9478f8a82522409288ca8857548c2158355123a1e3c2338125244e247c15a8ba48f1f2164005801d105e0b8c07f84a501de1e3c5b9919f12060e0c1c284231be1207e1f588c30026231c27983eb09da173c0099523116622dc40f88310b7620f405194771ecd20f60c68e6490632224a9296851071207e1f580132a4615040c38e68902b3ab46c982111dc9) (q (ReplayFast.packedGroup 6 0x231e98a8b928a570af433f8333060218b43078f4487e3064c72742bd857a038c1f882bd09260654090830919650fc61868aa4857b19fc19983011e4a2334071864f06661a1434384810d760c9421c819308ca133c20e800b19d625ec45582bd25060b7c58242bd92f644b455240e38cfe0ccc18082bd119a0fc446186430d0a1a1c24584bf118e068c1318f95003a038c7928325032633ac46a84650a5613ea6a3d6471605231e33f833306020fc44618101118d344e321846524ea143c33548d58c86064c675850f24e9231e77c8f0d04de37a2461c6850c8619fc97390891a6912168ea93392c3d10e625f94b528aa230a09ed1070279069e30881a6857b0ccc15e867f2ad10af6463830909260af40908cb287e310e433f8333060218b430b8f44857b0c2446382bd0666344c0c983f10cfe0c043168f45061a54121f8c6870cfe1204951846524ea540426788d527090af668988c70c9e0c2421c867f06660c0434284810c2e04046a383f1057a064c2328de92a02133c8c080f101ea16dc20e8423127224d481d893287e319fc3428439118e193c68986171a8e0c2419984811f2a003c0718d8d032611942429501099e0fc429983749b1b3e5418480bf1f0d351e0808333060218b46a34d8987e20dd215ec493024205f432782bc9a2710e433f83330602185c6898d4f8c5a3d126a3cde70612047427b8f0b05a60b5c0f680f51405344e18488c719f31a143278ce50232122c25f8469023a050429b806b00a1339608c950f056d231e18484390cfe0ccc18086850926098c1868cf919ca231c68991e7292e278a689d5bf1c69231e33f8333060210e43428263061233e43378d13118e339433f8333060210e4adf862d0c2e3c2a672c67f06660c0421c868504c60c2467c866f19ca525c823892e9a83052c8ac4ce58cde10e433f833306021a14131830919f23394689d4ab174533962408fa7118f060ca294177822a060c0bb48bf808257aa21cc8bf118e19fc1998301156a0c34672867f156a0c3421c8f05057e54045d444398cfe2ad41868149020a232419983271a262f74461898b05aa03b421c4d1385ae3c32675c66b1a6a11940c94ce58d763c92399c7330e9522fe24988cd117e04841928cb3817e05f215ec2bd27f2540248fd36f0b65242e9ec8ef8917f19fc48582bf0d0a098c1998301117d242e33f8ba8919b19fcab548cb8e7e1d22463c67f1449230e3428687091612fc08c8469232a353c941852b2cfd10b6217842c917f094c77448b582024b4243bc36110ee0d7a459c6750296565417848af996633ac2188ce4911706e40028fc690d314d40e8800d0bad210e3078a109023077c26d47298bda1c862b785d28e3b00ecaf346638d3e198a372c42f006a04dc07f46d1995a04ac64c4449888e1122358c1db004e09e4095943b2c0916fe29394050e3a16fa346d103239e1ec2331c5152b41196e16f8b1e8b5b16b46c48f55076a3d622d6c5ad1ec20ecc6c945ad87620edc6c644f7a3ae344c6de827b1bcd13ce30b8a7c89db3e4419344db8ad6503439082028837012c03886e48807038407f420da5ea132a0b6c35f2582198a082c00b01ce107c0b688bf01ce13cc27b84ed09ca083407384f709ca13cc27684032886041445a835306b63d52201c0e7121623340b688bf080622cc005835506ae0fd42db8671276a1e6c831830f0d69100e073890b119a106c465867102da22fc201800b06ae0d541fb80b310d20fd42db80a1276a1e6c83186b108861ca4421441b880605b445f80e706a6041445a835b1cae48440c5881101de210a201c0e702da22fc27984f709da1394106c20d2886041420688b4841b002c1ab835507ee02cc43480e7121623341fa85b7014205b445f86711086457c90e879b08864eca0b6c20d02da0644459416d81ce05b4005841b2446210c24b820d256a23340c692db102221a41a5c0ef2bf905b6106800b01ce0d5c1aa841b07ee130c1a988c702da12bc08288b5099e119c1ad881123060d2c456860928c202dc3d68843011a36221a5c00b01ce05b4463841b020a22d41ad84a108663e743e887810da212bc267846710224ad4466863722f2196c4458247116505b600580e7256a2334463835506ae106c1fa85b702d909a63079558841b002c1aa835701ce106c1fa85b7256a2334912891f118e05b646586712476183c25187f11f3a413c219868d0b06522c1a540e78016039c0b688b5082a12b426a800b01ce05b445a841506a60d5c25683db06aa02dc651416d918605b4465858909ca13cc1d285ad06a64b4a0b6c16d01ce002c25e84af0cfe437c0a3820d0c8636cc89c96b710d20c2408384a102d20d6c3808f9d21d210ca106c8c7118613b427285590a820d6c1a98f5682db2444073c8c3001622fc07388b3041a246446680a1016621a40b695d6841b22fc00584db014202cc434820d0016136c0598869117e039c459826911860d5c1aa8843115e231c201915f01821e841fa87c51a7f16dc89948af801612f4a259455115a513445744db908634fc40888c301ce22cc45f84db10d20d5c005835507ee573c3cd8fb5097a3e04457945501ae100a69fc8c301ce22cc45f84db10d254f4ae744db917e573c3d387531086136c40888bf263e573a26dc17f219a0454463817b2cf20c9445742699196) (ReplayFast.packedGroup 6 0x15148c54b49827e044ca61438fa4e20e3a5a1d1e30ac10a361598535051927fe32781210576237692f93f902f5224e2a08b48837723740dd90cb1fce224a0ddc1bb11bb38d4714826d04e209bc7268e05052e36a2449ce351c0a09e46d4428d839e074432794fe837706ecb058fbb000e0a320ddc0412a1e138c0dd488fa73e04840bd88591c023f223a2d3d70906453a364c64301c61afa291c35b12c114160c580670275140628286c884af589c8cb416f83020454af791e6809b0134541407981ea10da026cb0711ba3c2c4ff8b43111e224c31c84ab062e054433a81110972183cb2491f103a61d1407980eb0fbe1fa412b8fb50e7e526c3c1877f02de0bc42b68079009a148c21985010f0d3c2e9728b0692b70ebc01448dd960e3c2c4ad88dd02924b9485e8b4691bb4b9c30488dc92b70c5c67d895a9e174b944ff4f058cea052418b8f810e021d04178904f201e33da77ecba922722eaa77bc2632a22180c8b64bbf848e0634233964f177e01ac93e83269caf05dc2419152977f06342338bbf02ee556c24180c309a12efe261823d0f5a092c123964f031a4fbc2338b59177e1a2c81484af2892395c268841d1dee5a145588aad080a2ada77bc4c32d5e5a945d38eb717952efe125823d0b663bdc7918efd1786162c5df4efd8b1e16345ec4ef7848e1ffa2cbc46f0b2d19ce0c390288acf19cc2b386929de7191c8b64ee9ac7e4f5a76fc4a30ce20b8c31b860f234d3ac6850956e9d4b3f3415c4e7f857e5b0a6c3c26d04e23ac26b6c3410791100e08084030535227610b889c9ac7361c6b68e7f042a358a6b6c217042635b26c3cd871d4a084476f4ecb93ee0b8452248cd86162332761c4ab240d3aa607a91591d273e6c9ad4e8f88d24662146c28d29ed164e2ed859292d3259c4b294a312d139ee28181e91edd136e03981db0422136a738c4b107bd356e5878ba3130a287c1638d5a9ccb2ec4710caaf17262e8ca268a1e9c17070c6ac8e210422382a72bcbc1175a49045554e538a2607dc2ae4e318a2607dc2ad4dbf89620f6a6d7c51904663f425b4c5350ab90efe23a8477228e0efa279c323030a537a071ca710d0a19fc0718305068e0d0410d823b09e6098c7444b6585d239ea463d61d0a7b3a9c1368efa89e71a14327811d027214d40e8800f024636ba15ec14b095655948f840e394e209047298e310a7a29c427982bd01c61a1c33f848f0902081c72780d70322032c48f83df1b7e2d946b093cb205a19944634b6596ca46fc5b44dbf8d0e081c9968d61279640b43328df11b7d394e1238a709217242c7924e39a73e099c7444e31849a29c2717c94724f2263a6fac317171537c60a586170fb537ae39889489b7f26249ba8984918f231c5cb4ce5932e4c544cd4be9a6fa47c229ec2bd09e614f433791c691c73a541378e8a8a7b36fc538818b09024c44249853d0a56238c5608be917cd238e538818b1b7e238a5f4c3171ca9238e53888e314e214ac15e866f19ca395418b8be91bcf183c80e4ce594e2120498884930a7a0af433f8ce49b7f29c40c583092c0536e62b08f3a99cb19bc5628ac12a264072538cce514e13636379915899f34fc467bd4ad0051072e0e582ba99cb13cca4b82bc94e3038c5c648c3800a48da423cb5d1a9d14ae6df813889e728546dc8cf91b1a33dc15e9053118614ac19084f28a5729149ba8a4089e7193c67c8cf702320adc7ca801d001e19fc15e8db920a6230c3428ce50c5a25744238d8d0d0e1b0c2958535060a13ec27981b103a113ce2798a710c2256ca279d37509e656ca423c19f12ba211a6dcc49319ee33e429e8d8d057a1a1433f89e113d64dd44f792e7211252126c6ccf709024c4467cccf91255131620984c499f3285415e866f208d33de0718a1899d70544ad746bb85ba03c43098dde8a5704e429a84f703da074215ec67f144a124c29582bd0a7a363215ec67f057a038c2958bb70cfe12049888bd2857b19fc55a9473057914ae2958ceb0d7514ae33f8d8d17a606442954697820237a2295c52b02721a5c35d82bd0cfe12047d384d3020218b422686c3061233dc16e82c3187133de0768cf72a0a377a34bc0e30d2e0af435d87af24ce36e235dc67f131514ae35d867f0a56262a35dc6bb290a14a449086850d0e19fca2146bb8d7633e424993d7057a19fc0c58dbf1bce2b54ab08c389bcf0af435d8cf9031636fc342826322d536fe4ae9527200603846ddd40b027533e629586bb01c619fc24989b719f22b840bf91e699f30af4071867f0a5626dc18086bb0d0a36ec67c867f029644646304dbb84c6309412983171de536e633f8bd28a5714ac33f8ceb17a5363607186978cfe2eda295c2bd01da049c35d80e30cfe040429581910d2d14ae240812702020af407686bb01c619fc7d3852b1b191a5e47a88f70d2e36363168d8c9b67052c88c4d8d86022d746f34ceb857a1ebe24f87ae8a5706441a4824106090af633f8b9881c719fc0718b990cfe0ccc18082bd0a562c160bf8e4e857b038c15e8fdd06660c9c33f833306023c92466c2cb1ce914ae15e80e31716038c29582c912f514ae071852b0616233446ad06f132d2336071852b0faa2e4a295c2bd0cfe0ccc180852b2aba3c32295c52b0902119426780d71f4d14ae15e867f06660c047ba8f0c857b14ac15e80e3172d)))) (q (q (ReplayFast.packedGroup 6 0x3e48de91f5003e0ac4057805a9f17052c0af43778cf212dc1bb4761896a15043b04f87830e361a325c64b056d3dfea4691aa9ef7060418f96950492223a6abc1052379141607d850482df51540b7486381d259ca3a2d63f0e8914ae08c864f0642355c80195010a56218c1a44f798c8643fc2b84f4d88fe123c3534f21829655c2781d42f07d13ba68278654806b0c7c3ca80349ceb06449bf48cbac461fc219bc30b04a6232c19b44ed848a13b2730c1512179232e46582ee9b9b33742314dbb898252d4a2a96649b5711a433481411cba0aea6c3c19509263fda6b4c3250c9e35a268dd48d1c112d46240848f07b5241e7e182a10a365262276c64f120e531c2764053a96a51ac0294863850e36ea396c1531dd1192623494b528d2346a14ed1950aae11a4716829c8c531e6c8318679061e1acc31a90d08c43450c39645818c8e12c4a35919b2cea189422794c70f8113b652182fd259a1884314867f097e51ac2d084b1146219248408453215213b41ce858110c61252029c05316a246526bfc0e3251535a60bf91e709261afa68dc32108d24bac3644d0b8962189489e4b578a2614743344b51873a2cb62d084b1084a2c9473083d88f831f04332449b8c4a450424d4a0b8132461a24dc64725fa1894a5486650576126cb49496da3be1b224b3c17f1b5500d60c18467256e3f8401a93ec912712bc26a47fd91262d323dacf371d36085c6bf465b83ba346a2e3cc03181257e45f544e98ce21ff482d43eb86360e5a1bed42d17c10dde1f583952b8905e62568376826b092c09a81791e062cb40c280b3083e4b6c06582450bda17d49e0837d07f21ed4042844b08ba13a45aa93eb0cd6196c78644e98cd613a4786413582f206147818b2d0166107c96d85c70496032c12285f12c7a0df49d583f9061202146b0813516a91d460d1819d1b990cf607a80f1126104d6581896d16a20cf43a890a112ce39d44b9805f0269259e50690691415171e0bc8b2d083e032c2fd80d1048a092c2da85c71ac22c0c37acd331d4207a479d45c7a3de0f742d68b570747360c7a082151db905e67818b2d0166107c6d585c702f2000c125824d048a17b42f885b503a20e8c6b4803d01b10e8e1d180330cee342a32dc6f51886103462a44e992ce196a1d1c0d9006e35845aa8b0312da47720bcc0b31b0e117c274848f092204846d58179073611fc22a85c309820e8a6c3c41f01660d5c6c38dab0b9205d424884e908ba05ec1268f209e0702cc1ab841f02fe04546d5817502f612442748f031b0e58fc24884e908ba1724790d4c706513c0e03380d9277e455a768c2c705be263a1b7c36f22bd259e37a82d505a6259a596c24d165936ae059841f07f21ed424895809b0f02cc00f938b29664e92453d63f02f50e8e24a83a30b92229a32dc6f51336196c5fb4963802a4efa4b0c9611de23a2c13d8f0292c3361c74a82751e4111aea7d846b0d490d5e1ab8daa810f11fc241808686ab0d541ab83f5001518ae4b1862b12c13b36acf89a29c3318242c34e0da6a606e26d5c35509d2002a14cc009003603fc14c4da5802e4f6a6d1d4f5155d22de25a90669103189499d4015802a001c04f482f84fa3832274c41f07ed0ace076882e84bf002400d8102824703d48a2811d9f36058a029c4691c5a4054aef916c80770be445b803b1e9a0d041a38e548077091c1a088e500a600ec1a382f90246137c27484eb0ca20474a0a897b1a6a18bc12f94bd1589097e45b83472235048e091937704be25ec08c951b00a20744440813a8247047402881d1001e048c13382b7235625ea08ec2b3023a543c956897a801b0814103800d002a13a427881d104ce0aca472c2f9142922de6b688b6915b003c440c0030205056e07a84a502b645121dec7952c96002c8de42e9836a5ac428240e5881e0d6c1de4053824e0d1c17c8dc8807758fc45682f912f60be417d834700a64e7cafb803b02f205ec0aa8121040a039472a403b915a014c17d808105f20d1c9cf95f703863954072888120f20484a8d95a511ca00ec7f582e91c15220617d8081068e4e7cafb82f901ca0484447951b1fd607bc68382e98d3e52f45cb40e584c238647a695091831014e17d834705f222b44408341273e57dc029885904c20ba47a68e5480a70d04260834705f2014c83c847b0242223c24884932c5a07c4072866480a7067c17d834705f222b44408341273e57dc130805305d207c47a6866503861a7c72842e9820228e44cf80ef1b4a368c1748daa915b0d1c17c88ad2c7e408c4228035273e040a456d63f11593b1e1028081010605d2456c2f9115a22ac9e682f9172657dc17c8b9b1d8e43bc50a4ec7822a0d1c0bd82f91716091c8624dc982024e0a6e2c037287e11ac3324dc39b86371476882771d8d370e6e18dc904de3b326e1c27d04e2370a0dec207040a13840de4f67863633ea7abc64722820aea7a8c56f0bd63fa27a6c3191715238e90d88e31b813c961368f009d0711a430490dc826f001474140fd826e00d407e40e5885a039278bd5b31e2b3c5413d827d1b813c566f0827f1d293c2e01b81b49c77098c13084f12739039607284949c2b0e544804e1189be48ca5a1c52f00a22d0a4aec32112b938267048e151c2138267858e3b03b23822785c1dd03c2380a3b8c7712341015e9c880569c53) (ReplayFast.packedGroup 6 0x19f43218121064a56eca0b896d0b92002a33ec0010cfa000431295dd0016199407f96448cf719ec3978985226255ba397d3131ab519f6125867b121219f430486270c3e092ca2b880d094a4204945866f2082356a33ec665253a03fc311c5512bfe3554855830904a2188c33dc98b1b5a2284594425984b22732311cd5b2ade1e6c39f961e8c330b1c4b240ff8346002400d819d01fe0a7a101c20312ad14de401887911061f5443640dd81ea59b2000c0010a6e03722b8c4eb086914deb1b83330a6d10e632186c3251610e419345378c8611a43358d13031a454c8878481203e52348f18326854f2e540e0c0f5213106ee8278f90833f14dc7e440dd800211a419984a501ba0a9c0cf8a71037607046a68119232a3bcc80f86090c4652340a080e926d646cc3c041c1837620aca398b9483770ccc538887b038205fc19983011ad22e940dd8e35058e2c720cfc001289615c4234887b02fe433489a927d09ce13bc0cf819d1a36225a2b8cab12b322f62153cbcf01bb000406e8281054d0cde29486090c461f1ca4692ba854f129426487a70ea61e748078469054e046484c82eb81d241cc0688140854f514c19d4281894a13243ce900f0501070623491650c460702140c17f022a46a483f41c190f611a432192910cd506fe241817481bb15c4000833311221b2454b8a7108d2037419391951de6407c3048623291a05040748f95155d04367ca8ac081bb000444886c9061221ec0bf8d87172603d425288b9117a2c3c5d1814b05a645bc12983370e921d2c33d867d0e6a1cfc807872f054e0bac0b087b9050206fc0e080730c3200ac3c3810d01b915c6000889106661b2454b8a712516190c2b88327232a3bcc97d850f057207c45b445719ad215c27e8d259204d3e560a49026912300043218e8f17a600047ca88908ae312945e98ba30ae22e4c129814b2ca53f1606a83dc9f2b129472d4891955e11a443d817f219a44d427384ef033e0674448855d1c1133e60a58cf90cea0bca72dc30d19ef19d40a5833b0e921d2c39f900f209e0bc43308cf69843013454949ff986a51cc5f544f188ca4a5203ac32728a63952000c00100ea19cc0c3846510923e9c240864302da0ccc72d84f1086239bc72783010606189c335901f116708f42ae44f19b6e0404727829524e910d627885d282fb16ac89d4075800201d40be84350e0b129426487a70ea625f4185833a8053052c68e830b005219d417846218166308221ac001130a05f603a932102f909666d68c3482fb36b45d140c18166435203ac643094a0484192913902fa22cc4ff870509921e6c3ce873f201e413c03a89d302963e2c33a8693056e09441798215005101d6192913913161294264879d209e403c3cd873f09660a8ca4b80c101d603cc0a58f8b2af619d49f8860d19f21e2c17980750c420962060c4a509921e748278f9d201e0c94090815d086a452c0ac814706b2030434949ff894a26ec4e089bd099219d40a5879b0f3a1cfc807904f19f2542c15b48b382fa0c9489c84a50e0a12cc264879d201e413c45989d30cea4d140a5956c91671294264879d064a44e420893091f2a262a382c98502fb1c144598fc5264227fa060c0890b0606540be80c107b927fe1929139094a3e4c5b986fd06b21fac5e986750cc21a4c3d68583013a0f7411e80d713fd3f169908bbc8e0b1c14459d321179d1c16990832522723e4c37e87eb295a2f4a000c0010e0a22cc232884922720c245558cfb130122ce4598d4da2720ccc19348b39166251489c830910d63e4a459d1390666064c1848cfb094a22cc0808d4d1b6d22ce89c83090cfe190c312967522821994a63901f2ba620a44dd859b22751c1600087051166119442489809f370c448f448b380021c144a288b3130d353607a955e916726144c5915f0f3a413c807879b0e7e0524186867519f20bc2416c30d029221ac0ae4705ad021c142328849155520ae57d949715851c16b409321155d1bbe8748fa28ae32e4c30b8bd2841b22dc38042039b5a2b52000c333000208341018953029615c43b78ea9128d15c6252819312a2393c264841128be1e74046900f1286456417e894684074a342db81490ae2528c20e876f0e0a1bbc10147059f025134382969d13291dbe31292748ddf5a64754897a8ae30ccc0c984a5130a4af4a398e4f1e4225ec17e896a841b000489c830919f60834a51841d15620bb4556420d81de0e9419981931b6e35349bc42039d52263a045c2c90dde4d7a000c20d000225147c986fd0fd62ad4a568ab080035a0400086fd0fd6262ca56898680035a042b8898b072a0524ab884a502ba057c0458001076a3e6a000c0f301d605242528831072a052425c84a5105a20ac186867511663e6c45b8569040600043b74571ad020524252898b02be15c41da83a91f3719d4a4d87df0d2515c6b40898b2d020e943218985130e260c2c4841d1ec2344c2b84f95a09e1d942c48f94841b3ddc3ce900f041a10445588a3f130d08367bb879d201e3e6c4a28ab1041a2ad27cdcf770f3a413c3b2900f147e261c7cd898a9f2b3e54a69420d81de16248a5820c9f371624a6992b31f2b10c4ab34f91ac3e58648ea473b895e1cecaa642b18306119c192819524be556c2468055244d01a6ae3909880b705fc944844b251e01ac08c907100d2)) (q (ReplayFast.packedGroup 6 0x19c12f8329237920ae2a292dc8c33063425d86188e67063444695888c334b6c27241af8ada00a40c684a50c320c3c0d7907301d21cca0d7c619000215b4014830f035e06349f78333065638dc4b68ba523a60b1c4488a8e8c3300042b68029035e06349f784a50c32593c83991e301d20174416882a8c3300042b68029035e0634199832b2962390c1818e370c322bf4aa08ba48c334fbc00084a50c322b5c9158c308c331864163823d152918ae16390b289cb045423486471b7641ccb14842f01c23a92014c56d000200a427281af061e17f431586b38c8e19e418783332026094469b462b894a574c57a45fd8bfa463c9008c348bfb2bd456a90651eed139601480010ada06bc4b684e523a61acc81744e595e618ac741901a835f11a40bf81151c9e55ac83f829524fa45b43328645291a13942739664805300042b6802919123ddc2fe87a72a522c02014c0010ada17f40148c8515fa06bc7cb86b39d062e92014c001094a396c2528af71eee1e6c3ce873f201e413c9f890870c1200a47798ad68bfb11a4252817f10f60454727956b20fe36ec0748291052a49f472090991c1e1994031900f28721e7470b8f7703b22d1a2b6ca971246119454f856d13a6052c18785fd214e255a2fec67925b6061c4e490c919a22a6c4e0456d952e2a7c0a58f93061e19e499487db0de61bdc80783510e7e418c3bd874b05e20bbc0cd85098ada17f425286b3067218f42844a9f90d625b44c34a9b916e1fc2435cf93061e21aa54bc92308ca00042528a9713b65a045808b73030e43241ad8bc4952f248c2328001094a2a5c4ea867502965a047c98afd0de61bf45b992db030e1fac63e90c90d2612d4a818c70952f248c0008465131a1294b4086751f262dcc37e83590fd61984a5686930b062a5c0c390c917892a5e5518aeb14e3108cabf4923924629c44c5932117a5096612c8f770f361e74831900f1f26465c4d44a71894a25b45e789ff861e574a4cac5110ab925b6252830f19ed259e644932113b5248e00088dd97aa235e990898c91ab273c4508b46912f199c7ec866a905720ac57e4891912e2e9457294a70fe208f444848978ce2225c3f8904f163219542c4823d1535225ea538aa69123413c54f8b18911b11a405d927c9107323c63b8751169d21e657d8ae90ea22a4a436d02526b520ae5758751152920869ac843690271434b4947ef8c7e12dc7b981111f61041e18a81492cee1c1c074810720fd02c607a80b081170c4c045895681630afc05847d591ae01423dcc1490f720c543ea8be7282227fa3ead1e9217a30323dccc0f1f362fb2315caf3174a2bf49d08afa8b3b37244a3443992a225644ab93a11291022e077808a800310e4315859d02962efc8ac900f0e9600042ce862b27de3aa4b098b3a8cf712c40be82ff0d4d18ae21c80f5094a46d433d4439887200045cb44398002167421c862b0562119c08c84a5031a04fc074882d15651cce399833a8ea315149b4462b80021294315830d2ba62f42315c59d087218ac1d8c1190c9e531c19283b102fe05ec46e80b30016016a315c001156510e62ce862b08720634a24473585fa4e6a21cc59d0c5600044268bd700022f740008439094a33da33ec7010377403c3a081ba88c31134230965c8cf700045e8462b80022f4421c95968b3b00042ce89888bd733ec559459d8b3a0004b408ab28b3b17ac7c3859c8c471a2c30b94ea8c333e04380904f0cc23c122f5c001131200046d68ba6832b193c19281210d7e124c65981948b3b00044c48001094a2f4498f84c8899b129487990312ce110ee2529159278e057221cc30b174d0ec6327832528a101d66d48e4508623932008d1910b3a42a2000c00100ea2134000801100e9044e25287bf087603d456040118022190c1998a71251617c469a40dd801e044c96b40118666190c69a80dd002205942f8843881bb12fca5a94551ff50046a99944b002230844848ffb10f221b418583b0802311a471690cd1ff6004406e83750b92259a06ec1150c8645b423484bf08c605fc8d78cb680eb000403a80dd0bd65b2c41f84cd08ca49d494a86090a763fbc4ca85871325037619985eb2d9629c494585b7107e1334a128947129e03744a645ebad961334005883f08ca49d494a91c50c1214ec41285871041152e304945687630b1c8374075800201d41d88101066605940c9938314e24a2c2e485b712f603d47f78da71b5218241698301253a4b3431589648763000403a86c907620c9419981931b92200c4a3949702963aa44ab892312990ec603a83b1000114de0a58ea887630ec429b8609066629c494585c900161b24184854b21064c14409454b86660c042a585eb0c32525c15f89a88c3346c44ce45eb932e0afc4d2454b8202375407a88d48a6f0ccc538928b0be219921d8c0ef076218240a5902687630ccc538928b0cca4a742a885eb0bde14dc966835f07620b5476882c9162d0ec607781011ab637746ec8dd707622e7c3f78b8e8a6f0ccc538928b0b92002c08083010c4619ec3a88ed1111901d6000853700ea24242a586250c123e8c4c28f97131501d61998165032601d2303c619134914de000867d0a6e24242a586090c4a1cba2a5c0ff0cca152c2a89019215e181a397d45712a246c44ab45378c860cccaa683270a6e24248ef467d8002) (q (ReplayFast.packedGroup 6 0xb4c6d34259904e20a41998625291e22042c096750cca17fc4dd8b790aa202341ad835f1aa63964101cfe3038506be954929d0842265a0cdc08b020e0c54073833302e6064c19584851c6e14249548606820f039c0458149066605cc49181af253a0eac4e188a9081a523ca2f808d0bfd039eb40808b866605cc0c9808b061e568a045c17312b2248c0cd83a680db00a4252806d0116080c083864701ce119441f91811c5a19ac333847f084e14ec3048fef205e267441a88331382423488185870eee27247da85c309ca5342083c029024a01b4045820300020ccc1958107098620fc213824b04b24b048c2835e84b30c542528259135227044b4835b058e3c3a12cc3152412474c7a38f490766268a083c2592822041c4d24203894a0d2a045c06d00025a044c6406d80520494000808b0c8e080c153830f05ce10e4187895711a601b2173c12512ae4c5c151802903ae4a8c1738950854f000401481250116080c32382a70ada10e6232883f24b210e22b6d32100d90a9e07780010052049404582030c8e0ccc2ab92a30e5e1824334844f281e094499082a715e9080e58089591f26403c3ce956f110622849518a94811700a40928001094a080c2b685a51292022c2e790508b4b0494000886b0adb25646d68ad68a13265ca2689a489cb02841fc4439894a10e44ab868d129910e67c2877b0fca1ec4549924715d101b6199819312a22a3407782df1b4e4f84036805f19fd022e04590b72c2e0b1c4a042e79eee1e74827879b20c612944ab8805100241bc876867120021f2c306861505ce18f435a85650e7905660778158824b000409284390a120ccc0bf811508d204fc93e825f00ce040c00e84e5105914de10b8d508a1311a48cd8115066605fc93e8329017605ea21cc029284a049400085090a6e10e47bb879d0296403c8ac8b988873525cab7879b20c610e4a538105115613945c54567842a256a29bcbd30a6e4c5c5c94537a92e303a284c125000214246dd8f770f3a403c25283330acd14260928509122a244cb3245098a12049400084a51b760ccc194853711c2237cb324537a94e1fc480785368a1300042848be1024a00042528bd52ade1e748278e83210d1426000850917c2049400084a5066655bc3ce900f0acf0ca429bc17f022a479c89b907e8a1300045ea4501820a007a092c029284a04920acce9302b10ebe338862a824b00a400080e7075e0494266c4a513fd12167bb879d201e1e6c83184cd090a182431287c701ea465c4c744cd894a465c7c58d411d9a523c4c74485896251ac89f866f0d02417c40c87c0824b04944c244218c124c121d7c125131906be3048625035e409a1d5c4b1107220dc89f86810f81049625280ef236a04921d3c54b01de4a7495088a1167d066e2a585a10962129489f848f1f262dcc80783590f3a49ec1ec4125833610842a58125020212142d180ef094a4a741d7932916e60eac1d383ad06b236c46f980cd1a891216077833305fe37a2210c1250666121421082fe890b168407790610d4a123c3048f85164a1e0404495e2824b049407784a50c4a4a742c090990dee1dec9ad83af91422cda092c333075e12142d0812508422f9c17f911f260912166d68be70a6e30aa210c4a516e60d642d24125896203bc7ea810b024a0b2430484cd0dda44fc1ac900f091e2d041f043af8c4a4a746d68b27061e3e4c16f88a48337052c3ed8609253a2352073c0010052039c25b85d9094a10847bb879b0f3a1cfc807904f090a262c8008671163218340a5830f05e2066c9a287890ace43b44078215075e1402242d32108430004073886b13090a9e187848481cf259c4c6931317a900a601480e7050340a406b94a281cf0a042528bcf1eee1e7480782a700022f6c7bb879d201e00a425280e715624c3487d898728ba2e92073c0e711823e4cb32898685031424140842100020ccc45e856d1eee237408c832d0c51237625288dd016251cc55348dd954a43ec5c5456d972615b455748bd97362f54a398ab68a130a04210800101ce142445e88dd152f52d427248dd9eee1e6c8318333065204540bf817b014202cc1f68ba0917b039c5c988bb21ce2e8c272c115098211a40bf949509ca054c9b04509894a2e6c5ea832f81ea46d2140c42100520004284828106660cb47bb87a70ea61e74807879b1f6a189434584a5065e22f408c8628917b0de419d432f86660cb419790990c8e04640748daa865f0ccc1978ab71f023bf2140c4210502142245cc6472c551426000850917aa368c8538aae8a13108407388bb2cc9108600088dd08424c842848421930a3ddc3d3875308411426014868b117a22e42844a8f84a2503a4b6d0e71749248e44189ce9153267c75489c291230d6c796488d81d2405a08bc11700c6050a441d68115ed14260a58f9326520c3c33c87db0de61bdc807873f20c61dec3a582f10a120bba399c35b1579186e18a96768a0318f4280456d862a03d4b3b4415882a18ca21cd497173506be07a88a8820f585c8e9843880530004252856d00524fbc0c681af020e593c83991e30c3203a402e88830c3621e2083c18d06661ccc19594b1111a224471b810715260b1c56a4891831a0ccc3ff8e42911b52c4199832b094a2c0461d8fff01d24a3c5a782c71c6d1cce1998732905b0454234927d20fe) (ReplayFast.packedGroup 6 0x1d1c0c6844d089e052c15a867f12124644aa685c50b8213b41d596750b02200c43a860781de014a2c0d54916f21a8a1d5c421128e1ccc2e742b582960abc885818d084e1d1c227844d21a61084000833312b22b2407782e31b5a173c8cf805315ae0e0c5e2940f231a0a1c6ec42b1952239a2157c2b1056a1fb400083332d0a0c5415742bd8c1e208215ac421056a0af42338ab511922e640829134857b0ad41d582b0856b0ac44038000856300042c082bd0b02119c15a884d27de06345f086070562593c80b92b701d2017443c46078b0221342c082b500022f645df8ba916260c2c8728fa922dd160615a8581061a0abe157898a86eb15049178374855f0abc00045818c36160415a8f871569160615a868117510af61999684856b000415a83332d0a0ad43038581094a0af472d8986857b0004252860f0b02052425c92b5084e260cb2f82bd072a0e4c0448981095a18aa314c42112f5181e00083332d0a181a15ac001056a18a4233818d111a5922314c629056a16047c389448c570f6ca5c83de856b000431593ef031a213435982b50d191ace2338001267a5922346c0010c1e2b345d294d30fd21f943bf87972b06428c074928f150d1a066d6898a8cf70b843ec90a28c57160400082b512f918a630d80010ace183c55b8467022a060c7378e4f235e18b230dcbe10c0f16044c64593837e453a210cdb300010fee210953486ab0d541fd432d81320cb20cdc17f033513fe27f85928bfb01c444e44e5842e13922f5c5df1f11173e2528b728b93179c00045c38642400a2dfc8cd000116960138e7a8b0354dc0004573894a59c22b6d5610001159e32980008aaf17142e085c9001613ea1b6d28d0b821714aee800b2029007600e95e486a30d441b64551894e1be2284c42310a11396038889a890b0c3c5ea40a580ee029221ec31b087910e6200934c8843194ca8943c181e244921d9d68515690ebe2a187fc87570004051898a87530b5caba43a787ce16fa1bac54107190d2e0c19020865f439c619432d884a3efa09ec11502fe41c409e431381c63fda175d25722cd0b9e77994b508d251a484142a78b1e0234ade8f7d08ea0f02141c3272c1909661898eb6838f439c4cb41c1a2d20dd209ad1f30269039e82c833908864522058c5730b5d014e252886c80530d64073400180a6000401480b1172d06be2dd966c821b19c48234053821a06bc029818d0002119c01495410c3603a480b8ba6835f04340148ab300a64b6c00584670052231489a419b80d649f2086c0010052043418a8cfb131104967648890821b00a44c4812500522acc029842700524b6c8698bdd000212dc0298029094a2f2c0a58f9316e64ca437986fd06b20e543f5810d1781049601489890002014c014812525b60c3c2f5412580522f5c0008029024a2f2a086c4ad021904961878f9321ae0e5a089c4b52561043633a86930f16160c073c39307b102c633c830f01ea129484c86f30e7e0514807874b067209c4982408babd204d2036c483218d014e00084cd00522f42000c02900022f7a014c02900da352c073808b00da04940148001094a02c43e980b10666014c7f786091de63992029c0b10226052425b84690cf2388408c91951de614ec304810d01d2050402e8053035e2ff2089c4a50fa60c540a484690226191c0cd8fef22b24c5c304900f0cd21d2c2ab833905a62d120cdc7ed1819044e3dc944d262e30d2058c0b103823bcc304819b1eee40f43ce80f51f3a044c0298732833702c477986090c8e0ccc0e3825902322a3c0cd41c1894a0a0c7bb879d201e07047bb879d209e403c3cd873f096e1294563830f029619e41788f8b0f96159c3c5428395824c5c57a4259894a2a341978a84838f191c23485571a6e19a4300950f020d02c6a5880b1038e41bc16982c71571071e56090e7159d066e2528ac101ea0b4c14140b184962a1c0588a8481cf00a40368d4b00da022c092800101ce1acc000812500da039c0458333065a046455786291eed039e045812500520004199832b2962039c0cd85fd0c4a464c2a882e706be3d3c7a384312ced066e3f6808a81cf049400094b106660cac036808b0052129407385fd0c4a3a3c8c9863505ce071c954819a838f2b3c566867926c9066e0cd82c71e25066e5468a8b081a071a073c08b0d16049400094b10052092c61083af11a62b3a045c06d024a00a4000808b01ce0464234819b02923bcc30482eb204d066e07386471592052c07a96c1204d039e6a580e71dee066c0a48259173651347548c3084b30ccc12c8609260a2e6a12cc67b054e19920cdc33306562b2473f8ad681170004014812500da11a40cd86252326466ca5882e7011617e4a51408b86664aa4a4785ff233609640a4808b2ae21bcc8078fb50f3a3e048348c36811730c40458b3e85cf168489d82a7891e2cb212cd2a92336221c4448af715ae2a5468582c715d61034678419b80da00a46a5819a835f12941ad910324621ddc3c0878b0dfa0ea40af419b8002066caea8bd4833701b40008125094a2c0457b8f770f3a413c84386091de6129400094b12ba5039e0738b01292e2b22083c06b2391039e0738c3b289a306a073d4970f71022e7c0900522dd01b6014812500021294199806d02e6064c04580e7020e066c3e981af12ca0964080899701ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16745e9816f02ee16740868bd48b3b049c2ff861103221672308c6110bfe119490181910fea43249128afb15d210741768aee8c534b6c3fa8c8105da323a308c5ff0c222b145638ac90c3712ac99f461181da17fc09381010c5a0fec6fe45ff8312049c6e445bf8c6e5a5a2a9d0e7187105de0b7817706620aac14e84650002154c96d8187219250946278c4505da31722a9c10d06690de60008bb684b719c400085bb21720dac9348c1c82ef05bc14e817700022fec6328c630c2203b476187d10dda493a0bbc001176a46b45db416f82ee154c1bc85850b7e090454e816f04b5161600089b1132e25cc2b6c2fb11690de60bb85530b0a16fc5578181094a17fc7bd837917062d9c5c08b7f0c6e15b22ffc32f26ae2e4c2e7c3751745096e5c1814b04b50cbe643832f181517268738ba28b7f05dc2a983308b0b05dc4c28553a10a154c9e6800122a22aa21c8c637096e0e422b6c0f50c26159e2a091c28aaf00045d94553928a072c17d82ae82ef05dc3d6454d91be245c87388d0899b185c3098c908763185c3d841a7a06a16120bbc177034e26141988aaf03020de618f823b111d05be18f8795098205ba0d3c379034e0a7400e8aa4853b00045c641a78762007455a803515664fb407481a6806b063c14e9620803b063c08c831f003a00d21d8c001155200045db8619066a0ec423d4485a8aa2a5a23dc00117690ec60c183b1061211ec8a7437992f6072c4a2818920f2120c242898b03123e9c4c484ab0c220de48004485a92e276a1bcc7e90efe45120bbc17717462f548738b92838f273c0e389a4866300045d8417782ee11040c7874506622adc1bc8485099a2b4c55c8ef70692089446344cd8e8a063c55b848506f20cc48738ac7158a521c77b8abd1df6090c12b8ad0890b0de491e8ad521ce2b1a220c98d1c3e25f21d8c611076105de000844102ee2b2c57190e7157505de194800102ee051c5dc8b9d298a2e32220c0011322268487389b88843316c2c48c42876312ac81b4375858a491219ac00117710ac62c489ac855f062472742ab80022aa20e5c00112fd065632881ca80d304040778de880b71ebc5cd400180d2457c3d387530002567402d4069855601a402d8001055e54940ca8aae8557016c435842080d3016c99082af174636b402dc2ab00d2457c3cd90630002528402d82b1066a0c2455b864f262a43d455a4335ab2e01a2158c0690b7e0ac2170c54d0aa6155c36242b180b62a9a155d5d500d105a6226954c80d31724266848500d21084170824b0562129408c864f298e01ac0a482af061a0aac074928502d20ec4b3a8105179e0cec9d6870722ee1d342208443021e022403887970eb6148c07980eb03ae0abc000854106ea458c67088ff11fa1b520b4c30d094a00040a482af179e2f1c19d836b0a8210243a5874d02d2403c3ad91ca85c30b84157814900020c3458785cf179d0b86327867f0562046419989092a5e17142e084ed055e0c34000856d05c2052408c82af06660cd43a5900f1726531caa494610bfe55c45de4523896210648ed90f10c6505a63a4874d1f6a1e5c9648168899b0abc0348bd3061a0cec3a5904f2b160002242c0692a82148a1d8c2af0ada2e4a034c2af155e016e03484cd000201a431b86af05620abc2428357061e22eca5087f90ea60ec45c9805b22ea2c3a1d8c3b100010d5e00580b306ae2462242c001055e0c3c5d182cb20ad0ec616b924484b72dc4a628b6681f303e412d91fa80d30ac40008485093e457c84d879d201e05fc03483b10ace01a60bf915f0f4e1d4c3ce900f0002426c24f80692cf22c1a1d8c3b1213203a49478b148acf0c4c8af879d1f3a00048a28b9a890b159c30d82b10ace12141d8842085c30b8458744858ace0c4c1578001090a303c64484ab2229186e15791d917a9159e1578ba305620004165817f1c81148e1578ba288430abc5ea436f8ce21952158c00108420dbc158442188420abc1998165032601940004421884226340ca894488431c14158c985055f186c2e48001084217642b382b1055e12bc25281490a464214359867f055a18a4888952f061224942db833b22ee1d3c3e285411dc608542f2462982ca0ccc1868541064e3d2a291c2af0c520bf4359867f2b821cd430492c10666000415782b108425a1417e867b1e5a08f4291462980020ccc15896850c5110862e4861b0842000419982b12d0a261c1589541055e000419984af2d0a05948c0844d0d1a59d435984af0cfe24248c885c50b8220342c046b386660ac4000968513191a3639d89aa8843000419982b12d0a1084b40897a8d030d6c4d1461bad020ac22e7c2e111450ac62e482b087571e5c1f442b5a5820ad2158c2af095e454c15842b5aa9e1a8a158c0010756173c34082af095e159c15a82ad0c361084158894715223cec17e9085017e032c06b8d8f0e8e3d74046844b08122534651894e8b9f052c34082af095e159c15a82ad0c3600044a980ef05c6173c8cf805307060e1457284231e311a0655b861b80020ad415784af25b6186c33f8ff7030e4dfc3b885b709aa0ffc3408567055a15047344681894a0abc2578ba51b5a27144de862b86d60d6ca9592871ff9186e000861b1012263230dc00113aa0eae07782e31f26173c8cf86f7070a4d5215ac2af095e0ccc21390d32216) (ReplayFast.packedGroup 6 0xdd633886552b7a3002157cc130caa3042091c14927de129407a84dd055e4c5c0918c730cbe023461c840f06b64d6c18e863f2a3d048e26e80f50c6e0dd430981232386593cabc42afa62e31bc0918c8a834f052415784e9133a19c42de81a689d30abc10785bd0fea04042d983b101ea37e2157c4e912f5069eade8992803b00749e681a7128e00ec15741a7803a4f340d38101116a03d41a38893083a17642ea8dfb0b76260a0d3d3cd095e069c8f28952834f4f348698986803b083c0d38467031e12949f785530ace2dac00e85ff0c322ae45638abd0c7e19c4046876b22f62afa00ec5670c5a00745628ac72a5a2af200ec20f0bb216cc5b58305003a3cfc9a383192c7e3c8a2b3c5670c321fd45614619831e4894107867b0bee16ca2b3c20f060a1374609862d041e13742d98b5b269e2ffa2a9d3ef041e03d42a985d90b6618642b3867b15d202342c68d9312c637e233dc18f1f4e120c1078115204621140ba830512c637140408d608acf186410785d90b6603d4316856707f62ba4046858d1bee258c6c84567803a159a30cc20f0bb216cc07a818f08ce185c2c586190bfe37e47b68f1f0cba0a3c7928eac8c33083c31683051e7d154e98b85530c321fd457d4619831e119c2ff942512d9154e107862d0aa6137457d4553860a00742a986131e89069e10781a70b7a1fd42d981911cd60ec630c89d30b1e26f20d3c1a7076118662c5858d13810ec63168101076226744cd8993120a15468e78268834f12940d384e9133a266c4cc86710c6e183c2a081d289d318b408083b181ea37f4183c6170c26275a0d3d3490312251c98b895682df05cc0a281a702de0c1cb3386ae860f00045c6814900021a320b7c149041e000418383b10aa205bc2d986510c3206342748bf917de474c0468be31b020054b1444e9841e0c1c000869709d2311407a808d1bca258c6c044e9894a0524338869309d21fa437d867a8d2f0634b2791e320e658a47848f0b01c23a741368ef48cf7000460e80f502c51866000899102020cf46f2416f8002352c4c8816f136d154600084cda7de25fa1d8c20f060e000442341a782e6051426681cb2cce00040d38abb262e2b820d3c20f060e1194000861927de352c48892db0b6619440d3808d0aa236020d3c001188a2fbc6208c3d183a19c40d383b08ca319442c5858d1889194662e858f188113360a284cd039516fe1ad8c40899b2df41078001060e2d7431684cd1c9915466d2801512c604f2266c00103062aeca4b8ae0838f083c17f4173828a05cc0e38bd48467083c18241c78292083c19a81c7279a063c1199487099a306c60284dd0b1e48a42d992d2899b063c91283ff290e4f3407a87f522f613346478c771902163470a44cd81ea133404681630b1e1542266c617209631c2159c58f242508ce9e68233279a052407a84cd09ba0acc091816319221bf43f594da85670acc9f78c7685674fbc63a8c71228a473c93f41c7866a267c0e382b313b622d42cec34720510ace19a81c708ca0acc4cf8149095603d430b81610dee1dec72342b3811a270c0c890c8838f267c0e3833482e700040b98c0f133e2fec56482b3077f240c42242b380022fec9e682339836194460c4173828a05cc5ea407f80fe05ea0b9c20f066a08cc07a8173279a00d41828ef71e1a37a477c827104da3d1432e8ea082e711944ac81732cd2276a119c335038e4f3431693cd099a083c1828f44838f27640a581231cea270a0b9c4ab12b20624b35948707fe270c046858f0aa20efc0b141458f5a05cc0a281c704660acc2c2806905f62e622c2c0ef1f590ace0a2867b04672e6c0a281c702e62f5411982b326560dde3048fa285673e8c1bb84cc84670acc5d54173828a071c19a833100022e342c28127020237c4076800106f2528c0b9841d046516160008b8d01da11be18d8109029200043ee846f1f1a18dc5da41c78f5a1acc34b81c70b0a062caab4585828a16fc5ea89970b0a16744e641c78d661a5c2df8145038e1b5433d950c8dab303c61b82530daa322417d8ef71df11b5661b9053181d1ace2df8bd1028a16fcae6467b829219ea34bc3310b7f16fc842869705f64f3408088b52abe37a2357d4a3029200044c8833d0846014c4d6469796fa072a346d119176919ee9658d8c8cbf119c0c792b700ba4fb407493ef09ba593c6398c8b0ea22d322b3c55309ba0dd607a84a50c6e0dd43098567174919563388637057a183c07481d32ce639f2328d3ef09ba3014a968c148b7f05142df8241210917fe08c8647256e4becaaa91948b7f0a7419a83790b3b05240b7456d8f2e197a21dd0b9183d05de4d09685184505be30b911722b105160b78177028a10ec5c9816f02ee05143d681270ad910ee842837785f601a6093806885b30b4455c4145853a05bc0bb8145066108ce2ea81951bf506c62548376828b00045aa8145024e03b434b4195976616ec5d741458b3a00040a28ae3029616fc56f8465212505162ce80ed0bfe0b74328814508ca191c2a58666828b049c08082dd05b2048425780ed00022ccc47988f10cf2052c813843b0c123c5413886f3036208cc39f86a3028a1a0c18481948ca30004631814b08ca191c7e845ff81da049c91c459d866a000439c8b9c82ef05bc0bb859d0bfe2e4a308c31f030a223a2ffc16f02ee)) (q (ReplayFast.packedGroup 6 0x65c76e82111b060f3c1ea8f351e5a0e0c05a41978e0a00b475083a71d823d0c1d28fab1b3a065c6c186b30056024436e83f32c8e50120cbc223005902d60638d3280973a8405a8f3b032e3b7401684fd1a663d0c2b58705074a012a27ec705074a169438986df038a0e1427e41979d4202d40388197005913f679683d51b05065e7508f3b0a061c141d282231f8e360c037802b012a1b742bf86f91edd02d67508071005a3d0c38283a5016a3b742b58197080a3b040ed8d330097031c6c186b30095101601683a78a1a17d4b4941979dba3d0c58181fb03e234cc76084db281a360c38b83d50e1a00c479640b59d4201c405a8e5d03f6351a05ac02d1d4201c47d58d9d1e8634cc01387eb1b063f6c36e83f3016a076c3d58ec0816b2c0ca02840480e300b47a18705074a083c117821f1b063b74359856b009756b40e2402d9e861c147a0802d00e2012c76e82150169012e1078f41074a0e9c0fa943f28f63f047de8f3b09c213f428e8ec11e5a3f947a2834d1b3a012c3b581970bb614842b294010a921c5c3cc87910c1616421d3cf411d42085c05ac0c71b0501c6016820f1e863d043828d33016a01c476e82151b06243c79d8b23121e3cec1e687d080e334cc7a085650e0a0e947e08ec100e23cec2ed81e316460e9c6c1802301021f72038cfc11d821c141d2890f03ee360c7de802307ba030c6ce807101221b741f9874f28090e9e1e680b91e6a0e9c6ce43d7835609ac786827b04da09e47a28ef91bd21804a8740b59e8200b475082131dba085c1078ca11b0500b67a18f410e0a0e940168f3b09fe1edc38f80b50a4e34cc3878ec10e2a3b747f694071b3a01cc1eb471583ea08643b58b028e1f3f0476e8fed0ddb02ec6ce4527816a3d0c38283a509fe1ef436f87b70e2a0e1479685270eaa3b02293c705074a07b47e08fbd1dba089c6c180730046025205acf430e0a0e9427f87bd0dbe1edc38f8ea1016a3b747f68d9d038a0f5e05c8d82838b00ac7ef40b58e0a0e9427f87bb0afe3a842d28d330f6e1c542ed8565038a3b040ee9631280a02d46c141c59d4216946998705074a07bc7fa87a51b061be4387402d9e823d0c38283a5038a243c2898d8307ae34ccafa8edd00e6501c39286df012a00b49398f2c87af243c6c18705074a008c1eb81f71f820864760874f16050f5eb288edc838b3a843828f41038a34cc0638d8300560e9472e80bb1b3a01c404a86dd0afe591cb1841c59d42141c7a183d71b0607147608ea1004e3fac6ce8fdb0dba15fc376963087af141c7a187eb1dba1c8c76081c58092076c29383d703891c8e7f58d9d1fda1c8c2bf86ed10cd1fae10e8a068fbb367403894050e8b551404847058e0e34cc3828d5f0e8a3cd23e0c1f72c7a38c40dc8fbd0c4a01047968f45086237a2382cd330e0a3a8439a8d830fb61f0479d47db9a661f666af87d1870e3cd23e0c5f50a1a5a4ca278ec11dba136c7a1909f047a19b239acd5f0e69023e013808f0b491d161b1873c8e0b1d147a08d831abe1c123dcc0bf1c9d1ec6760876b83c23c323a8c1eb1e191d3e0ef8f0c8e0b1c1479a4745819e031c39ac7351e691cf61c18f2c816b02d46ce47358e6a3cb4699926d0a221cee1c38f3a8e6b0e0c69947338a3208a4a3d46b380e601c43598edc8e5f357c79a470781a2393a382c3b514351be60f38f0c8ddb079478646d589b63b02359cfab1b391abe50d840114391a5e0ed8b02861728641858a168d1b286433dc30f144d197e5918f3a8cab50a45134593822a164a30cc409081e319a308ca53126253c452b45ffaa4a24aa2e7c35b13cd172649389f313de171c187867905c6468a2e3c9ed0a8227ba2dec35b14c515b6a058ec0861b0c3450c456794d2054441845538c1e4df22a6d4ad265e424229bc4a70f9511e656c858915c110160f88ec086eb0dd463b43df87be283c52e858f14f10f7e1ef90850b1a29821efc58b25c50e667868ea12c8e0794a058d3286eb0c6c574434b8b16163c638432f83862152105c08507b20f7c01f836509c2082a174c6370ce20e6212bc001095212ac622423398c2019457041a786b62b62014c573005211e20b9c0ef029612aca5687df0fd21e2c37d877f02c20eb42b9416f8c1e26d20a2c00115ba095c56c412588ce0d2a091ce4b0a6e3812034cd771d1a085c784401d81da01a400e40ed828a03b4092803b053903b600e812701da048c1a394e4824b08cc0a24123838e051200ec01d1726048c00e8145041e04940c581a708d205cc0b791e32a623c2ca748b0e82e7048c123801d024a069c091818b028a083caab854d1dee11a40b982e9065e238c0d28e95058223841a0920f1b463a9a0d3c123048e048c0d3801d02e618446d1837517a10df678581b5008204ea1bac637245a1fcc2b68b0e865f439c59341a7803a05cc19786370b9d05be00e85c902e5049600e898482470cc400ec173028a05bc00e93cd024600ec73a81251325048e9e68101116a03d41a38db6803b00740d38467031e048ca4385ff06ea13748bd922906fa171c609437d841e16ccad58bff0b1e4b4a1bac18f290e083c26e917b0b664c5c2ea8bd906fa3dac2c68bc2855f02342c68d928247063c2338149041e048c9f784a509ba16cc1578b6b06ea305c601808d06b6103c2028c0909d310746c592af1ea5) (ReplayFast.packedGroup 6 0x2d412690e104820822121c2171b05032600c8001036a2c2205ac0c9016a17647a083d703da15fc2b68f3a8193090c12380c88a93006400095b484873b747a08ea1042603240da8241160506d6750856b07ad032676e8f411d42084c05a801900020f5c5aa823901923d0ca05809d0e69032610985db0bba3cec79a80c90e4634ca05ac1b5048e02d20dac3d7016a090c12681b5162209042a4457f8a2643822a4cf0d25c23cec0f58d3328f6152428e9641170906d67a08edd049a083c10a8d83121e00f422c81b51e1a59045eb4243816a3b747508f4104260f5c121856b1621090e1218b030ad73c340f281e70ad502d61eb80b503da02d47a08edd0032000475082132b6915ae79d941f1a6502d605a83d70afe14d4a058f0d1a6600640008593166215ac2c845939a6617c42f987d11e7515fe05a8edd003200042bf8bb28b2307ac79d457f9e820064000857f1b06085420a457f921e033c2fd40b58032000476e8f411d42084c5aa82391e1a006400082451662079405a420989be138410481d08ad7144c2ae45578c9e193222dc7270bd50f5e1eb824708b50f5e7a080190002116c2b58d8307ae07d42ab43d787ae1f6c79d456d8bc21cba2abc5571d4115ae1eb80c71e7634cc1c380cf1e690f5e00c80011e82116c0fb8ea107ae15966c18557842e56d21ebcec108b602e40fb8ea103f634cc0138f410a0e075c6ce85571dba01c41eb8f428aaf084c2ab455f8cfe4e6a2abc4d90e16219a27fc557144113f6241907c88b7116c7a08d830abe15ac27e856d1d4215941208b031f7a13fc2bf858b162515fe6c1801904822c0c0468b391abe0f722b6c0190002085c581824116622cbc209872e8ad7157c22d84fd0ada15ac6c18f4104822c0c10a8cbf1db915ae00c80010ad515b627e855f0032000422d8d831e823a8410b8b03048215ae5998019000256c46dc44fd8abe0064000845b1b063d0427e8ea1048a09345aa8fbd011a493459545658032000458444fd842e13f22afcec10e9e1c1c6994549a8f650fc28e86648a731204395453189024982293c33d1321148624192aa89ff1a943128d0888b7116c27f8071043a3d047a180b9019e367479a808507ce17741fc8bc889ff031c7a08ec11dba34cc27f82410a423a844878fbd0cbd1486109869689ff3b0400c8001018e34cc2908ea1044e13fa290c1db161113fe4878fbd1e763cb41c280b488b7116c038821d00323d0c00080b9019e09346ce8f35010a0f9c1fc8bae88b7116c48780191e760004063824d1a661d4458444fd848a2c0a22dc45b04863d0476e8ea10426351a22dc0191e823b747508001042610561228b54880b2ec41f9c001143d0f3e2898fca879b1b4466540578272015a02cc53527f250ac0e883210c9e016435f848f0aee18121c0c3811e520e1c695438187020e0c697434d869a3cda103c2071e610e9e0e781cd09be000c0dc43998afa1b021a6ce9b04263b62103ced704263a620eaca4b2a5629320e2c5290a6219aa0dac45b036a06e431386648333083c10340db924a075204bc5290a26157a04ac41508964f42037c45309161af2018c1830b2500b666d8cd3086232b200cc02d006217b400c82290a3215bc2d7806f1e761ccc1d3406f8a521f0200cc02d07323a84018802d0e0a0e9400c8d33012a3b740638d83005608440e286dd0afe3dbc2818f3b03f619b200ccea100621c141d2805d00de3b0404b8f3500323b740cb8d830422071436c84d901b5065e1ea873c81b71ee46ce4019806200b43828cdd19be068410f8fc7010a006404183f30a1a14a492986d2812f3a840188705074a0f2c1e78f2d1b06142c04a8edd0422071493193f6812b5294018406f80ba00c401685ed10260fca018c02d00623cec037809501b501be0378705005a3d040188f3b012e0254699940b03ea3b0429280d507ba147c7de95f5041e3b742b48fd30dd902560188f3b00de0e147e18f2c80df00c479d802d1d4201bc37a81dd0ad901be382802d1e8200c479d80971b0600ac10b83a52c621c4c36f81c5012a3b7403785d681b734cca0587b0812f02d43e883cd164100c601685f10a52394c0188399005900c601685290be200c47298ea0809708642bd8e0c80631c14016804b1d8200c46c18f41074a085c01580972c6100c67a0890f0732243c75080711dba084c29485f10172367426c870b10ce00c46998f2d03f62652038c57b0f49012e01685290be21c140f881d10aba13842e9839b08324fd2016c705074a3d0c016804b0e6634cc0388f3b01b63b040f181971b061acc01187452819065e1ea8b2281b701c479d802d00961ccc11481ed1f7a2c8a038c02d00961ccc699851904523d0c48781f71b0606e47de86b3004601047968de900e23b742028ec10092024604887170e9e5032048c199069a1b1c21880db1e8a3ee477c4071809600b4114851903ee222a025c02d0e0a3a8402581971e7601c46ce8fab09fd01c675081971e7601c476081dd005a3d0c38283a5280a1c5c36d84fd1b061acc015809080e3065c79d8ea1009600b4382807109ff3b741088d8309fb0f3c1ea8f3507fb0e047964071832e3cec7508071005a3d0c7d58d9d010a0fcc0f780510a720ff406a8f3507ce1be44fe43f39e760e9e3828d33070e2c8c1e58f34832f012c750802d0e0a))) (q (q (ReplayFast.packedGroup 6 0x12b40ab93190bfe27920abc01326fe0644181809d084612b42ff937f030e0e02061c21f032d004e424846526fe064400980b794fa0004630401388462124225844726fe061c0c884ad01861be404a839b23e64ad42e68ca3002602dcac883db2536145c0048007215e055c0bc46f9a6fe0644424846508460c0c37a87050df215042048f5d047a1582382ca6b0002313a37ccc5d000229e237bcae1000227c237ac2450605030e061823318c91b9e23b869486ef0ddc86e46e381da24aa36fca5114f6585c5d243e794a2299c53d83e7174917ae316899d29ce17ac07a8dde8dbb2b1ca8a85908db70524084812c8dab0be407643c185ba16ec1e046d1a63225fa048c09114a51b1e0008a7d1502028c49e46b795b22b8c56d877315c104a61b581290dcd06ae01581aa8d6719e4178421f8ce2000410f8315277a01622cbc0c312790f0631b83c10c26165a34bc001125a0b5c013409194ae19c404887df20c61a34905412581221fa43bf81252b05058607786710956044c37987770fbe05842b983b70f95154e33a85410aa50ce63b683388cdb15042048f028b27183c2c9464d8002153450d412da08a03bc096463d8002285230ad52d13cd18063008ad8824b03a4092460d91ce000442743518c2a18341a892c68bd754542f543ad81de0eb46d84255894a183c842858b0d1e1fa43f2877f0f2e10cc12a9121046d0956b2480e927da0d6c12a8639186118ee98c89788c470ffc53e8a81072229aa305c4a726b624043bd84730fca1a4a0d7cc65189e06bc6224605937226dc4d68773135d1806a968ade8bff19d425180910bfe160cad487de8bff19d4251860f01224b3c97c87e88be712dc3fd45dd8bba26ca2f8c317186117b623392b68bd7267416289a888df03bc23745e794160f72237c46f177117761688ba48053052425c86750051176e8848f74875b42b46ac414595c60514565416f895605bcaa983ad293508de4ec821d1385074e33a81d280531294077802902ba08dc37986f70f161dec1c992f70ae5175e4f082c513c516165088aa1171216144bb45b987120dac4d745538aa602420cac19517710ac615889b6863b2b8418e8c248aff509c2bf45b1946a29f449d80f10c4516a6b4289e48b4b12d4abe4593a90644822c8c10902921294077909721e515fe18c8aca8adb03bc9d890f2805300a48974173896e05ca2b5c3330a6e5a141c045378002136e2ff8380856f0a1c15b4471925e4804493443d800215344ef435d8002289c26d83398aca053e96d80010ee628720a6d04f087904ce3b2904f2acd039e2c48536808f0dac9634025862a0424000886110ba535c85d83390c7618f4238847508ee05340a787490e961d340738fb5253e1adc3b290c1223a29ac2db85b90266028402380252c2a1e1c1ae8a608acb000450d455785c60c3c33c969a8aa30b8c83b8bc48a9300040c3853505c6028c2a443ab800224e449f892d124e18dc16b92db220a0eac49a4549a25a27ca29ac0010bce24fa26dc001144102c60c180b080531bdc37e877b005108ce5db81cf01de28620f8c06504662b6433881f08853185c60043e786d612dc31f925b294d0e2e338863722260e2a1c0c00113bd08be000821f9dbe249a10ec97903fb15441b941f18aa202420e7c60f094620820cbc001144d030e1718001150227c408494d8816b000451140b188ce49f2054c0011449029e15c828503f9024625181c880ef000450b4059800224aa02bc00113e9009e251860f0fc100666998d5f1e6a1cec02b8f431a660064011824f016a08bc0138d8280af00640584027816a143410f82291dba438436a8ea080331ee469980191d8207c401340199a660064013c7d91e7500666998d9d008e075c01181f71d42009c03b8f3500323d0c1f394050e361b5c37180610152049c72781650325006605a805900ee3cd469981f71d4202d428680230032015c6c1822f032e16c203bc1f71d4202d40118019019e360c02b8059a94a3b7202bc001042256d2011c24d00ae34cc01187511e75008e1238023016a143487040579a66008c03b8f3b0fa2091c1208b03004601647a18019016a033c6c1808d00ae2c545888b0b0832506a03bc81301690166123802300b202d2011c24d1d82008c79d8d3300ee030c3e840779a6636743e880b5019e360c3598d33009202d43aa871b16461b8c1e580a707ca10a2011c2471a663b0402480b50a1a01dc7d58edd01623d0c05c8d830d66008c26d8ea1045206e47de80411e5a02446f440b18cda02d203bc0b50a1a3b046998d9d01623d0c6af8f350e9e0f9c02480b5281a1c6c37180a7070601dc3598f2d1dba3a7c6c140b1816a091c336406f8702087202bc06f097e090409c80570a6a073c240849309be02c229ac5572321016629a856f0ba250ac394824123c2016420c85b28413082467940db881a036a1ebcc5b000229da10ecf2f1a5a0e1479342099a46084468841b5823657a206dc4011891032670d8d50802316a400840b587ae02d47e08ea1016a0f5c06481b50a6a082411d824901b63fe2104cf41016a06d40388d83042e15220dac24707ae07c479d8f41016a0064000824b0aca3d0c2ed80190002087404280b9019e367479a83f907ce312a064c3d7016a21a47a08f43019206d41048f3b0bb60934588420987ae) (ReplayFast.packedGroup 6 0x3f3423e84d2815f087449682bf125d00960138281144e286401280af004e02f40c681f0817b454c23e884d08ca12ec8ca8ef30232593cb3040af909a004c1ae80a8804b02bc05e8471017a05340578013004a19e4117960f0c9a278a05ec02708ca191c33386090026286c51284a7017905360138013015e286c0a6814f127a249c730892e829f02bc01380131436053433c83032c1e278c89682df02c105362329181092e191c95186670c12053c49e8927029a40020a7c14f017b02f4800402594f2291c4f882c90049053e4f88a052ab2042416f805f0de21e02057c02708ca12ec96d8187284a134c23e848304aa053c323812102ea118c05781c0829f4b6c0a78a6b14f20964523414fa5b608dc0a783e684eb29ac53c949f0b7605e212ac027284a004c530833914b908feaa7836310ee358a11bc9350ee624e2061c4a7018508ce2539625077108368488151041908be36f8a78843f28a40868a46843b0b2416a8a2883e30c3caa5417386d617ca0b0c23f13ed00a60098a1a804f130c01381f10daa009c261802901d9044e04682b28053058410e8013004e07c4252819100520bdc089867506b61294715835b054e25da089cc9113ae42148bd835b029619e4046811318fd058601384c301da058410e802703e200a417b80b116c22e245c2867502e505860f884dd043a009c01484c3003a0bdc4c491e5090613740c880ef26b61ddc83180b116c2161496d90791712052c8cb816116dd08760098029178107f60a5811c83e3009c014847a80a7052402941cf800203bc29341af88020d6cb368ded0b6e42d4aa785fa82b30234089c40102261d8c3ba40298986009c00e802905fa421417c8013024a12bc8a98001016225fa0abc35b023900a62618027003a004c014815705ee06440ac81af039e21345c39506839f087431d858f0b2506be98c8237109a095463841598322421463b835b029604744ed884d245216ccaa18c8e823b03bc08e857282af00a4013800100262f14632931913722134a968c5e8053009c0098029094a055c33882e903921fa43bf824d048e09a4abc41578026009c01481910986007417b815708ce213467e917b24520ffc9bc8c6f072231aa0abd0851786262c058c08d02b100a60138013016200a2092c001175902c633882570002073c0e480ef0fd21dfc058818d024a07c2058c00104d226b2014c027000223d447b80130052063467e81f12be202c2014c001046626da013c013004e00a40ab417986d63ff20abc157095e454c49d8a3514be0404078835b1bde4b041b1835f06c237f46e084e3000e09d41338dd282af297c53e84a7146a29fc061c35b0c2e4d6421940298052004c061834711ca184c25793cd2216340c0ab8a6323da29ea0abc6130c6e055c9ae91ed1271055e4998a5d07822962061c027002618b40618a631502183ca96822f109a29ea061c63708de29840ab80c3109a29e2061c21f14c1028e0d78c5c8053009c00980c3005212bc8a980a3178a28e48c1893e814718dc0518a4b14564d7449840a38c6e0ea40518179062a4164a6b8477021244ac309892c82f3448c4f040a393ce3d7c4994029804e030c051862d094605e4014860f13e65a1411741798b520e2a014c02900ca05e2014c18d00521a5a051c3b30145030e01380130602454486980c3178a28e4a5f8a7a81874b6c06184b51495030e31b8165075615442ab935d1465009e5118013004e030c17c82f703fa0af2276c67524d609a20fec46f14c607f4509446f8c1e128c80087e90efe5aac21942bd93e22a040c894f1127a119c4268cfd22f6188c53c40c3857a009c00980c3109a5a1430a89ec81870af4345802701860e2e498823314ad0af601382bd16fa0eca15ec02701460af430889e4857b152488592410b9104a6ac789e68147165c52a40278146128c018801325b6183ca5d8026817b473caac40278c1e298c4998a59096e18dc15e802702524002051c0312d52028a018d635006202f405840a3871611bc17e9085095e004c0c392db21a613541ff80a314f629b425085bd0b1a572a051d2db096a028c29a44b5949a2cd4528446f8d8e29521c5c013178a292c0518932861b36dcb478e6e85570be453e422f820224fc9c48dfc843f28dc9ae893c82f300041c589e082af52fc51b4013895a454c009409582320ae2009d37f0322004c0e5892a80272124232937f0322004c23d884908ca288a009c01326fe06442118157012a0bfc2d5809d0a72152c0be409582ae004c4248465089e11349bf81870322108c17f85ab013a0f7429c8e7102fa0e7428d862f09d605e404a80a3043d05e6ae8919102f2174a10fc9f3275e28e2098c4b50261055e0098849089a4dfc0c3819102ae000410f90f5061233ec554421f80024dfc0c8884908ca061c23782aa82af004c9bf819102ae286204ad37f030e06444f2810909720c3452b92ef0c6e19e438187090f0a1fe41b586b9012a29320abc2e32a4a055a0bcc4ed2a99055e4248465089a112c9bf8187084612b441d907713e628c44f685c7055a3d7420480bf194627a2014d3190946183c014810924aa28e476f8a2a8053279411789f280272124232937f030e064421184ad0026055c1818179000200a456f4179816a294a04ac5b70129055e9bf8191060602742118013030e)) (q (ReplayFast.packedGroup 6 0x39c00d80470052053403283d714a61624207835b0c1604cc074814f0e964a3c233901714062914188916e829f011c00d80e7029a0194529814f0051053652a924114f9039e12686f4805f00947d384f1244a12042f7928a8037011c0b28029004a004c01784af05f20bf4842876f002e0ab400d8a5114a61634250840f0a820d6c051841d2a722932051c541081e55447ad401b804a00bc02382f90036035c05140a7927629a41759090814705940b487468037035c0178025008e059433f952f0c9e12bc25d8d3d0e8e113c00d85cb0b9a028c83586a2814700bc3a3844b0036113c17c82fd002600940238165031a005c33f952f22220c2432784af0ede0ab401485830d3e49dc28c80d1017e093c1fb80a7072650dc07480a3081e2402051c3d712720544abb401b805e009433f952f05fa12bc009804702ca0be400b8029212a1a8c96080cb0b59005e25d84af0cfe34f495a91810146111c2268017003646442bc93dc805f039c0c8818d005e05320abc93914ce19d4106402f8606083c0098465004a3de4023802904d649d41448293052a289450c92750c12190c232816502da055c2c4843d005d055e49c9091205655620a6c18d0322039c023814d02ca00a450c856b029f0f5c2a6893a829b29f452a952512790516146813881ef381c1cc402f9bf23c047568f59005e03dc28581ac81cf064437a4047804a011c07384af09aa109c20e82fd0ee2421417c8029002642541e184fe81cf011c014802501ce190c7d384f1244a120435e85b70bde107408689f113da40ec4f4410da44a107401284f10c863e9c24086bd0bde407c93383030ba6138445940e7808e00a401280e7021a27c44f7952d13d904369338d87021a294c52a952d14a104365118a25021a0b8c165892b1d96119c0cd410da66618e42a98ba481cf00a40128013256a039c4f889ef13d2173c250860f072a100413485872a561df429d85b70ed20ee42c184270bf5039e01292670de9030e49d893d238224d2051c67f095e460422691912a9a17142e096750b01011e0c381910702279201ac4f1251a189484f86a2804b130c0a6802501d9009e9ad89010ef611cc9a84025804a009c0738013029a129491283ff0186043405182f7008e54fc20e85b3006a0d6c0a780cd028a2e1c7ac414586b632045b089db011a05120a7cb0115462bc433a814b02b100d601380e7244a1074a9f802505ee004c0a684a507fe030c08680a308ca2bac63b8b7b18e231b433a834b029e270c01a8c310222055c30482950d2a4a3c09d87e9167e01743af837e82af45b43328635235614ec02e923e829f0ddc2f88cfa829b030c51341458fee561a061c0c3004e004c02380e726f103360a486068187030c26180ed01860534066810d0146009c012801305ee12940c892251ece2604b10814f083a19c40a292c721b60dac3f88c691dd22dda0a2cc29174a05145b6414f896e31bc1ba8c2f083a18fc088867906f631aa0a6c0a300262aaa0a2c8cb07d50436012859d004d030e0138025002603340739225143604340618013004e009406680e72052286c1ad82f7008e16cc1ef8f58821b286c7d38497244a0ffc814841d04ea09041ef40c3883a030c5198773145d039e0c88024819b009c3fa8024817b040407881ae8147009c01280a3017a0efc4c640bd8146130c51380ed004a009c05180bd019a509451380ef2cd60ffc17b8b870c15033623296690c522a0205ec0a300262f12051c025004e130c05e80a3077e1b8a051c025017a009c232966903123e9c24192db20f2130c07680a3144902f696d8027284a00940c48fa7090641e424b966b07fe1194b34801305ee011c2d980bd077e26044c5835b1eb20ec42c48974817b02f406680ef210a02341ad935b02ae1df423a83ba819b16cc1ef9204817b2e7c2f9836b1775028e10f810d02e628ba023d2c1216a1992012c027002600940008047095e528c0518c47084e454c20e8c5f13720bb462840a3804a130c0768027008e528c81480cd095e454c05180250002004cb4c82fd065615fc5aa823f017a02346c281a7029255c43798fb51ee645fc4d040bd800205344d640a3804e19cc023c025066a0094261804701d9014e02986f6808f004c01282570002009c05e80a3028a352c8bd8047029e052425b8001038219c40f8863f0222039ca8b8c4a83e3000421d8ba4838312dc62e8c25189e18fc0888444829f1adc56e4047988a307456c8047187905161948e56814702f40128001004e004c05181c1028a26dc4a589a1135a26cc073d4ed01cd05160138025017a028c0e08013029e00042bf8cfb0289070600084650026460423f8427038226dc4a589a1135a19c40a48f730f1a1c043f785b7116e0da41fa89ae83830004077814d02c2042c9938793059a092c54441618002014c565414f80021bdc18e8cfa829b000460e932715b1028e05e80250002009c009814d25b6061c91283ff014618144d940a3829e000407780a302c216243054161896e00045d285bf189618fc08591f90ae5053e0008c41188a096c61e414da84a009a05ec02708ca191c335866705120a5405e811923920ae40f987d4817b0094000897f004e009405e864708ca199c304801304ae00047d180ef10422b8205ec0270c8e119433382890976048415c92db030e) (q (ReplayFast.packedGroup 6 0xc400d80250052005c00984af01c6000408081cf006a0494023835b00a6176c15a8dd680a744441848db300a5011e000804715b1014e0008abb19f6264201ac4af055a12ec0c38f8725b640343b885db088e113c6ed9071006a15e424a815304c2372c1298bf50a822fda01acba50a82308a018c301005300a402982fd004a19fc2578013006900a60148017003600940098031031a454c8bd8cfd09020ffc05184f1251649d46898fcb052a4a3a051c2570002316c62180b7084231341ca836b06b640ec48087590b6e03a42a286bd08c22cca029c01b005211ea018c01b0062004c0148001004a014c377897e80a7000462180cd136900c60148017003600040128013176a11943218f7902da00c456e81a708f23d62018c187021900a60189685005100c600d80290292194c00b8001004a004c01884af05fa42141568047011a04742c68053081e0d6c2a080e501461d9c20e875b0b71014e0b280ef0b2233ec168830922220582023c001135a164467d82d1008d00c600d84a50052052432980170002004c07380310c1e3e8c4d982b10d1e1f7c3f486fb0efe05bc0af403182ca00044db80ef00a500a63298017003600040128013006204c40c6944900521bda098c013003600040188ad9002e2b744a5813105fa42140d381fc8263000437b84790b2500c601880251f0e061c96d80170036004c0a784af0cfe0bf4806877109aa4214227909507fe41c435185790c1211240a38131011a04742c69212823b00044d985bf023904c600089ad183a30f4077863905a204c20a7c14f02ae54b4000870505da26da0abc00118ba26cc2ee8ba51896183c07786390263042c098414f800226b498c8c44829b083c1814017849a005a017c95f005d04960008bf715be26d46748fa30b220c245ae91111ee9039e0a48001188a44344d640178036000400b8414816316447d1939305862e5a017c149221a1b7200bc24d038e009495a80e7002e02c4092846509e200bc0a691650a76063c70c8824824b006c0a781490162049400b82f901ce02342548025256a2134094c9c70252275a0a7c0b1004a005c933814f005e05340c78802829f049400b801b05f2009493380e7011a12a495a814b15fe2bb4094c6750b1e1004b4840b1803602c40734125802e006c17c80e7004a0494426808d256a262c21c8982824b033493384a9256a03bc8f284270322120426b844d0d7a16dc092858f0c1e44843c0877b0dfa1f943738162824b59b45774017841e0094009830321a6005a073c01b004a004c0739267024a04a40a787f5109a26fa0a7cfa30c1249d45e04129804a4ad4005801315ce21d40944125824a004c0a7884d1301053e98c801a829b0094099d2b5001604a623291c4824b039c00982f91785039e0098125003502f60a886171062301a053c60f0851011e9928c1c8053180456e401b8036009400980e30052064402384af05f609343b890291a06425435193a30ba6019626f86ea808f00a40c8801b004a038c009804708ca190c3fa928b244a107468992750cd618c480f8434808f038c71e926700ca45ec42680a7017a039c02386132a5a15042c38a6a81cf27b45d28a7716b6299c061c6390222207a05eca5d13ce28f452f8a59058a18e408885a4814f28d45168a372a5a28ca032c62d01c638f4933810100ca029c05e8933127652fc49c40bd8d7616c41618a44814f499c0718e3d00ca04043168191256a109cab1844d0d7a16dc05380c31265029e35d8a5f017a29a2032ca35145a28a451b892d272a183c31c952d103e28cc95a8a2e8053006c01280e3002600a4257915300ca4a2ca5185b7083a029c5258a2b067a59b452640a780520194a51841d07fe006c01280e3251616dc25791530026039c49980a71269039e0098029095e454c032867300360094071928b0b6e528c20e83ff01ce4ebc4f389270f6627a2073ca2d145e029e250862a80cb28640128065005212bc15691530036004c0a680af01ce053c09980a702521cdc1eb414f895e0ab48a980af01ce038c25d818725b646843b88447089e41c42bc849502a609849e28a35146624b43b08a2e829b12bc8a98f8702662884094c129297e288a094c12914bd04ce51a89e12a4a24b2073cba50f1e2912053c9ef0bae171c78d4065805212bc8a9801b004a038c00992b521d6109c8c094a3089a464487a85b706120bfc2d186a30c120754073813300ca029caec952b126904ce516952b145d039e4f3952b13d1019652587c31265011e51a8a7d13de414c52240298602006e01480250026011c0b2801b01ce12bc81482f905fa1dc426a9085002e16dc1ff841d00ca16340998a4d248229a2099c35b094205e2032c06514ed039e00d80250026039c0998465244a3de40a682f71f6e45941ef8295029d0536014801b01ce009409984f10a76489420e8fa709024a2c2db814d07fe190c232801302da3de402392d514ce29442c396ad02ad053e49580d51a0d053653c8a6b06d6459c8c491628267039c00d804700520094009813305ee0f7c0a6814f1a06107424084d7089a0d0435f414f8942053c2b38a76829f183ca968a6706b60e5420086750465053601481330942004c07382f707be16cc01282ab14f2527c2078541029a54e4535414d881e340c20e848101463d4c80f8fb28267) (ReplayFast.packedGroup 6 0x3d5c22590e127f214441fb83ff0216063c24c84c70f3a403c0b0813101862882085d32d06190426096817305ee00bc084898b02c625aa084c2f7021605e408481888217004c026814f01862e9408582cd0ada28820c7c9870186262a096c173004e0614191960d0c864e343438493271e19ac29484f30ba5042624c8109148e131453c410982a2042402f812c831328149818b2882f3004c56a8c2113e2042c1669334829f41240a74173802604945d8416f859a1642092c11d12fd00be017864f0ffe009c19087950d7e1a14343812502530c8432786650cd60a24a774125820a4a0a08ed321143103fe0548bb4805f004c08e8125004e2f4c07f802f0c12128c00990870fbe1fa43bf89851f0a05a452040ff805e1824251864300264e3433786910fd21dfc21b8a1f01de2612017c2f7253a03fc332854f0aaa04a4009898500262e8c251801302b205a43ef802e82d33ed493c8aae82b3004c54e9303141904960098bb1023b04743048125236205644ab92e51351056640e89f125ca291a092c125004e04743048643271a055c512881d1315055e337901c823b0494013811d253a199407f854f0aaa04a40ab81591316058e4a280e71255056624c84c90f3a403c0ac8161826228920acc49909921e74807904f02624fc44f68ceb1749055e5b0956f0f361e747da900f029e25bc93c8942829f04c45048ceb13b904c60a584068253190c9c68105215d0496181811d85ee286417b8113a64225fa072cf7703761e7205ec01307e502a605e801301520fca05ec0130ca6006c5d880a9817a4c5405440bd8ca6006c98a8bb68163425c097403189461e22014ca4f0f4627aa012c49d27e2102c2cf401b85ee006c5b082f716be4c54014401b804a006c5124025804e006c012818b06822ad408a817b216202ec8d5402581ca009400d915f0f363ed40184025804a006e0588a23049a02c4013801b0a0a02f40738017123624746718af8821b1fa485090e281cf052c06180cd81462e92061d03f27e1006e00d80b181620934013818b0a0a19d40618323022a05ec059800b26e246f407481a32b4d030e0668675004e030c25580e50316004c3079371039203a43f487e5251e42843cb8c212372438c5d240e5817a009a066c0270316141400980cd064604540bd80b3001622ec8de40cd804e030c0098af3017a0332061c24d262a030a066c0270316141425580130b1619843f38341048e1f1402685430bca17a42db83ff0d861b0422e91ab0902123c1fa80c725361862061c027002602f45e784ab0cc21f7c7da9279174502f60c5852a804f009c5128027144602c633a8de7014f004c50f402785ee009c4b59321004e00a617b87ac804f00a4013898a8053009c01493151311028e18b91e8808f162c01acbf12add009e013824d17ba00d402380a306462ad2051c2f701ee091c02991b721863fcca5e4053838639aa023c185156a00d69868024806349e45d44027804e55bc3ce904f201e1e6c39f84ab05ee052c8d88675268a47543048693042a03a41798251053e0d1c1238cbf1c4900be3308bce8053004c4c2402780264c645e8402580262f4a00dc01317a1005ea37915e8027004c014802503220d048874013805200946b68029003600949338017002600c40718e3d006a011c017917b19fa091c1ff8053004e305c63f882b1699014e0718af918222d6c5d28c79097203d4aac811106d659b43bb90550f05009e0178cfd07fe0094014824722f6011c009801b002e00c401a84a524ce16240138ac501ea182a013c589017a014c07a802680a72c7c60385450b0d00be0238029004a006c01880e31c7a499c02989d7005e2bfa029c025005200c400d80e31c7a011c9338053158a2b4c819895480a700bc4cd9053134d011e00980250036005c0148031006a038c71e926700a645ec02380a316b62e9457d80c318f5028e02380170052009412385610026006c0188035075e090400b80130b6642142c68f64808f00c4316804680a7009400d80290062038c71e862d24ce040402385eb0d761b72023c02903224e1a01acbc101c638f431682470ac255e401a8b3d180630bc16d8d04806b029c7b440318052006c0c8801700260bdc0238031006a45ec67e83ff210a2f740a584a50b1e023433a9691179500d68428035210a02342d98053075a2742029c14b094a02341d6812906b6103c2744031808e00a417b801b0026009400b805319fa0ffc051908500622f62051c0170052004c012801b05ee011c0298cfd0b66421406782ae80a716cc2529267210a014c05189d3019a2bea051c58f0c1e13b2029c1910785011e0098bc1005206440129267002e004c023917b0a56014c5728c6f18d22e9425c860f06d618e408887830f9e1ddc8dc958310c62ce2029c013178600940148191008e14ac00d82f70026129430780530b162db42a0863903a5014e0238017002600a417b85b303223db414a9235251e55e47b240478052006c0129267002e004c0238ae5137a570c637404780520bdc00d801700262f0c30793190b6625c42a0858b1eca48d47b640358b1e163464540318c1e044a017c02f016100a600b801b004a004c0148031006a528c3399667083a011c25286c90612000414e81cb2b722b741768ada808f00044d686ef15b100d601884af22a6))))) (q (q (q (ReplayFast.packedGroup 6 0x42400b82f91551042e00b810905f250ca054d2d91db6110c1c484312015011e8248107002e0be40a5849f02ba03a4054944b02123ddc023879b15c64bb461340a9a8ba005a023c0171eee1e6c31284690962052c084849f09660be433c80470f1602a41c990732392422c9398d148213005c17c810702fe04240a5849f05fa2d54264879d201e3c840af815d011203a4947810b002e0be45d6410b89621684212924d04163ef47054109820e05fc0a5849f09921e74807815d01d24a3c00b82f92bb5041e00b82f90225029e33c80a681d723bc4769664814f104c8718d710f3e18d421f875b24a101fe0c08106808f48648cb4035822a01fc8f3401b93e6000457140178036091400b401b80360c0a018cd6f042e3a0200dc24d002f004c00b8bd30062006c009801717a900c600b80a7006a005c00980eb15e629bc18d8031247a320a018c01301d6005c01a810913962bcc0238ba500260bdc5bf8a6f0c7e054418d890d0ce212dc8cb93410fe21d0482780310d660dcc0ff820106a104260098a6f1ece2bca075c2f7006a005c0098a1f09561eb433087df25962aba053c013080900d600b80a70026005c198801700262f3c17b80170f5a004c01a801701d6287a01ac2f7002e1eb400b8013030a00d450f40eb86de1f7c831919717a22e8c92e964b178d00d6009836f0fbe58fc83191971746048432382bb2c5a0a2401a40e78fc60cea027cc6500022a0200bc017009e0de4512404f802e006c02780e7021203ac5408c91191e2c0495c818b2ce60ebc8aa410981ce013c00b801b008e03ac5408c8f160230ec18b8111082605c2075c0e7002e50c2073c01700362f84027801717b204540c0963f02f602841f680b3179902068c78ab4809f005c7bb879d201e2894098898a806b5a0c0bd4017806a13fc040803501d6005c023804f0ce212743e98de715f1011e02380e6810300d427f801701d600d417b849d0fa602044f6931312a5020618f8185093a048483c817b028e02047bb879d201e413c3e581c3141e41144ba4091a0e20d5c883404786863bcc14488b8806b005c01a8091008e3bca073d073052a3bca048c0eb01ce0242079c0c32626250a048c12505ee02440618a0681230bdc0618ff1260d00d6075849d006a0004b088a22806b03ac00b803501e60242083c31f0a0a0ef2079c2f70ce212743e9804f1bce00bc550404f85ee046418f81810f2a05ec0408e89050e0a2409d830d009e0d4c01c81a8812303ac3388de7176900d6075809105ee03cc338849d006a162c4b540f385ee55bc8d8879d201e413c9f88131108502464bf801b26420242075c0eb002e006c53d80f3020e04244ea4107803603ac9898a7a81e7006c0759315191903ae00d8197002e006c07980eb08d2041c06182f7142604267418f96820f005c323801b14ae199c3048f9681d7006c07582f7018603fe509931312f103ae00d80ea81e7006c079931501862e22079c2f7262a318a075ca57264226e200bc0170036065c073c30f11a5039633a849d004d02a6565918f1475028e504918f153101365248b7501ce2b5a013c3190c7e35c200bc01b004e01345d28017142d0136ab7879b0f3a418c827919727e22f6a013c027173a0bdc5a940278036009cab7879b20c62d8a013c2f72ade1e6c83191971771006e01380bd0035009e00d8001004e2894acc8380804f009c02686430216028a026c01b06660c0c00d823d000224ac4fa86ad2d89009e00d80010152288a00dc04d049a009c026801b25ce0a5449094852ce63f2c0ac407b829619d425992bf22be46c43cd879d1f6a1cfc01880f301d64b64178961f00f6581c08786ca809b013401380ff121222c47fd40a388d24b12026c01317622edc07f8027009a0424051804d004e193c69a40a381460464327810701d20adc148830901ca4afc50c410782324a04031941d05760ae41848251050a053a051c64f021611a4083404d80262ec4084804d033a236447a88710252212a026c10901460132072c0e513c9028e46d8689014621ca026c1390c86009c23487ff0212004c09686690c12187c313829302de01341938b59028a4b7ca158e0901a2035c154875d1e2105160ab86c4825b0424193810916b205a409c87ff028a04b40b041458c4e3552096c3cf16b2058c0a28151025905be61286f7062e05820b4c13902120a0a0b1d593029d04b607491e9025905866128a550dee05248f4414f8cea05140a882ef1d621d0a0a2cadd13ca06ec209879d276904e608480a918464b9456f4129862e04a2096cacb257e28ea094c67d24f104260098bb1176e04a401380ff219a190c084966509ce13bc2ae4129804e21ec07f410b852a45b2084c4690cd2011e30491b0804f05cc1268026805f1264023402782e6009c17b802f002604240968321025204e43698529124a051414382891eae4384028851102160d1c0e18d07130904b60848173005e04b400989850026053c61a8b4514e605bc57a414f80262f3c33a84a300260bdc0a7858b02c21824a2b8695148205a43ef416185ee009c0a7864322ca199422581611c0e1b4c29483cf1f960d0427086bf068e174c24793e51c1505860138159868258320a7c01312e605645b8410982e6009c17b802f02120c8409481391c7a14a42478687028a174c143828922ca) (ReplayFast.packedGroup 6 0x20624f90e280ab463c005824100aa0394040405595aa4fc40514035a31e002c558918f0016127c55683970b76091c09f9402805f00bc005814b006a01547bb879b0f3a3ed48078131008e18947a694a92326256493c89ab0936466c184844b1ea253740b5405582964c2c8c7800b128900d646b814b2952160c8c9853b0016463c985894f12a6102c2dd84cb09ea178a017c00b005e3ddc3ce900f006a002c040402fa62619d402a89d5005e090407f4055a626002c8c78953048203ca01acb01147e276a007c36d22c9002e05b805500f205fc01a808b0016003c0008bad093e130c00080db02b902de03c817f022a00d41228ec7001e055c0008b5500aa002c0a580b702f6056c044824b0b4246749e58d60816f194ca668d4e80ab01e40bf811c801700d4007800102e203ec0c0800b184603d4a4b90e7254202dc6318c43148609140ab400b806a015407a807908d205fc01a808b0016003c000949702a6037484e92a10002307462290e7229a311a06ec17f01ba04f20a9d2a111cd015603c846902fe022c005800f022a1304212824502ae03d46f4825f02a6190c6bf80551b99054e12f817f01d60ca4241849102a646f49df95fa830303ec0bdc00f053903ee00780790002060407d817b2542310a0bdd2a111d2239cb3240fb80f204540bf803502f611a40a180fb017605d207dc17f022a41fc07d8469028610942418491018e4a6a0c0c00f000201e40bf811501d241fc5da417b801e11ea0b8c00f000201e40538bb4806b00d4007800102122e320aec4c70f3a3e748a28b8c806b01e401a806b008e130c00c403580f2000400780350ca656c40bf91548123068c0ce815c806b003c0008bb5012200d403c867f0149015608a817f20e214cc02a817502a6441c09e93bf115a362406c413fa1c6104c2a29584814b05fc08a8f8f0c8611a4335901f112d00d6048800f00f2000401a819d09f223e447894b5296e439c467862502e100d60078001176a024403c800f093e0004052803481d705fcb464035814e11a40bf811524fa04fc03396a7065200d2053c4c109090296234817f1b761894075966524fa236c47d805d0632029a048c079001e053c582400f80f2003c0cd81091c4d01fe7438e32801f0934007406d9c8238cc1528e16801f091c03c8181022a003c05d88a6801f09040cd806d00fe2e940078b1d21ce2d2a036c24700f2066c0528195030204540d480bb02f605d41a0815300da51e4048851509f218ba0d4c19b032a01e40d481ae801f066c03c818102761ba403f81950ac2003a0d7c181027603a45cd8b1523d62f7a0d4c079030204540cd813b01d206540d4400f8376040c00781ae8377000c0d7c1cd1c1106a6b1f817b014202cc1f68b91161a47ac5e540a58336065403f8079030204540d4806300d6073412080a481bb0454260815323f605d413180b309d6180c06e40a58ac205940ac8f0b1d8e3b747608ea11e7614940ee80a50dd906a603c807f030204ec396862d213a03a40818003008225840d441ad848205620d4c2470ac207347048778833701e40c080472d71065e67a8d7903d6363a0cac0790302045445380790176211203fc07f00f104d618f817b273e041c1a48e0110b2056411d8fc880ff060418f807f0329042607a930880f3066c08480790002065c03c81ca8213042414e8079a642042409a83232bee1b240d7819b030a4e7c130849f020201e431680f5060e1dec6e887e5210e4e620cdc109062604d20cbd15f0f3e43040d64135832e1ebc09a81090539065e000897f026b066c3d78109032e06a45cd408b883e022c22f811b0269022e0599071011501e624f830700f106be084897a835b4bfc5ce41a9a88e2e2a0cdc19b021211020cdc109032f061418f8195848e223a08ec0471c9d04260ca8109000204720cac1090395063e12e864a83130c7c0c2834882f31824074815e82e717640ca4171808e4f0a057c001015d03b602380ec82df011c14c4169808e22120b1c0132319058600988ea82bf011c150415d808e0a6a0acc0470609055e02382fe829f011c1804147808e198a0a2c0470e3904e60239632825b004cae04129808e08c200bc017120d049680b8b488227011c70e40dd885e0372087cb432881042e02486b08213011c7094107abc2011e0098047002e0be42024047802e011c08481072896042c00080b5093213243d387532cf2285a085c0170212193c24c80470cfe1afc18495d281cf0c540734107802e0be4023800102160c2c083410b821604240238001021e136c05a410f802e011c89c8309020d042e0848017008e0c9489c80b50d5a000458d833e8213011c000867b020f1ab419d4047802e011c17c8a188153070c7284047802e0be417e8b550152052c023849f002e0be425985a11eee1e6c3ce900f1f3a057c0448b25249a0e4c1ac878b086619e430492cd1771011e00b82f905fa2d5402380a99eee1e748078f211759011e00b82f909fe005c17c80471eee1e6c7da814b093e1e74807815d021e2ed43cf875b0212041c5ac84130151041e00b82f9008e041c7bb879b1f6a052c24f879d201e057c0ae810f176a12c4084810b097e19fc69e80890f421f143cf875b2cea046432794c702261d7405483091a7e0fba054c541093e02a2089c4b12b22148c1b8859a821f)) (q (ReplayFast.packedGroup 6 0x91c102800d000a020c0cd81790929066eaf38cbd195209bc65d4195848232820c0c2410af905e69ff8456826f09cc1208047026e0812003c2410f5209042d98347021200ec34f80070302258412085b3068e001c0c0869f021211b401d804702f106060238daf2cc653ea0bcd50f1e2d001e12085b3021200ec34f846d008e05e4133950f000e53ec78b4179832a004c50f8195048216cc34e8181033606540bc8241021216cc01d869f034602344b0804726c636bc07a886e8347004c4f589371482094c18b82c306823baa0cdc195048216cc23695f7068e0904084803b008e004c00e893714ea1ce4520831f1c71065612085b3008e06546d791ef068e1a7c1864195808e0904236801f04c604242d9803b02f71a7c4b04179943609042d9869d002605e40bd8c2b030338f4076417b803e2e7a0bcc2410b6611b402382a304c60904084803b04a60d1c71941718026423a0b5c1c31cbd05767128e0f042235720a9c15302b7000442041539162054c0ad8241021200ec0d0819d0346258434f8341118e05747458ecf04263c020aec1a1033a2d920adc1ad02a7054c455819d03463a8477c826d2c75054e0d081a3121504f626f93b6826b12049d34131853a2852097c2410f51049668f8eb903ca39da064c345019104761208109068e03ea08bc3471c15045611c8d610211043683d8e0e82131eb45038001002e2d52083cc3f0002296a079c8ed0002215a072c099073e39c202bc0571611030e005840480f70b4c16b8a02804f009c6d3401f848e007c0c2831f020e223a00fc01f002e039202ace551c1e0694a01401f802e007a012c0171429007e51280f3003e04840c2868b0269007e126807b002e007c98a80c2803f1a2c12081590986007c02a802481e7005c07940c3818629da03dc01700f503fe7a082431d4103ee7078e6b042e3572079c241140d03968f084992845037620785451a71036eaac81792541033675d8d2103ca39e205bccef19ce10c465a40a383b23462045c8ad0281021e7558f1b03ca34ea040c013069101ee4ef849d284101d6005801c80b7004c727404d87ee0fe41b88ff8806b130c00e402f87b2088c1ed4025808e538a00fc3210d91005e126801f002e00bc7bb879b02123ed493c8eef093e007c00b8025005e04247bb879d1f3a1e6c01a879f0eb6413c807873f0c5a016c0268c11262a304a02dcf770f363ed493c8109268e3e5c5f5404d8316170c1288cf9182e150420992b301d259cc09d856100ba4b0c733403581c64b9c49094850c12407c21b948d03165722017c025003e005c00584c3005e2b0ca4b8afb23c22e943988af9124200d4a42402f802e007c017804d0016016c03a8731156501d68f08aa680b7002c552404d80160fec0268aff158e03d48f582471525013624f810d23e100be012801f002e2484a42802f0d9100d6071901f291a35b400c402f803e038c80f84c3291a0d0400c4025802e007c0058025005e3ddc3cd81091f6a00d48f08df522c238ba01ac10909864c84672899c805f0404005804d005e00d48f0805b01de214c16c8de080b737ac4a3402581c6052c3648e3d061200948b091e90212263a01ac00b12ae1ebc563402f80164c4ca4b8946802f007c01a802f00b601d47bb879b1f6a49e45d291e1002d01d6043805b829619240668080805f011c7bb879b1f6a00bc93c8ba50642130c02d402f80163ddc3cf90c112a603bc9898afb23c200bc5d2812f15f100d601a807a802f062c4ae8247008e4ae409d801700a2384403a40878316002c12385630ac2011c724407b810e3ddc3cd8fb524f2007c03d83c9061245841a7407ba64201ec4c59315018609044bb408780f6007c043814b26164784023800b12aa252478682cf048e2502043c00b010e4c844ab408780164c4c98a895480f7011c00f807b25ce11a4a4286090f8e03a40c58241027650fc09240818c922484a258469008e002c26185050316090408b8247039a30840dc964680f7011c13584c3005e00947bb879b1f6a49e402d83090642458440b881b00f626a202dc34900ab034400c402f808e4a348c9852926463eba013c27b1b41007e00f8027005e463c0848b9a805f002c017805515922bf407a841323f901560058ab1005e002c24f962f0c262a92026c00b02122b12013c027006b062c08e402f80162aca013c025261a463c4c640259eee1e74807800b0262251200fc01f004a009c7bb918f0f3604247da92790316555c5f64027804a007c005818b004e2b24aab8ef715ae094c77882c1048e2a52013c18b0016555c013896d1585009e33c800b093e04240138ab8804b007c012918f0212016c4cf402580160424552401f805e011c00f91931d1e4c8c322818b1efd007e017803508d2062c28281172cae007c7bb879b0f3a3ed48079279004a41cc07491d517c100960058c3b0482013200fc00b110e2c0457e8889003e3474575839f1416009457894f90832021c5f94025804a09045514035805e3ddc3cd9063031600d433c918f0296002c24f84b301021e6c3ce879f20c61e2c827875b07262ac428296570cf2463c0058055097a11a4a9891e3296a5154541805d29f21514209838e810311a408b85052cae463c005849f098e0ffc040887d10fe53e400f8355074210345728a0b010f4a6c1208e07010d) (q (ReplayFast.packedGroup 6 0x2560418229029e187409191950232191c234804701a202540a04123a32a191c0239073012b543c456941d0129047e132828f2cb501fe03f8e4082373c5c04c40ed8e164fca073c8e3013102f60ca8001023d026e101819680ef026403b80011f06288a03bc09b00ee0ccc0a780e7023202f4173928d1de611a419b919481cf02649d780588137000451380e7017901ee000807a80ef026c03b40c18d16053a04dc31101320afc8034099826e011c0984079815e24c451582c3147501360fe8018806f046c01b8079083202cc1cd80c1274a117c1b8804d0ba205542b78577045a120c0ba8fc301960f7203cc0370236175201bc0791046046c00b80370002002c62c809901da3d0a04cc5b70b76188462440378236005c01b85b70c42195201bca27006e01e44118a1f1eee19c43cd90630d1a1ad201bc823006e01e41178a24806f208c01b81350352053201bc079013a026408d821d006e006204cc099008e046c39980188133011c258819d0d521a94a3c81292c9a026404d8122826b011c09a414d8076009c10f853101061c6209ac03b004e087c3528129891e12c434c8fc307c101e608d81290baa061402a8165002e062403c86551cd904a60c2811b083202cc1cd80c1274a01340da8155041e117c0df411f8826102453241098076042208dc10d023612c42d08425049606f41ee813508b204a4355411b884a092c0de811b023e593411a84fc823f093412581bd084a49342fa814d1e6a0ff479d411b849606f4212819d023e046c0d287330bea071c023865e82ab02640aa90f6845f00040058c56845b13047d0820f833a14040c5804507b5007e81c87be802f288427f8017003d068e10781a28457083c7eb410994e20422114c241021103de10780f6844f083c8db4225841e50f2111c55f0211088610783de80230044084417d82fa042210fd39b02110876107846a8437083c8524219841e3282109c20f123d08361078fc68417083cb584205841e5a1a100c20f044107fe10786d283fb083ca3d4113841e044a0f9d297021107c6107963c83cb083c49241d5841e15f20b0c1610211074e10787a8839f083c97041cd841e50fa0e5c20f197d072610785b4838f083c9e041c3841e19720e0c20f1fc906f61078fbc810b083c04241bb841e3e920dcc229021106be116810883530894084419b844e04220cbc22b021105ee10c810882d3086c0844159841e093a0abc20f04090436122810881eb083c2d9409f841e027a054c20f0b5d02761078156810708f4084403b8b560422013c09d0211007e02d8bce801b590c2804007895e1aaa001c0030482011c126800702d200347de93c1035d00361208055008e0d1c084803b001a0404013400d848201540018341068e042401d80470d3e007c102800d118638ec471401f8482066a001cd6d0682000c1a382410212011c0098ca101ea020c34f9511003e368c0544083810603d40708241008e4f241a38109004e00ea07ac2411942011c9e48341068e042401d89610d3e0cba041c24102b2026c02393c9068e042401d8103021a011c0ac809b020609049e48109010600ea001c0f502b20d1c0238153000658fc9cf818a82b309340034003808e054c1a380032c7e355a07ac34704820d044328347008e0d040d48241021203d401d817b068e011c1a081a90482042470580f5868e0904084803b008e388c00a93c1205a3c2c374837d1b86056410a886f01ea03c40cb892883534e7c447826080db15ec03641898312016c50f418980b60154123898500b62c3c02d81a9059a2e8c076805b03122aba0d4c0ed1e19041608282e080230414008418b820a282a091c1052419043e08294948193041434140a3820a4232040c105215101b608284fa806320547cc82130061016e0c8805a80ab091cb1f818b00da020400b8055161d01b64fa80558482028c02a818b08d204ec0eb91ab00da0934043406d96ae4bc202ac10f0a0a028c02a824d03ae062c12080870372144c79d818b0482075c126810f0146021c28281b90a2604ec1458109035203242f692e919fa0e9c0678197011a55e40368c2c821f028c12681d7031609041be8086819306a400b85450191028e063805503ae062c12081090146048cb448241197d03262a38c8281471ccc0c580550692031c12087a9019101560c5824d0482075c023837d00aa021e0eb80a3021e021c0dd81e703d234a20ddd15b1d29015608282410316075c023837d02a60d040848067237a06b401d83c900a906de0638fc4835f14c40db41a983ae28042a28a76834b04142f341a38b6a04520cdce0b021106563ae8c490812314a013c027032a09e441741959c7e09fc7014027804e36d20c0c1ad029d05e67b88960819b363c75582111dc5028e066889503be028a064c341048203240844015848206f2003c0150482011c0de8347048204240e1800682b305640bc8eed04ee3c720bcc15904fa09bc77f4007868e001c73541599bee373c1388ddc802b005409bc241021200ec0ac411daa223c5a041cfbb1e2d005608e8083008e090400a8fbb12c63c5a08ec0070239045e12081170211020e00382410212020c08b80470482258c4714083830209041a080830212381c3608347034a219412394031ae5020e1a0813704820214003804702120564350869b032a) (ReplayFast.packedGroup 6 0x367c0548f6b28163b140ee84d901d902a622d8fec812700ac09c8089013a3b940d780d102b900ae09c8089013a160c01880bb01aa00ac7408d991dc2141c2fe83b509ca1b8436696091dce502c75a81d91da500ae06a80d100560ed4731402b8ad201cc09c809d0112160c01880bb022600ac36c86e10e3e1b3404980c10b29024e6cb8fed0e223abca058e78805704e404e80890b0600c406880930056383a04ec16900eb041404e403781be000c0098047020202a405380750132378416a89370f8e4a8478a80371265037e05480470006040402380a700ea004c00180e70132293c82e8f15006e4572054c003008e029c03a81351255029e0018099008e004c0c9810101e236da052c4c30012007201ec03d0371025625684d4811715d4054408588ce050a017c085005d01560b98001012d014608d8136800706040a28003012a01440a08047014e05fc08f405180a201540a0804702a6038c0c0809506da0292028c05508d2011c0a98051012a03ac08780df23f501460a28469008e191c8ca8119057214bc028808b283902560a0809d012905060a28ef308d2011c04c916d0cca45043208141117e05e20a0c099008e05040fc826304e5051602a809d0105016644f81e700b103c619e800100ee03c4493413581e20262085c0c7279d039e498800b136101f6073850f008e042c317407b8132004c03d807c81cf039c04c8961008e042ca8741339762002c50c410b89d6138c08680830ab503ce114808300ad039e04c8f1701ce143c0239300816f076c69340a38146294a057c13514a60b7449840a380020264009814d15be51cc62a409f8ca2000411040818ade020204dc1e31bfd02460de83dc80fb053c59740699d5e3b9c1088d9480b307840f58d0c808301f404f400f80260102004c4651092003c00482811ef100260098009008312bca7940098c860104232884902da133c240928b244a032c068819119fa49d4004800f0026344c33581c51f965a4c7298083022a07940e480690af64f8c05180af0ca23afc6f28d311d3a3cac285810a8083003c32184650026033c06b841d1f4e12049458571027a19ac0e2806d1ca60452004c01308ca003c0a9876f0082016407981a1033a002427388491ef23f3c30681150b12103c1ad80cf1ea5016642f800111e901062778643048e225a007c7f50c861194027816d01224ad4009884d084e5094007805901360102007c101004a000419e800f1bc6069c0a891ba81370004b5540918266213407b4059949a0164525400f82a600946bf800f067a16dc627966d188901063578f26807b07dc0ac402d99ba00b401e8147016d00f60168daf19b900b6217803d00823f0c048847d005a122c01e86a926cd024601e804708590106020828b020500f6676803d012207b47e08cc319ba02640d4820b1c4608540b24091885e026c0208091008e040a048c145007a024464f817b1f86330c0398cc11932334c0b78811199505be1c2838319ae335466c81f70bf20f3a048c1450136114c22a82b9091211f47e1803d07c233046628ccb03860a9464f8cd319b632641db827117ca0e140488cd6828b026c244847d1f8600f41f0813903ea0a5c0a281cd02dd051609c81f502fa08a41ad845308aa0ae40a2417d9f86334a04dc48908fa3f0c01e83e1013604e40fa80b70a3a0894669822908a6115415c8c9f076e05166658cc519820514152817c828b27ec52582c71479026e244847d1f8600f41f0809b0352327c01e848908fa3f0c1f0809b03520f3423e8229263612247e183e119a60edc49980011359026e98d845308aa0ae47e1809b008e02640f88145199a325c1c28cce828b05140c2826f054a32aa0c2cfc3198e32541c28cc8828b3f0c0a280f104de1a0466341459f8632bc65883851925026e98d845308aa0ae46608cc519960a941e68fc3125e268c340808d194900f64878fc3007a05146698cd7031205140c2403d833600f47e1809b115e08140c7409b831e032c04d418f921e3f0c0168cd319ae54740c4c385193102de7e180b6830b1b9465b417d800230720b7c453088e19a46698cdb1996335c64f8cc1076e195c0f08b3a8123144c04841659936329c13b8c9c82c7371c1088dbc82bf08a40118733279d055e002820c826f057c27b8024826317842ef8f3c825303fc10c9248822f02140ea83e302ad00960128b930c7a016c5c64025804a04c2075c05501d5044e08b811480db068403640078026001a082c129035903de0b781528123024408940978caa005a02cc35b026d013e25691e502c605945db817d009e016430d84ad23ca059450c404f82ca025c256883f009e03dc8f28c62809f025c256816323ca013a07bc05902ca025c25691e514ae03dcae1801a81ef12b487540599cea016426640b185ca440202cd0d908ce016204bc4ad23ca059450c8163095a4364226846723ca43ac009810d02ca20fc0be86d1136e2b844af8bf9029203bc47a84a5089e3e8c67d8591016218241849641184a1b0c07b818f020a07fc04b924882fb20fc0b284ad23ca2ed20b2c83f0002288c25690eb21b2119c29b415580760f720a7c00b13f10536529800b18a901b6294806c826f10047aa413580020b5c16a893a8253091c00141238cfe05f204ac1a9008e0254a888229064e2d64789853d0131)))) (q (q (ReplayFast.packedGroup 6 0xb401580190062014c0a34031805a00ac018402d807e00ac00c808f019e01e2015c1d300b207540814019803200dc00b840f0079006601b83ff005a039402d8019039200ac02581290262005a015c3ff005a006402c8fc307ba00ac3d2401980b60ffc016801900c207d400c8fc30005018600c81bd036e000a02dc3ff005a039402d801903ee243c048405b80b206ec081402d8b4e016c01b83ff00b200b40648061019602e426a80890125018601683ff00c22d42016c02d0922012c1ff8dbf00c33f0c04c402d80e2016c1ff806f097a5a84405839b085e00b40c580611b7d01c602c810e80df00dc00b806988120082030c69900f5016625884af00b200dc00b8413081e041a02cc07901aa0052029c0cb02d5012e063801480830664512403f8e66005201bc10d00e600be06880148047126490b401582c60052010ca1d000205ba00ac02100a6005401180f1005e00dc1c1811a806f0054017804b007d00be0e980368047016401b8023004200bc0208002805f016401b85750046008410d8201005e021a02cc03f00a600541088021020a0e0c08d804b81ae5a2a01fc03f00a600840858383018500de0298021002a01f401b804b0706216a025c01500c100fe06b80c0806f042c10b80f0804700540238021006d00560108023002a00de2fb85f50005005600a80210271005600a8023804204e401b807d00b2144c0fb804b007e17e4051809d00fe01e420d81a1004501667e08059006200840e7800280b307b40108159039e17dc00140558bea0052020c0d7010e4dfc07a82f503aa05c201fc1f702b10086010806f00aa092c0de8069007e010402c406f8042005c034803f019e021c7e1806f0a2234941e3850880df01f408e8071028217840a1406980423f0c023406181ae03ea024c097000205ca010c15706ce145c7e1836506be0014010804307960f441e2820d023600640a28387042608ac066806f00d2204c0a681d700c2029c024812b029e03aa053c0a704220452030c0fd00c2044a0abc36700aa055c1b1808e831f063c0008a6482af055c37f41a1817e01ca006c1b5001906760dc83dc809b18b402640078cb2160c003419ba39203a4b374081801e04b428a90f50102433a0c4c9330002062201ec5650301005600a803c80670054019409f802a027a0ccc01506f1041e00a81068037005400d4029802a00a20b9c01502e505de00a8176832f00545ae4195802a533a0c9c0151161064600a8ad8831f00546244189802a26b20c2c0151371060600a8bac82fb00545d8417b802a25fa0bcc0151551045e00a8bb881cf4d0c1fb409b9ad607a404d405582c6039c02a8487091a120c08b40e787aa16647e18199011d015607380551f86074c04740e79f86039a08bc117006d039e02a804680f7011c03d87cc80ab0f4c1ea80e7065a092c0de80cb037601520b7c015175d039e0b780cb01cd05be1e383d31972125205ac0b502db00545da40078c12001a084c58900f900be21184af005e042202bc01500ad04ce00a813282a300540a84169802a2e720acc01502b1059600a8bb682c7032c0394093802a024a0afc0150809057600a8a1880b706740d08018802b016c00a406f89c23a12001c00300dd054600183f0829f000c0b1414d80064f4a0a3c00327cd04c60018130828b000c104414380060d320a0c003040d04e6001865e826f000c0f941358006068a097c003044504a600187b4823f000c201411d80063ce208dc00327d504560018d668227000c739410f80061a9a085c0031af504160018ed48207000c35441018006366a07fc0031e6503f60018dbc81e3000c74b40ed80060452075c0031a85039e0018cb681c3000c79740df80063af2061c0031af903060018d50817b000c74c40af800634b2054c0031e0d029e0018eb28147000c6c1409d80063b02026c0031e89008e0018d9c802b027400a8003045200dc0638022802b000c05180150452072c0d982490099028e001809d025208a204ec12f0006008c063815e8133074c00c4093817a13fa044c39b23fd0066001808924924f3c2d080cb26fe000c0858018811f000c9e74089800600ec0138114810f000c00c407f80063d0a030c12b0093503438d86d70092018203ec0031e8101ee0018cdc80f3000c79a40778006105a03ac0031a0101ce0018e4e80b3000c9244055800619da029c0031a65011e00180fe806f000c1d1402b873a10aa009c059113e004c32d8d0e802707a444c400380ea06a400180e900a601d41148099008e00ac01b8313023a238a001c05300ea08a402380130056000c01b831300f248e2015c01300e60154029817f00ea08a401581a9021a020c043807a80e7004c03a8229013202bc02ac075005602746948ed3032e06a46bc807d1d2a01cc0478f1a802701d411480130186014e03a8229014e014c4ef80750452014c03b8a1880a701d41148013080a014c7cf809880a701d40008229014500ce2ea805500d100c606b8052805700ac01880c5027200cc04c80470206038403f4031827200ac04c80c527a900ae09c802b1af202640238d6504f209b46a48d7501c203f46ae402b806206bc01580d11cd500c6049813901120274018810503f617d40ac4093812604e4054821101a2383a054c093005604e40d780d51d5a3d9405d8f610a06) (ReplayFast.packedGroup 6 0x2ec01c8bf307ee16dc225845f08ba004c0418057003a14848ed8175092e4a9c09f80010cd202d200ec037002e0014009808300ae15141cd80bb17e60fdc1b485b700ba0d642c185e50f921d7c1c640139f8600e401b815900d64a9c0124005800a004c28b8fc307364e9401b803100e2020c02b9409003900c601380d9097a18cc225845f08a200c401ac015010500c602b819f0039004e013800501b202b4059802f00260d940218045006218cc8ab81508063009c8ed8497005e00dc00b85b7026a020c00dc057027e057a009c02701b2137c270851f01da070404180571f920072002c4bd004e02fc01885390a42001428f807b17e60e6c9d2808300ae50240094005804e00c405f808917e60e6c9d28365000a011409a801a806302fc0448bf307364e9401b851700e23f0c00dc083003500be1cd84ad012a02fc073402d80d23d72014cfc30339008e09e85710a5201b4390802307b9009e0258026804b047c02840239f8603b2010c0d700e5007e0158048803b024c03a401b80ae0744009401181aa021a007c037010d00060008028801b0004495400b80ee0102003c15d00030044005800f000e0004004802d0019004600580070069003e00380250036003c00b80070016000405280b5228a1dec3f294d50301003e00580070986006c00e80090042010409680650016002405a800f000e054c00884af0002454c03f801e8043001c012401f82f6257c0bc401b800e002c2618001014a0074071803f001b065c0264007803e006c0058007031a0034010801500ba0314069805f011a1004061402181e600842a2809e8043001c00d80f300160634000817b003e06042008d38803f007c079800b004200b40208009000e0634000808e8043002c00d804f002e102421183e50baa00ac7b1401f805e001a00dc00b000e0634000817b0036002c010841d001600040068179022e007c02094a329e202d200fc0ef000200340bc8fad022d006e0058009016a006c02095c3001a014a00dc00b000e0634006800102f2002c09686091f0a1ddc7da9381061203dc04040078016007c20e80210016008c020800100b2001ca24817a800f0164005801f06d600c41ca8427002e008c0209029016a15041ff800d0002001c00d818508ce458ca70875702ee065408890fc800f16ec00340598016007c018842705da005a018c00b003e108c01e40238016007c21180010302002c00f842707fe107400b800b00620024a9680b4803f007c03080010016060401b80170046020c02b8067008212bcab9805880cf00dc00b80b5000254b40c04061a44a002a02fc00103221b6c0c4401f801a002c02784ad09a2119405a844b002e4fbc000817902f6398c20480210736328c03180a10082059c8159120801b002c0c3801f0019016606e817a803f007c005818707fe108c213841d002e002c00081810062003c0848040806300841ca80170016000408b802b2172010481480070169007e00581870002007c2118427083a005c01880092052008402081812172045a018c00b003e02d421380170a82107421183ff0b0600040c0802109520e541b5835b0eb1007e0058187001b00344498040801b002c0c3800d244a02d2006c60f003e003400080370106005c02b81690a860b3c5f4401f803e00dc011c00b0122018200fc82300150036005801f02960004006932b1d4605ea00fc01f016a0034000931902f5007e006800102f603bc020800b030e00048ec8117001a02d400584af003200040bd910b002e008c268801f00be03ca011c14b00160004211841d030206c4010401f8002002c225866d0a824da401081810166328a006c1210016060c04280590019002e00580d100e5002e000817d01360604005817b004611a40b680670062007c1ac806f01d204ec98a804101ae01f2033c00102fa04cc0bc849f0139008e0118066813b1f4c08b4067800205f40b280151eee1e7c3cb800b02f6019c0b6819b02d2020c94c805680cf00040be813302f24afc005800102f604cc0be8f770f363ed40bc80e900cd008e000817d0266002c0bd809b030205e400c8027004603a48e48169295e00b408b409b800205f404d8411013d026e000817d0136015c24f8133098e1e748078179029255c4041409b800205f424f84c70136017404e809f806e005a04ec00102fa04cc0bc800b02f617643ce900f256603a40a481d71f3a1e6c7da83a500024564012806702da150caac80db0ac218241b1883c80cf0004033927902d1026e04d8e6301a202ba04dc00102fa127c04d8017083e00841ad87d6813700040be849f098e1e7c3ad8e288017057c005812702a102662ae852d0a5218ca04bc5610ab2016c041408f816a0574058817a80fb0064013808e80c3018403e407f801e12bc0c384d5083a1c82037c0310f8d019e23491c880c70064013806e801b0464031806702fe03e400680ab0a01008e3e380230c120d6403f409380ba026a048c019013d004600c801081170064045408f8032055203fc019026d01c600c822a80df00ec7384061803203d202dc019044d00ee00c803a80b3056c0c94053800205e2003c63706d615041f490f90d9e1e5c3378006809304940248d1703be3a42024c1d9016d00fe00c81608063182430780410032048a016c019025d00ae02480168033)) (q (ReplayFast.packedGroup 3 0x75c041805b002a1ca405d81ef00d607d407f80e10152030c08080df001a02f429f82d50355001600b80570a8a0382001c0370002000c002801700ae15140164005806e005c04180190015000e001808303f60052001c02707ba1444000803702b2015c2b08fcb0aba00a42979273001e002400f4001806e009c000800303f60264286851107b9000e0008037004e000c1ee851106ca026402280470105000e00080370a1a00d404c40018002000c013839b00020f6c241802f01a202ec1fb845f02ea0544013839b00020f6c05d8bf30b6e00dc24b802f002e01ac00d4001805e0e6c0318041006e005c013800501a2) (q (ReplayFast.packedGroup 2 0x104c204818f001200340458032801700dc00b800300760104002850d00aa14ec2c180270bd21f2485093b50016057c006c0050006143401b80830aba14bc02b80270002008c0038055095a002426a802b01a20122005c08b0235001e2868037012d00160038001006e005c0348003000200dc00b8027000a) (ReplayFast.packedGroup 1 0x2100f20004207809e800300f4000842508460042000c027006e005c0008003000a015428680070016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32119 : (runProg 6 (evenMask 217) (s32119,get4 s32119 0) p32119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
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
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h29 h30 h36 h42 h64 h72 h78 h87 h88 h92 h93 h106 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u100 := (R u36 Z1837 36)
  have u43 := Z2208
  have u107 := Z2209
  have u44 := (R u43 (R u42 (R u36 Z2244 36) 42) 43)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R u45 (R u43 (R u42 Z2103 42) 43) 45)
  have good : Claims4 f s32119 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4053,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1051 29),(R Z5084 u78 78),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u36 Z2050 36),Z5629,(R u36 Z2050 36),(R u36 Z2050 36)⟩,⟨(R u113 Z2928 113),(R Z7294 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4244,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1328 u30 30),(R Z5192 u78 78),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u109 Z2316 109),Z5852,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3137 109),(R (R Z7422 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4632,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5312,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u49 Z2525 49),(R (R Z6770 u16 16) u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3462,(R (R Z7729 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨Z809,(R (R Z4971 u23 23) u87 87),Z809,Z809⟩,⟨(R u36 Z1849 36),Z5500,(R u36 Z1849 36),(R u36 Z1849 36)⟩,⟨Z2731,(R Z7005 u30 30),Z2731,Z2731⟩,Z3715⟩⟩,⟨⟨⟨Z35,Z4090,Z35,Z35⟩,⟨Z1129,(R (R (R Z5111 u23 23) u78 78) u87 87),Z1129,Z1129⟩,⟨Z2089,Z5668,Z2089,Z2089⟩,⟨Z2979,(R Z7328 u16 16),Z2979,Z2979⟩⟩,⟨⟨Z300,Z4318,Z300,Z300⟩,⟨(R Z1359 u92 92),Z5219,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 (R u42 Z2334 42) 45),Z6070,(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨Z3203,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u107 Z557 107),Z4720,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1605,Z5350,Z1605,Z1605⟩,⟨(R u49 Z2576 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3519,(R (R (R Z7768 u64 64) u92 92) u128 128),Z3519,Z3519⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4992,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1931 109),(R (R Z5525 u23 23) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2774,(R Z7173 u16 16),Z2774,Z2774⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4134 u23 23) u78 78) u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R Z5133 u78 78),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u43 Z2223 43),Z5764,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3028 107),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u72 Z388 72),(R (R Z4406 u23 23) u87 87),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1415,Z5242,Z1415,Z1415⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6366 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3261 u128 128),(R (R (R Z7538 u30 30) u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z615 u92 92),Z4921,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u88 Z1653 88),Z5408,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u36 Z2645 36),(R Z6907 u92 92),(R u36 Z2645 36),(R u36 Z2645 36)⟩,⟨Z3591,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3591,Z3591⟩⟩,⟨⟨Z945,Z5034,Z945,Z945⟩,⟨Z1968,(R (R Z5563 u23 23) u87 87),Z1968,Z1968⟩,⟨Z2815,(R (R Z7201 u64 64) u128 128),Z2815,Z2815⟩,Z3823⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4183 u78 78),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1301 u93 93),(R Z5170 u78 78),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u107 Z2240 107),Z5786,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z7386 u16 16),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4496,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1431,Z5275,Z1431,Z1431⟩,⟨(R u113 Z2507 113),Z6616,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3380,(R (R Z7622 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R Z696 u30 30),Z4944,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1779 u100 100) u106 106),(R (R Z5429 u23 23) u87 87),(R (R Z1779 u100 100) u106 106),(R (R Z1779 u100 100) u106 106)⟩,⟨(R Z2679 u100 100),(R Z6937 u30 30),(R Z2679 u100 100),(R Z2679 u100 100)⟩,⟨Z3665,(R (R Z7839 u64 64) u128 128),Z3665,Z3665⟩⟩,⟨⟨Z998,(R Z5060 u78 78),Z998,Z998⟩,⟨Z1994,(R (R Z5586 u23 23) u87 87),Z1994,Z1994⟩,⟨Z2852,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2852,Z2852⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4062,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1091 u87 87),(R Z5090 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u36 Z2055 36),Z5636,(R u36 Z2055 36),(R u36 Z2055 36)⟩,⟨Z2946,(R Z7302 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z247,Z4252,Z247,Z247⟩,⟨Z1340,Z5198,Z1340,Z1340⟩,⟨(R u109 Z2322 109),Z5868,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3153 u93 93),Z7442,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u43 Z519 43),Z4648,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1572,(R (R Z5330 u23 23) u87 87),Z1572,Z1572⟩,⟨(R u49 Z2530 49),(R Z6777 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3467,(R (R Z7737 u30 30) u92 92),Z3467,Z3467⟩⟩,⟨⟨Z813,(R (R Z4976 u23 23) u87 87),Z813,Z813⟩,⟨(R (R u36 Z1858 36) u44 44),Z5507,(R (R u36 Z1858 36) u44 44),(R (R u36 Z1858 36) u44 44)⟩,⟨Z2748,(R (R Z7021 u64 64) u128 128),Z2748,Z2748⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4104,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1134 88),(R Z5115 u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z2096 u100 100),Z5680,(R Z2096 u100 100),(R Z2096 u100 100)⟩,⟨Z2990,(R (R Z7344 u16 16) u30 30),Z2990,Z2990⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z4360,(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨Z1382,(R (R Z5225 u23 23) u87 87),Z1382,Z1382⟩,⟨(R u45 Z2338 45),Z6174,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3208 u128 128),(R (R Z7478 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z568,(R Z4905 u78 78),Z568,Z568⟩,⟨(R (R Z1620 u87 87) u93 93),Z5361,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2602 113),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3553,(R Z7777 u30 30),Z3553,Z3553⟩⟩,⟨⟨Z906,Z5000,Z906,Z906⟩,⟨Z1947,(R (R Z5530 u23 23) u87 87),Z1947,Z1947⟩,⟨Z2778,(R (R Z7179 u16 16) u30 30),Z2778,Z2778⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4144 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1245 88),(R Z5137 u78 78),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u107 Z2227 107),Z5769,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3037 107),(R (R Z7365 u16 16) u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4414 u23 23) u87 87),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1419,Z5246,Z1419,Z1419⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6514,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3322,(R Z7579 u30 30),Z3322,Z3322⟩⟩,⟨⟨(R u45 Z622 45),Z4925,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5413,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2650,(R (R Z6916 u64 64) u128 128),Z2650,Z2650⟩,⟨Z3614,(R (R Z7807 u64 64) u128 128),Z3614,Z3614⟩⟩,⟨⟨Z970,Z5040,Z970,Z970⟩,⟨Z1979,(R (R Z5568 u23 23) u87 87),Z1979,Z1979⟩,⟨Z2821,Z7225,Z2821,Z2821⟩,Z3831⟩⟩,⟨⟨⟨Z181,(R (R Z4200 u23 23) u87 87),Z181,Z181⟩,⟨(R Z1306 u93 93),(R Z5175 u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2278 107),Z5819,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3102 u92 92),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z459,Z4560,Z459,Z459⟩,⟨(R u29 Z1477 29),Z5290,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2511 113),Z6680,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3417,(R (R Z7688 u30 30) u92 92),Z3417,Z3417⟩⟩,⟨⟨(R Z747 u16 16),Z4950,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1784,Z5439,Z1784,Z1784⟩,⟨(R u49 Z2688 49),Z6960,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3675,(R (R Z7848 u64 64) u128 128),Z3675,Z3675⟩⟩,⟨⟨Z1005,(R Z5066 u78 78),Z1005,Z1005⟩,⟨Z2017,Z5595,Z2017,Z2017⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R (R Z7264 u30 30) u64 64) u128 128),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4068 u23 23) u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1101,(R Z5099 u78 78),Z1101,Z1101⟩,⟨Z2063,Z5647,Z2063,Z2063⟩,⟨Z2959,(R (R Z7310 u16 16) u92 92),Z2959,Z2959⟩⟩,⟨⟨(R Z269 u8 8),Z4294,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1350,Z5205,Z1350,Z1350⟩,⟨(R u109 Z2326 109),Z5872,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7450 u92 92),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u43 Z531 43),Z4700,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1578,(R (R Z5336 u23 23) u87 87),Z1578,Z1578⟩,⟨(R u113 Z2551 113),(R Z6784 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3493,(R Z7742 u92 92),Z3493,Z3493⟩⟩,⟨⟨(R u72 Z823 72),Z4981,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R (R u36 Z1863 36) u44 44),(R (R Z5514 u23 23) u87 87),(R (R u36 Z1863 36) u44 44),(R (R u36 Z1863 36) u44 44)⟩,⟨Z2755,Z7032,Z2755,Z2755⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4112,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1138,(R Z5122 u78 78),Z1138,Z1138⟩,⟨(R u42 Z2175 42),Z5686,(R u42 Z2175 42),(R u42 Z2175 42)⟩,⟨(R Z2997 u106 106),(R Z7349 u16 16),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u72 Z333 72),(R (R Z4382 u23 23) u87 87),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1397,(R (R Z5231 u23 23) u87 87),Z1397,Z1397⟩,⟨(R u109 Z2363 109),Z6214,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3232 u64 64),(R (R Z7488 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4911 u78 78),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1624 u87 87) u93 93),Z5378,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2612 113),(R Z6852 u30 30),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3569,(R Z7783 u30 30),Z3569,Z3569⟩⟩,⟨⟨Z922,Z5016,Z922,Z922⟩,⟨Z1955,(R (R Z5546 u23 23) u87 87),Z1955,Z1955⟩,⟨Z2783,(R Z7184 u16 16),Z2783,Z2783⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4160 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1254,(R Z5153 u78 78),Z1254,Z1254⟩,⟨(R u107 Z2232 107),Z5773,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3045 107),(R Z7373 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z4450,(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨Z1423,Z5254,Z1423,Z1423⟩,⟨Z2483,(R (R (R Z6568 u64 64) u92 92) u128 128),Z2483,Z2483⟩,⟨Z3339,(R Z7595 u92 92),Z3339,Z3339⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4932,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5418 u23 23) u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2665,(R (R Z6923 u16 16) u30 30),Z2665,Z2665⟩,⟨Z3618,Z7818,Z3618,Z3618⟩⟩,⟨⟨(R Z985 u87 87),Z5051,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1986,(R (R Z5578 u23 23) u87 87),Z1986,Z1986⟩,⟨(R Z2835 u87 87),Z7246,(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4214,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1311,(R Z5184 u78 78),Z1311,Z1311⟩,⟨(R u45 Z2301 45),Z5834,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 Z3108 45),(R Z7401 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u42 Z475 42),Z4578,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R (R u29 Z1490 29) u30 30),Z5297,(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u113 Z2515 113),(R Z6715 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3439,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3439,Z3439⟩⟩,⟨⟨Z751,Z4958,Z751,Z751⟩,⟨(R u107 Z1827 107),Z5449,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2712 113),(R Z6983 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3683⟩,⟨⟨(R u88 Z1022 88),(R Z5071 u78 78),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2028,Z5610,Z2028,Z2028⟩,⟨(R u88 Z2873 88),Z7278,(R u88 Z2873 88),(R u88 Z2873 88)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4074,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1122 88),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u72 Z2079 72),Z5651,(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨(R u42 Z2966 42),(R (R Z7322 u16 16) u92 92),(R u42 Z2966 42),(R u42 Z2966 42)⟩⟩,⟨⟨(R u72 Z277 72),Z4304,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1354 u92 92),Z5210,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 (R u42 Z2330 42) 45),(R Z5994 u30 30),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨Z3189,(R Z7455 u30 30),Z3189,Z3189⟩⟩,⟨⟨(R u107 Z548 107),Z4708,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u29 Z1585 29),Z5342,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u113 Z2555 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3501,(R Z7754 u92 92),Z3501,Z3501⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4987,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1913,(R (R Z5519 u23 23) u87 87),Z1913,Z1913⟩,⟨Z2763,(R (R Z7106 u64 64) u128 128),Z2763,Z2763⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4120,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1146,(R Z5126 u78 78),Z1146,Z1146⟩,⟨(R (R u42 (R Z2179 u41 41) 42) u44 44),Z5705,(R (R u42 (R Z2179 u41 41) 42) u44 44),(R (R u42 (R Z2179 u41 41) 42) u44 44)⟩,⟨(R u43 Z3009 43),(R (R Z7356 u16 16) u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z4401 u23 23) u87 87),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R Z1410 u92 92),Z5235,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3237,(R Z7528 u92 92),Z3237,Z3237⟩⟩,⟨⟨Z606,(R Z4917 u78 78),Z606,Z606⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5393,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2617 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3579,(R Z7788 u30 30),Z3579,Z3579⟩⟩,⟨⟨Z932,Z5020,Z932,Z932⟩,⟨Z1964,(R (R Z5550 u23 23) u87 87),Z1964,Z1964⟩,⟨Z2789,Z7191,Z2789,Z2789⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4176 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1278,(R Z5165 u78 78),Z1278,Z1278⟩,⟨(R u107 Z2236 107),Z5782,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z7379 u16 16),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u72 Z401 72),Z4474,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1427,Z5269,Z1427,Z1427⟩,⟨(R u49 Z2495 49),(R Z6590 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3372,(R Z7600 u30 30),Z3372,Z3372⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4936,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1731,(R (R Z5424 u23 23) u87 87),Z1731,Z1731⟩,⟨(R Z2675 u100 100),(R Z6928 u16 16),(R Z2675 u100 100),(R Z2675 u100 100)⟩,⟨Z3653,(R (R Z7829 u64 64) u128 128),Z3653,Z3653⟩⟩,⟨⟨Z991,Z5055,Z991,Z991⟩,⟨Z1990,(R (R Z5582 u23 23) u87 87),Z1990,Z1990⟩,⟨Z2840,(R Z7251 u92 92),Z2840,Z2840⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4234,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1321,(R Z5188 u78 78),Z1321,Z1321⟩,⟨(R u45 (R Z2312 u41 41) 45),Z5847,(R u45 (R Z2312 u41 41) 45),(R u45 (R Z2312 u41 41) 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7410 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z488,Z4586,Z488,Z488⟩,⟨Z1558,Z5307,Z1558,Z1558⟩,⟨(R u113 Z2519 113),(R Z6765 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3455,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨Z774,Z4965,Z774,Z774⟩,⟨(R u36 Z1840 36),Z5483,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u113 Z2719 113),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3708⟩,⟨⟨Z1031,(R Z5078 u78 78),Z1031,Z1031⟩,⟨Z2046,Z5615,Z2046,Z2046⟩,⟨(R u88 Z2885 88),(R (R Z7289 u64 64) u128 128),(R u88 Z2885 88),(R u88 Z2885 88)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4054,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1065 u23 23),(R Z5085 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2051,Z5630,Z2051,Z2051⟩,⟨(R u113 Z2934 113),(R (R Z7297 u16 16) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4246,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1330 u30 30),(R (R Z5194 u23 23) u87 87),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 Z2317 109),Z5863,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3139 109),(R Z7434 u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4636,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R (R Z1569 u78 78) u93 93),(R (R Z5313 u23 23) u87 87),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u49 Z2526 49),(R Z6773 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3463,(R (R Z7732 u64 64) u128 128),Z3463,Z3463⟩⟩,⟨⟨Z810,(R (R Z4972 u23 23) u87 87),Z810,Z810⟩,⟨(R u36 Z1850 36),Z5502,(R u36 Z1850 36),(R u36 Z1850 36)⟩,⟨Z2734,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2734,Z2734⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4092,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1131,(R (R (R Z5112 u23 23) u78 78) u87 87),Z1131,Z1131⟩,⟨(R u72 Z2090 72),Z5669,(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨Z2983,(R Z7330 u16 16),Z2983,Z2983⟩⟩,⟨⟨Z318,Z4320,Z318,Z318⟩,⟨Z1360,Z5221,Z1360,Z1360⟩,⟨(R u45 (R u42 Z2335 42) 45),Z6072,(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,⟨(R Z3205 u128 128),Z7463,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u107 Z558 107),Z4724,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1608,Z5351,Z1608,Z1608⟩,⟨(R u49 Z2578 49),(R Z6809 u30 30),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3521,(R Z7772 u30 30),Z3521,Z3521⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4994,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1939,(R (R Z5527 u23 23) u87 87),Z1939,Z1939⟩,⟨Z2775,(R Z7175 u16 16),Z2775,Z2775⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1242 88),(R Z5134 u78 78),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u43 Z2224 43),Z5765,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3031 107),(R (R Z7362 u16 16) u30 30),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (R Z4408 u23 23) u87 87),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1416,Z5243,Z1416,Z1416⟩,⟨Z2435,(R (R Z6446 u64 64) u128 128),Z2435,Z2435⟩,⟨(R Z3262 u128 128),(R (R Z7560 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z616 u92 92),Z4922,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1654,Z5409,Z1654,Z1654⟩,⟨Z2646,(R Z6908 u30 30),Z2646,Z2646⟩,⟨Z3595,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨(R Z958 u23 23),Z5035,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1969,(R (R Z5564 u23 23) u87 87),Z1969,Z1969⟩,⟨Z2816,Z7216,Z2816,Z2816⟩,Z3825⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4184 u78 78),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1302 u93 93),(R Z5171 u78 78),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u107 Z2241 107),Z5787,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3099 u128 128),(R (R (R Z7387 u16 16) u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4508,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1432,Z5276,Z1432,Z1432⟩,⟨(R u113 Z2508 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3388,(R (R Z7626 u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4945,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1780 u100 100),(R (R Z5430 u23 23) u87 87),(R Z1780 u100 100),(R Z1780 u100 100)⟩,⟨(R Z2680 u100 100),Z6938,(R Z2680 u100 100),(R Z2680 u100 100)⟩,⟨Z3671,(R (R Z7841 u64 64) u128 128),Z3671,Z3671⟩⟩,⟨⟨Z999,(R Z5061 u78 78),Z999,Z999⟩,⟨Z1995,Z5588,Z1995,Z1995⟩,⟨(R Z2861 u64 64),(R Z7258 u30 30),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4064,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1093 u93 93),(R Z5094 u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2057,Z5644,Z2057,Z2057⟩,⟨Z2947,(R Z7303 u16 16),Z2947,Z2947⟩⟩,⟨⟨Z256,(R (R Z4260 u23 23) u87 87),Z256,Z256⟩,⟨Z1341,Z5200,Z1341,Z1341⟩,⟨(R u109 Z2323 109),Z5869,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3158,(R (R Z7443 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u43 Z522 43),Z4656,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u29 Z1573 29),(R (R Z5332 u23 23) u87 87),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u49 Z2532 49),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3488,(R (R Z7739 u30 30) u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u72 Z820 72),(R (R Z4977 u23 23) u87 87),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R (R u36 Z1859 36) u44 44),(R (R Z5509 u23 23) u87 87),(R (R u36 Z1859 36) u44 44),(R (R u36 Z1859 36) u44 44)⟩,⟨Z2749,Z7023,Z2749,Z2749⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4105,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1135 88),(R Z5117 u78 78),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5682,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2993 u106 106),(R Z7345 u16 16),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4370 u23 23) u87 87),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1383,(R (R Z5227 u23 23) u87 87),Z1383,Z1383⟩,⟨(R u45 Z2339 45),Z6178,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3209,(R (R Z7482 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z579,(R (R (R Z4907 u23 23) u78 78) u87 87),Z579,Z579⟩,⟨(R Z1621 u93 93),Z5374,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2603 113),(R Z6849 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3557,(R Z7778 u30 30),Z3557,Z3557⟩⟩,⟨⟨Z907,Z5001,Z907,Z907⟩,⟨Z1949,(R (R Z5531 u23 23) u87 87),Z1949,Z1949⟩,⟨Z2780,(R Z7180 u16 16),Z2780,Z2780⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4150 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 (R u72 Z1246 72) 88),(R Z5149 u78 78),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R u107 Z2228 107),Z5770,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3041 107),(R (R Z7366 u16 16) u30 30),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),(R (R Z4416 u23 23) u87 87),(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨Z1420,Z5248,Z1420,Z1420⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z6534 u30 30) u92 92),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3325,Z7584,Z3325,Z3325⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4927,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1678,Z5414,Z1678,Z1678⟩,⟨Z2659,(R Z6918 u16 16),Z2659,Z2659⟩,⟨Z3615,(R (R Z7811 u64 64) u128 128),Z3615,Z3615⟩⟩,⟨⟨Z971,Z5047,Z971,Z971⟩,⟨Z1981,(R (R Z5569 u23 23) u87 87),Z1981,Z1981⟩,⟨Z2827,(R Z7238 u92 92),Z2827,Z2827⟩,Z3842⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4204,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1307,(R Z5176 u78 78),Z1307,Z1307⟩,⟨(R u45 Z2297 45),Z5821,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R (R Z7394 u16 16) u64 64) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u42 Z466 42),Z4572,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R (R u29 Z1487 29) u30 30),Z5291,(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u113 Z2512 113),Z6694,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3432,(R Z7689 u92 92),Z3432,Z3432⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4952 u23 23) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 (R u36 Z1789 36) 43),Z5441,(R u43 (R u36 Z1789 36) 43),(R u43 (R u36 Z1789 36) 43)⟩,⟨(R u49 Z2694 49),(R Z6962 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3677,(R (R Z7850 u64 64) u128 128),Z3677,Z3677⟩⟩,⟨⟨Z1009,(R Z5068 u78 78),Z1009,Z1009⟩,⟨Z2018,Z5596,Z2018,Z2018⟩,⟨Z2867,(R (R Z7271 u64 64) u128 128),Z2867,Z2867⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4070,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1102,(R Z5101 u78 78),Z1102,Z1102⟩,⟨(R u36 Z2066 36),Z5648,(R u36 Z2066 36),(R u36 Z2066 36)⟩,⟨(R u42 Z2962 42),(R Z7314 u16 16),(R u42 Z2962 42),(R u42 Z2962 42)⟩⟩,⟨⟨(R Z270 u8 8),Z4295,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1351,Z5206,Z1351,Z1351⟩,⟨(R u109 Z2327 109),Z5962,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7451 u92 92),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4702,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1579,(R (R Z5338 u23 23) u87 87),Z1579,Z1579⟩,⟨(R u113 Z2552 113),Z6785,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3495,(R (R (R Z7747 u64 64) u92 92) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R Z826 u78 78),Z4983,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1890,(R (R Z5516 u23 23) u87 87),Z1890,Z1890⟩,⟨Z2757,(R (R Z7033 u64 64) u128 128),Z2757,Z2757⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4114,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1139,(R Z5123 u78 78),Z1139,Z1139⟩,⟨(R (R u42 (R Z2176 u41 41) 42) u44 44),Z5699,(R (R u42 (R Z2176 u41 41) 42) u44 44),(R (R u42 (R Z2176 u41 41) 42) u44 44)⟩,⟨(R Z2998 u106 106),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u72 Z335 72),(R (R Z4384 u23 23) u87 87),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R Z1407 u92 92),(R (R Z5232 u23 23) u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6218,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3234 u64 64),(R Z7492 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4913 u78 78),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1625,Z5379,Z1625,Z1625⟩,⟨(R u113 Z2613 113),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3570,(R Z7784 u30 30),Z3570,Z3570⟩⟩,⟨⟨Z924,Z5017,Z924,Z924⟩,⟨Z1956,(R (R Z5547 u23 23) u87 87),Z1956,Z1956⟩,⟨Z2784,(R Z7185 u16 16),Z2784,Z2784⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4170 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1255 29),(R Z5154 u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u107 Z2233 107),Z5779,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3052,(R Z7374 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u72 Z397 72),Z4452,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1424,Z5255,Z1424,Z1424⟩,⟨(R Z2484 u128 128),(R Z6574 u30 30),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3351,(R (R (R Z7596 u64 64) u92 92) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u109 Z657 109),Z4933,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5419 u23 23) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2667,(R Z6925 u16 16),Z2667,Z2667⟩,⟨Z3619,Z7819,Z3619,Z3619⟩⟩,⟨⟨Z986,Z5052,Z986,Z986⟩,⟨Z1987,(R (R Z5579 u23 23) u87 87),Z1987,Z1987⟩,⟨(R Z2836 u87 87),(R (R Z7247 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4216,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1315,(R Z5185 u78 78),Z1315,Z1315⟩,⟨(R u45 Z2309 45),Z5835,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3113 45),(R Z7402 u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u42 Z477 42),Z4580,(R u42 Z477 42),(R u42 Z477 42)⟩,⟨(R (R u29 Z1491 29) u30 30),Z5303,(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R u113 Z2516 113),(R Z6722 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3451,(R Z7697 u30 30),Z3451,Z3451⟩⟩,⟨⟨Z756,Z4961,Z756,Z756⟩,⟨(R u107 Z1828 107),Z5451,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2713 113),Z6988,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3684⟩,⟨⟨Z1025,(R Z5072 u78 78),Z1025,Z1025⟩,⟨Z2041,Z5612,Z2041,Z2041⟩,⟨(R u88 Z2876 88),Z7279,(R u88 Z2876 88),(R u88 Z2876 88)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4075,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1123 88),(R (R (R Z5107 u23 23) u78 78) u87 87),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z2083,Z5652,Z2083,Z2083⟩,⟨Z2968,(R (R Z7323 u16 16) u30 30),Z2968,Z2968⟩⟩,⟨⟨(R u72 Z286 72),Z4308,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1355 u92 92),Z5214,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2331 45),Z6034,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3191,(R Z7456 u30 30),Z3191,Z3191⟩⟩,⟨⟨(R u107 Z551 107),Z4710,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u29 Z1588 29),Z5347,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u113 Z2556 113),(R Z6796 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3505,(R (R (R Z7762 u64 64) u92 92) u128 128),Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4988,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1918 109),(R (R Z5520 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2768,(R Z7139 u30 30),Z2768,Z2768⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4122 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1238 88),(R Z5128 u78 78),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u42 (R Z2180 u41 41) 42),Z5707,(R u42 (R Z2180 u41 41) 42),(R u42 (R Z2180 u41 41) 42)⟩,⟨(R u43 Z3011 43),(R (R Z7357 u16 16) u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R (R Z4402 u23 23) u87 87),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R Z1411 u92 92),Z5237,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6306,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3252,(R (R (R Z7530 u64 64) u92 92) u128 128),Z3252,Z3252⟩⟩,⟨⟨(R Z612 u92 92),(R Z4918 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z5394,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨Z2628,(R (R Z6877 u64 64) u128 128),Z2628,Z2628⟩,⟨Z3581,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3581,Z3581⟩⟩,⟨⟨Z933,Z5031,Z933,Z933⟩,⟨Z1965,(R (R Z5559 u23 23) u87 87),Z1965,Z1965⟩,⟨Z2795,(R Z7192 u92 92),Z2795,Z2795⟩,Z3813⟩⟩,⟨⟨⟨Z139,(R Z4180 u78 78),Z139,Z139⟩,⟨Z1283,(R Z5167 u78 78),Z1283,Z1283⟩,⟨(R u107 Z2237 107),Z5783,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R (R Z7382 u16 16) u64 64) u128 128),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4476,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1428,Z5270,Z1428,Z1428⟩,⟨(R u49 Z2496 49),(R Z6594 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3373,(R Z7601 u30 30),Z3373,Z3373⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4938 u23 23) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u42 (R u36 Z1742 36) 42),(R (R Z5426 u23 23) u87 87),(R u42 (R u36 Z1742 36) 42),(R u42 (R u36 Z1742 36) 42)⟩,⟨Z2676,(R Z6930 u16 16),Z2676,Z2676⟩,⟨Z3654,Z7833,Z3654,Z3654⟩⟩,⟨⟨Z992,Z5056,Z992,Z992⟩,⟨Z1991,(R (R Z5583 u23 23) u87 87),Z1991,Z1991⟩,⟨Z2841,(R Z7252 u92 92),Z2841,Z2841⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4236,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1322,(R Z5189 u78 78),Z1322,Z1322⟩,⟨(R u109 Z2313 109),Z5848,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7412,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z499,Z4588,Z499,Z499⟩,⟨Z1560,Z5308,Z1560,Z1560⟩,⟨(R u113 Z2521 113),(R Z6766 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3456,(R (R Z7711 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨Z775,(R (R Z4966 u23 23) u87 87),Z775,Z775⟩,⟨(R u36 Z1841 36),Z5487,(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨(R u113 Z2720 113),(R Z7002 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3710⟩,⟨⟨(R u88 Z1034 88),(R Z5080 u78 78),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2047,Z5616,Z2047,Z2047⟩,⟨(R Z2887 u128 128),(R (R Z7291 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩,Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4055,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z5086 u78 78),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2052,Z5631,Z2052,Z2052⟩,⟨(R u113 Z2937 113),(R (R Z7298 u16 16) u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4248,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1338,Z5195,Z1338,Z1338⟩,⟨(R u109 Z2320 109),Z5865,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3143 109),(R Z7435 u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4640,(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R (R Z1570 u78 78) u93 93),(R (R Z5327 u23 23) u87 87),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u49 Z2527 49),(R Z6774 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3464,(R (R Z7733 u30 30) u92 92),Z3464,Z3464⟩⟩,⟨⟨(R u72 Z811 72),(R (R Z4974 u23 23) u87 87),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u36 Z1853 36),Z5503,(R u36 Z1853 36),(R u36 Z1853 36)⟩,⟨Z2736,Z7009,Z2736,Z2736⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4094,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1132 88),(R (R (R Z5113 u23 23) u78 78) u87 87),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u72 Z2091 72),Z5670,(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨Z2985,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4350,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1362,(R (R Z5222 u23 23) u87 87),Z1362,Z1362⟩,⟨(R u45 (R u42 Z2336 42) 45),Z6074,(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩,⟨(R Z3206 u128 128),Z7464,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z559,Z4732,Z559,Z559⟩,⟨Z1617,Z5353,Z1617,Z1617⟩,⟨(R u49 Z2579 49),(R Z6843 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3524,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3524,Z3524⟩⟩,⟨⟨Z894,Z4997,Z894,Z894⟩,⟨Z1943,(R (R Z5528 u23 23) u87 87),Z1943,Z1943⟩,⟨Z2776,(R Z7177 u16 16),Z2776,Z2776⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4140 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u72 Z1243 72) 88),(R Z5135 u78 78),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u44 44),Z5766,(R (R u43 (R Z2225 u41 41) 43) u44 44),(R (R u43 (R Z2225 u41 41) 43) u44 44)⟩,⟨(R u107 Z3033 107),(R (R Z7363 u16 16) u30 30),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u72 Z390 72),(R (R Z4410 u23 23) u87 87),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1417,Z5244,Z1417,Z1417⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6498 u30 30),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3263,(R (R Z7563 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4923 u23 23) u87 87),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u88 Z1659 88),Z5410,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u36 Z2647 36),Z6913,(R u36 Z2647 36),(R u36 Z2647 36)⟩,⟨Z3596,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3596,Z3596⟩⟩,⟨⟨(R Z959 u23 23),Z5038,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1975,(R (R Z5565 u23 23) u87 87),Z1975,Z1975⟩,⟨Z2818,(R Z7217 u92 92),Z2818,Z2818⟩,Z3829⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4188 u78 78),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1304,(R Z5173 u78 78),Z1304,Z1304⟩,⟨(R u107 Z2274 107),Z5788,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7389 u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z449 65),Z4512,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1433,Z5288,Z1433,Z1433⟩,⟨(R u113 Z2509 113),Z6638,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3390,(R (R Z7629 u64 64) u128 128),Z3390,Z3390⟩⟩,⟨⟨Z724,Z4947,Z724,Z724⟩,⟨(R (R Z1781 u100 100) u106 106),Z5435,(R (R Z1781 u100 100) u106 106),(R (R Z1781 u100 100) u106 106)⟩,⟨(R u49 Z2682 49),(R (R Z6945 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3672,(R (R Z7845 u64 64) u128 128),Z3672,Z3672⟩⟩,⟨⟨Z1003,(R Z5063 u78 78),Z1003,Z1003⟩,⟨Z1996,Z5590,Z1996,Z1996⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7261 u30 30),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4066 u23 23) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5097 u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u36 Z2060 36),Z5645,(R u36 Z2060 36),(R u36 Z2060 36)⟩,⟨(R u42 Z2952 42),(R Z7305 u16 16),(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩,⟨⟨Z267,Z4262,Z267,Z267⟩,⟨Z1342,Z5203,Z1342,Z1342⟩,⟨(R u109 Z2324 109),Z5870,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3179 u64 64),(R (R Z7444 u30 30) u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u43 Z528 43),Z4693,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u29 Z1575 29),(R (R Z5333 u23 23) u87 87),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u113 Z2549 113),Z6779,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3489,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u72 Z821 72),(R (R Z4978 u23 23) u87 87),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R (R u36 Z1861 36) u44 44),(R (R Z5511 u23 23) u87 87),(R (R u36 Z1861 36) u44 44),(R (R u36 Z1861 36) u44 44)⟩,⟨Z2750,(R (R Z7026 u64 64) u128 128),Z2750,Z2750⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4107,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1136 88),(R Z5119 u78 78),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5684,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2995 u106 106),(R Z7347 u16 16),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u72 Z330 72),(R (R Z4372 u23 23) u87 87),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1384,(R (R Z5228 u23 23) u87 87),Z1384,Z1384⟩,⟨(R u109 Z2357 109),(R Z6198 u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3210 u128 128),(R (R Z7485 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4908 u78 78),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R (R Z1622 u87 87) u93 93),Z5375,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2604 113),(R Z6850 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3560,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3560,Z3560⟩⟩,⟨⟨Z908,Z5013,Z908,Z908⟩,⟨Z1950,(R (R Z5543 u23 23) u87 87),Z1950,Z1950⟩,⟨Z2781,(R Z7182 u16 16),Z2781,Z2781⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4152 u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 (R u72 Z1247 72) 88),(R Z5150 u78 78),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u107 Z2229 107),Z5771,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3042 107),(R (R Z7368 u16 16) u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u72 Z394 72),(R (R Z4420 u23 23) u87 87),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1421,Z5250,Z1421,Z1421⟩,⟨Z2479,(R Z6542 u92 92),Z2479,Z2479⟩,⟨Z3328,Z7586,Z3328,Z3328⟩⟩,⟨⟨(R u45 Z631 45),Z4929,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5415,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2661,(R Z6921 u16 16),Z2661,Z2661⟩,⟨Z3616,(R (R Z7816 u64 64) u128 128),Z3616,Z3616⟩⟩,⟨⟨(R Z983 u87 87),Z5049,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1982,(R (R Z5570 u23 23) u87 87),Z1982,Z1982⟩,⟨Z2830,(R Z7239 u30 30),Z2830,Z2830⟩,Z3854⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4206,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1309,(R Z5177 u78 78),Z1309,Z1309⟩,⟨(R u45 Z2299 45),Z5822,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R (R Z7396 u16 16) u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z471,Z4574,Z471,Z471⟩,⟨(R (R u29 Z1488 29) u30 30),Z5295,(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u113 Z2513 113),(R (R Z6698 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3433,(R Z7693 u92 92),Z3433,Z3433⟩⟩,⟨⟨(R Z749 u16 16),Z4953,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 (R u36 Z1792 36) 43),Z5446,(R u43 (R u36 Z1792 36) 43),(R u43 (R u36 Z1792 36) 43)⟩,⟨(R u49 Z2700 49),Z6963,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3680,(R (R Z7851 u64 64) u128 128),Z3680,Z3680⟩⟩,⟨⟨(R u88 Z1016 88),(R Z5069 u78 78),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2020,Z5597,Z2020,Z2020⟩,⟨(R u88 Z2870 88),Z7272,(R u88 Z2870 88),(R u88 Z2870 88)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4072,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1105,Z1105⟩,⟨Z2077,Z5649,Z2077,Z2077⟩,⟨(R u42 Z2963 42),(R Z7315 u16 16),(R u42 Z2963 42),(R u42 Z2963 42)⟩⟩,⟨⟨Z272,Z4296,Z272,Z272⟩,⟨Z1352,Z5207,Z1352,Z1352⟩,⟨(R u109 Z2328 109),Z5986,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3183 u30 30),(R (R (R Z7452 u64 64) u92 92) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u107 Z545 107),Z4704,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1582,(R (R Z5339 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u113 Z2553 113),Z6788,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3498,(R Z7748 u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4984,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 Z1892 45),(R (R Z5517 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2759,(R (R Z7035 u64 64) u128 128),Z2759,Z2759⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4116,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1140,(R Z5124 u78 78),Z1140,Z1140⟩,⟨(R (R u42 (R Z2177 u41 41) 42) u44 44),Z5700,(R (R u42 (R Z2177 u41 41) 42) u44 44),(R (R u42 (R Z2177 u41 41) 42) u44 44)⟩,⟨Z2999,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4392 u23 23) u87 87),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1408 u92 92),(R (R Z5233 u23 23) u87 87),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6230 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3235 u64 64),(R (R Z7500 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4914 u78 78),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),Z5381,(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u113 Z2614 113),Z6858,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3572,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3572,Z3572⟩⟩,⟨⟨Z930,Z5018,Z930,Z930⟩,⟨Z1959,(R (R Z5548 u23 23) u87 87),Z1959,Z1959⟩,⟨Z2786,(R Z7186 u16 16),Z2786,Z2786⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4172 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1258,(R Z5155 u78 78),Z1258,Z1258⟩,⟨(R u107 Z2234 107),Z5780,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3056,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3056,Z3056⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4456,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1425,Z5256,Z1425,Z1425⟩,⟨(R Z2485 u128 128),(R Z6578 u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3352,(R Z7598 u30 30),Z3352,Z3352⟩⟩,⟨⟨(R u109 Z659 109),Z4934,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5421 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2669,(R Z6926 u16 16),Z2669,Z2669⟩,⟨Z3620,(R (R Z7822 u64 64) u128 128),Z3620,Z3620⟩⟩,⟨⟨(R Z988 u87 87),Z5053,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1988,(R (R Z5580 u23 23) u87 87),Z1988,Z1988⟩,⟨(R Z2837 u87 87),(R (R Z7248 u30 30) u92 92),(R Z2837 u87 87),(R Z2837 u87 87)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4222,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1316,(R Z5186 u78 78),Z1316,Z1316⟩,⟨(R u45 Z2310 45),Z5836,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7406,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u42 Z478 42),Z4582,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u29 Z1492 29),Z5305,(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u113 Z2517 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3452,(R Z7701 u30 30),Z3452,Z3452⟩⟩,⟨⟨Z772,Z4962,Z772,Z772⟩,⟨(R Z1833 u100 100),Z5453,(R Z1833 u100 100),(R Z1833 u100 100)⟩,⟨(R u113 Z2714 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3686⟩,⟨⟨(R u88 Z1027 88),(R (R (R Z5074 u23 23) u78 78) u87 87),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2043,Z5613,Z2043,Z2043⟩,⟨(R u88 Z2879 88),(R (R Z7286 u64 64) u128 128),(R u88 Z2879 88),(R u88 Z2879 88)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4076,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1124 88),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u72 Z2084 72),Z5664,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2973,(R Z7325 u16 16),Z2973,Z2973⟩⟩,⟨⟨(R u72 Z289 72),Z4312,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1356 u92 92),Z5217,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2332 45),Z6058,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3193,(R Z7457 u30 30),Z3193,Z3193⟩⟩,⟨⟨(R u107 Z554 107),Z4712,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1591,Z5348,Z1591,Z1591⟩,⟨(R u113 Z2557 113),Z6801,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3506,(R Z7764 u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4989,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1924 109),(R (R Z5522 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2769,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2769,Z2769⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4124 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R Z5130 u78 78),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u43 Z2221 43),Z5761,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3016 43),(R (R Z7358 u16 16) u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4403 u23 23) u87 87),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1412,Z5239,Z1412,Z1412⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6310 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3258 u128 128),(R Z7533 u30 30),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z613,(R Z4919 u78 78),Z613,Z613⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5395,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u36 Z2634 36),(R Z6901 u16 16),(R u36 Z2634 36),(R u36 Z2634 36)⟩,⟨Z3585,(R Z7791 u30 30),Z3585,Z3585⟩⟩,⟨⟨Z934,Z5032,Z934,Z934⟩,⟨Z1966,(R (R Z5561 u23 23) u87 87),Z1966,Z1966⟩,⟨Z2804,(R Z7193 u30 30),Z2804,Z2804⟩,Z3816⟩⟩,⟨⟨⟨Z141,(R Z4181 u78 78),Z141,Z141⟩,⟨Z1284,(R Z5168 u78 78),Z1284,Z1284⟩,⟨(R u107 Z2238 107),Z5784,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3076 u44 44),(R Z7383 u16 16),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R Z429 u41 41),Z4484,(R Z429 u41 41),(R Z429 u41 41)⟩,⟨Z1429,Z5273,Z1429,Z1429⟩,⟨(R u49 Z2505 49),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3375,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4939,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u36 Z1743 36),(R (R Z5427 u23 23) u87 87),(R u36 Z1743 36),(R u36 Z1743 36)⟩,⟨(R Z2677 u100 100),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z2677 u100 100),(R Z2677 u100 100)⟩,⟨Z3656,(R (R Z7836 u64 64) u128 128),Z3656,Z3656⟩⟩,⟨⟨Z993,(R Z5058 u78 78),Z993,Z993⟩,⟨Z1992,(R (R Z5584 u23 23) u87 87),Z1992,Z1992⟩,⟨Z2843,(R Z7253 u92 92),Z2843,Z2843⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4238,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1323,(R Z5190 u78 78),Z1323,Z1323⟩,⟨(R u109 Z2314 109),Z5849,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7414 u30 30),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z506 u78 78),Z4629,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1563,Z5309,Z1563,Z1563⟩,⟨Z2522,(R Z6768 u16 16),Z2522,Z2522⟩,⟨Z3458,(R (R Z7726 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨Z776,(R (R Z4967 u23 23) u87 87),Z776,Z776⟩,⟨(R u36 Z1843 36),Z5489,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u113 Z2725 113),(R Z7003 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3712⟩,⟨⟨(R Z1039 u92 92),(R Z5081 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2048,Z5627,Z2048,Z2048⟩,⟨(R u49 Z2902 49),(R (R Z7292 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4056,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R (R Z5088 u23 23) u78 78) u87 87),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u36 Z2054 36),Z5635,(R u36 Z2054 36),(R u36 Z2054 36)⟩,⟨Z2942,(R Z7299 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z244,Z4250,Z244,Z244⟩,⟨Z1339,Z5196,Z1339,Z1339⟩,⟨(R u109 Z2321 109),Z5867,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3145 109),Z7440,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z512,Z4644,Z512,Z512⟩,⟨(R Z1571 u78 78),(R (R Z5328 u23 23) u87 87),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u49 Z2529 49),(R Z6775 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3465,(R (R Z7735 u30 30) u92 92),Z3465,Z3465⟩⟩,⟨⟨(R u72 Z812 72),(R (R Z4975 u23 23) u87 87),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u36 Z1856 36),Z5505,(R u36 Z1856 36),(R u36 Z1856 36)⟩,⟨Z2746,Z7012,Z2746,Z2746⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4102,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1133 88),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u72 Z2095 72),Z5671,(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2987,(R (R Z7343 u16 16) u92 92),Z2987,Z2987⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4352,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1381,(R (R Z5223 u23 23) u87 87),Z1381,Z1381⟩,⟨(R u45 Z2337 45),Z6094,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3207 u128 128),(R (R Z7467 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z565,(R Z4904 u78 78),Z565,Z565⟩,⟨(R (R Z1619 u87 87) u93 93),Z5358,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u49 Z2588 49),(R Z6845 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3525,(R Z7776 u30 30),Z3525,Z3525⟩⟩,⟨⟨Z905,Z4999,Z905,Z905⟩,⟨Z1944,(R (R Z5529 u23 23) u87 87),Z1944,Z1944⟩,⟨Z2777,(R (R Z7178 u16 16) u92 92),Z2777,Z2777⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4142 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R Z5136 u78 78),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u107 Z2226 107),Z5767,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3035 107),(R (R Z7364 u16 16) u30 30),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R Z4412 u23 23) u87 87),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1418,Z5245,Z1418,Z1418⟩,⟨(R (R Z2457 u16 16) u44 44),Z6506,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3319,(R Z7578 u92 92),Z3319,Z3319⟩⟩,⟨⟨Z618,Z4924,Z618,Z618⟩,⟨(R u88 Z1665 88),Z5411,(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u36 Z2648 36),Z6915,(R u36 Z2648 36),(R u36 Z2648 36)⟩,⟨Z3613,(R (R Z7802 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨Z960,Z5039,Z960,Z960⟩,⟨Z1976,(R (R Z5567 u23 23) u87 87),Z1976,Z1976⟩,⟨Z2819,(R Z7218 u30 30),Z2819,Z2819⟩,Z3830⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4192,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1305 u93 93),(R Z5174 u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2275 107),Z5818,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7390 u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z455,Z4558,Z455,Z455⟩,⟨Z1437,Z5289,Z1437,Z1437⟩,⟨(R u113 Z2510 113),(R (R Z6650 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3401,(R (R Z7631 u64 64) u128 128),Z3401,Z3401⟩⟩,⟨⟨(R Z746 u16 16),Z4949,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1782 u106 106),Z5438,(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R u49 Z2687 49),(R Z6950 u30 30),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3674,(R (R Z7847 u64 64) u128 128),Z3674,Z3674⟩⟩,⟨⟨Z1004,(R Z5065 u78 78),Z1004,Z1004⟩,⟨Z2006,Z5593,Z2006,Z2006⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7263 u30 30),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4067 u23 23) u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R Z5098 u78 78),Z1095,Z1095⟩,⟨(R u36 Z2061 36),Z5646,(R u36 Z2061 36),(R u36 Z2061 36)⟩,⟨(R u42 Z2958 42),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u42 Z2958 42),(R u42 Z2958 42)⟩⟩,⟨⟨(R Z268 u8 8),Z4293,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1343,Z5204,Z1343,Z1343⟩,⟨(R u109 Z2325 109),Z5871,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7448 u92 92),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u43 Z530 43),Z4696,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u29 Z1576 29),(R (R Z5335 u23 23) u87 87),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u113 Z2550 113),(R Z6783 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3491,(R Z7741 u92 92),Z3491,Z3491⟩⟩,⟨⟨Z822,Z4979,Z822,Z822⟩,⟨(R (R u36 Z1862 36) u44 44),(R (R Z5513 u23 23) u87 87),(R (R u36 Z1862 36) u44 44),(R (R u36 Z1862 36) u44 44)⟩,⟨Z2754,(R (R Z7030 u64 64) u128 128),Z2754,Z2754⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4108,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1137 88),(R Z5120 u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5685,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2996 u106 106),(R Z7348 u16 16),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4376 u23 23) u87 87),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1385,(R (R Z5230 u23 23) u87 87),Z1385,Z1385⟩,⟨(R u109 Z2358 109),Z6206,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3211,(R (R Z7487 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4909 u78 78),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1623 u87 87),Z5377,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2605 113),(R Z6851 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3564,(R Z7782 u30 30),Z3564,Z3564⟩⟩,⟨⟨Z920,Z5014,Z920,Z920⟩,⟨Z1953,(R (R Z5544 u23 23) u87 87),Z1953,Z1953⟩,⟨Z2782,(R Z7183 u16 16),Z2782,Z2782⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4158 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R Z1249 u87 87) 88),(R Z5152 u78 78),(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨(R u107 Z2230 107),Z5772,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3044 107),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4430,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1422,Z5253,Z1422,Z1422⟩,⟨(R Z2482 u128 128),(R Z6550 u92 92),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3337,(R (R Z7587 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u45 Z633 45),Z4930,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5417,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2663,(R (R Z6922 u16 16) u92 92),Z2663,Z2663⟩,⟨Z3617,(R (R Z7817 u64 64) u128 128),Z3617,Z3617⟩⟩,⟨⟨(R Z984 u87 87),Z5050,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1985,(R (R Z5577 u23 23) u87 87),Z1985,Z1985⟩,⟨Z2834,Z7244,Z2834,Z2834⟩,Z3858⟩⟩,⟨⟨⟨Z194,Z4208,Z194,Z194⟩,⟨Z1310,(R Z5183 u78 78),Z1310,Z1310⟩,⟨(R u45 Z2300 45),Z5833,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3105,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u42 Z472 42),Z4576,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R (R u29 Z1489 29) u30 30),Z5296,(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u113 Z2514 113),(R (R Z6710 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3434,(R Z7695 u92 92),Z3434,Z3434⟩⟩,⟨⟨Z750,Z4954,Z750,Z750⟩,⟨(R u43 (R u36 Z1793 36) 43),Z5447,(R u43 (R u36 Z1793 36) 43),(R u43 (R u36 Z1793 36) 43)⟩,⟨(R u113 Z2708 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3682⟩,⟨⟨(R u88 Z1021 88),(R Z5070 u78 78),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2021,Z5609,Z2021,Z2021⟩,⟨Z2872,(R (R Z7277 u64 64) u128 128),Z2872,Z2872⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4073,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1114,Z1114⟩,⟨Z2078,Z5650,Z2078,Z2078⟩,⟨(R u42 Z2965 42),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨(R Z273 u8 8),Z4298,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1353,(R (R Z5208 u23 23) u87 87),Z1353,Z1353⟩,⟨Z2329,(R Z5990 u92 92),Z2329,Z2329⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7454 u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u107 Z547 107),Z4706,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u29 Z1584 29),Z5340,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u113 Z2554 113),Z6790,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3500,(R (R (R Z7753 u64 64) u92 92) u128 128),Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4986,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u45 Z1904 45),(R (R Z5518 u23 23) u87 87),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2762,(R (R Z7081 u64 64) u128 128),Z2762,Z2762⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4118,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1141,(R Z5125 u78 78),Z1141,Z1141⟩,⟨(R (R u42 (R Z2178 u41 41) 42) u44 44),Z5701,(R (R u42 (R Z2178 u41 41) 42) u44 44),(R (R u42 (R Z2178 u41 41) 42) u44 44)⟩,⟨(R u43 Z3005 43),(R (R Z7354 u16 16) u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u72 Z381 72),(R (R Z4396 u23 23) u87 87),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R Z1409 u92 92),(R (R Z5234 u23 23) u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6258 u16 16) u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3236 u64 64),(R Z7526 u92 92),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z602,(R Z4916 u78 78),Z602,Z602⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),Z5392,(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2616 113),Z6863,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3578,(R Z7787 u30 30),Z3578,Z3578⟩⟩,⟨⟨Z931,Z5019,Z931,Z931⟩,⟨Z1962,(R (R Z5549 u23 23) u87 87),Z1962,Z1962⟩,⟨Z2787,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2787,Z2787⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4174 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1267 29),(R Z5156 u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u107 Z2235 107),Z5781,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3067,(R Z7377 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z4460,(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨Z1426,Z5257,Z1426,Z1426⟩,⟨(R Z2486 u128 128),(R Z6582 u30 30),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3357,(R Z7599 u30 30),Z3357,Z3357⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4935,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5423 u23 23) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2672,(R Z6927 u16 16),Z2672,Z2672⟩,⟨Z3652,(R (R Z7826 u64 64) u128 128),Z3652,Z3652⟩⟩,⟨⟨Z989,Z5054,Z989,Z989⟩,⟨Z1989,(R (R Z5581 u23 23) u87 87),Z1989,Z1989⟩,⟨(R Z2838 u87 87),(R Z7250 u92 92),(R Z2838 u87 87),(R Z2838 u87 87)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4224,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1317,(R Z5187 u78 78),Z1317,Z1317⟩,⟨(R u45 Z2311 45),Z5837,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 Z3119 45),Z7408,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z480,Z4584,Z480,Z480⟩,⟨Z1556,Z5306,Z1556,Z1556⟩,⟨(R u113 Z2518 113),(R Z6764 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3454,(R Z7703 u30 30),Z3454,Z3454⟩⟩,⟨⟨Z773,Z4963,Z773,Z773⟩,⟨(R u36 Z1838 36),Z5481,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2718 113),(R (R Z6992 u30 30) u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3707⟩,⟨⟨(R u88 Z1028 88),(R Z5076 u78 78),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2044,Z5614,Z2044,Z2044⟩,⟨(R u88 Z2882 88),Z7288,(R u88 Z2882 88),(R u88 Z2882 88)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4084,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1125 88),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u72 Z2085 72),Z5665,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2976,(R Z7327 u16 16),Z2976,Z2976⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4314 u23 23) u87 87),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1357 u92 92),Z5218,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2333 45),(R Z6066 u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3202,(R Z7459 u30 30),Z3202,Z3202⟩⟩,⟨⟨(R u107 Z556 107),Z4716,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1604,Z5349,Z1604,Z1604⟩,⟨(R u113 Z2558 113),Z6803,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3517,(R (R (R Z7765 u64 64) u92 92) u128 128),Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4990,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1925 109),(R (R Z5524 u23 23) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2771,(R (R Z7169 u64 64) u128 128),Z2771,Z2771⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4128 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1240 88),(R Z5131 u78 78),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u43 Z2222 43),Z5763,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3018 43),(R (R Z7360 u16 16) u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),(R (R Z4404 u23 23) u87 87),(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨Z1414,Z5240,Z1414,Z1414⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6320,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3260 u128 128),(R Z7535 u30 30),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4920 u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z5396,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u36 Z2640 36),Z6906,(R u36 Z2640 36),(R u36 Z2640 36)⟩,⟨Z3589,(R Z7792 u30 30),Z3589,Z3589⟩⟩,⟨⟨Z944,Z5033,Z944,Z944⟩,⟨Z1967,(R (R Z5562 u23 23) u87 87),Z1967,Z1967⟩,⟨(R Z2810 u23 23),Z7200,(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3817⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4182 u78 78),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1296,(R Z5169 u78 78),Z1296,Z1296⟩,⟨(R u107 Z2239 107),Z5785,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z7384 u16 16),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z437 65),Z4494,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1430,Z5274,Z1430,Z1430⟩,⟨(R u113 Z2506 113),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3378,Z7608,Z3378,Z3378⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4942,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R Z1778 u100 100) u106 106),(R (R Z5428 u23 23) u87 87),(R (R Z1778 u100 100) u106 106),(R (R Z1778 u100 100) u106 106)⟩,⟨(R Z2678 u100 100),Z6935,(R Z2678 u100 100),(R Z2678 u100 100)⟩,⟨Z3658,Z7838,Z3658,Z3658⟩⟩,⟨⟨Z997,(R (R (R Z5059 u23 23) u78 78) u87 87),Z997,Z997⟩,⟨Z1993,(R (R Z5585 u23 23) u87 87),Z1993,Z1993⟩,⟨Z2846,(R Z7255 u92 92),Z2846,Z2846⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4240,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1327,(R Z5191 u78 78),Z1327,Z1327⟩,⟨(R u109 Z2315 109),Z5850,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3134 109),Z7415,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4631,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R (R Z1566 u78 78) u93 93),Z5310,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u49 Z2523 49),(R (R Z6769 u16 16) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3460,Z7728,Z3460,Z3460⟩⟩,⟨⟨(R u72 Z808 72),(R (R Z4969 u23 23) u87 87),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u36 Z1847 36),Z5499,(R u36 Z1847 36),(R u36 Z1847 36)⟩,⟨(R u113 Z2726 113),(R Z7004 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3713⟩,⟨⟨(R u29 Z1050 29),(R Z5083 u78 78),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2049,Z5628,Z2049,Z2049⟩,⟨(R u49 Z2908 49),(R Z7293 u16 16),(R u49 Z2908 49),(R u49 Z2908 49)⟩,(R Z4052 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32119 ok32119)
