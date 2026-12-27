import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s39172 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 17181868148) (lf 57349)) (node (lf 1351843) (lf 138546786828304) (lf 1351843) (lf 1351843)) (node (lf 8560262142083443769480) (lf 927851479636181032) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15503777959) (lf 1098966279136378888) (lf 15503777959) (lf 15503777959))) (node (node (lf 79791760605869320014209028) (lf 3482023) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 16040419495) (lf 918817891967795224) (lf 16040419495) (lf 16040419495)) (node (lf 44535388905489) (lf 9371810779537410097204) (lf 44535388905489) (lf 44535388905489)) (node (lf 8389566579) (lf 9395748876) (lf 8389566579) (lf 8389566579))) (node (node (lf 44531361882121) (lf 109964249595932) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416606375) (lf 138548666662936) (lf 12416606375) (lf 12416606375)) (node (lf 794713) (lf 9298167925027583557696) (lf 794713) (lf 794713)) (node (lf 1711436586065756252) (lf 1062942981286101034) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10330573011789929414664) (lf 918841539252813888) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140750441808032) (lf 1144037459110920220) (lf 140750441808032) (lf 140750441808032)) (node (lf 12986944728738600517712) (lf 134155385176180) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408145) (lf 1153022670817132582) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1335435) (lf 3293515) (lf 1335435) (lf 1335435)) (node (lf 10847144904496058220550) (lf 109955994976272) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 59928551661581) (lf 16912449576) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 101164197019656) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624254603) (lf 3473789) (lf 13624254603) (lf 13624254603)) (node (lf 1369129474381414416) (lf 810731499300388888) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1745107) (lf 9371900851529957670964) (lf 1745107) (lf 1745107)) (node (lf 134706483601589) (lf 1153012773601722382) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1220629) (lf 13087522846) (lf 1220629) (lf 1220629)) (node (lf 3825639465) (lf 116553870016540) (lf 3825639465) (lf 3825639465)) (node (lf 1007699) (lf 9372081006510169096264) (lf 1007699) (lf 1007699)) (node (lf 69827243663423) (lf 15570567272) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 7969822190145161576596) (lf 13423370312) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 125908377215173) (lf 10603560990) (lf 125908377215173) (lf 125908377215173)) (node (lf 942183) (lf 1004403883784994864) (lf 942183) (lf 942183)) (node (lf 3375389) (lf 101166881374256) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9463472261) (lf 3424599) (lf 9463472261) (lf 9463472261)) (node (lf 26940786647049) (lf 927843783054671888) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306960629901) (lf 1008911876090232876) (lf 130306960629901) (lf 130306960629901)) (node (lf 13429788191944845590604) (lf 1152999579327774732) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 80999653353768227677749252) (lf 109964249595920) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8929061900174174208146) (lf 7084360455804573614104) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9003002017000365523092) (lf 8265060181606887161914) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023667) (lf 1153011674492731412) (lf 2023667) (lf 2023667))) (node (node (lf 99516071190675) (lf 1597484) (lf 99516071190675) (lf 99516071190675)) (node (lf 11585104749883086422042) (lf 927840484519739420) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1728667) (lf 139651802185806) (lf 1728667) (lf 1728667)) (node (lf 141304224555201) (lf 8560036937906308562980) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 837756402512576650) (lf 1135030259721961507) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13490512007) (lf 9298023791147809767454) (lf 13490512007) (lf 13490512007)) (node (lf 1990819) (lf 122607895035960) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 1153022671622438962) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134560903) (lf 3309923) (lf 10134560903) (lf 10134560903)) (node (lf 26941055131661) (lf 1144024264971190288) (lf 26941055131661) (lf 26941055131661)) (node (lf 131405666967695) (lf 16912449580) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773485263) (lf 6789140486433576091660) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9961593089371192508422) (lf 864780748853870616) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 101716973740197) (lf 105563317338136) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728711) (lf 7822320312737077985344) (lf 1728711) (lf 1728711)) (node (lf 8389615723) (lf 1153055654958497812) (lf 8389615723) (lf 8389615723))) (node (node (lf 1677910023) (lf 12080021539) (lf 1677910023) (lf 1677910023)) (node (lf 1432213954964701214) (lf 1008911876090232860) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 15101305045) (lf 140752454746120) (lf 15101305045) (lf 15101305045)) (node (lf 3326211) (lf 11006361636) (lf 3326211) (lf 3326211))) (node (node (lf 999887088878043278) (lf 918817891967762448) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 114912455614661) (lf 9372080983420424912926) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443613413) (lf 6493884492663606050824) (lf 16443613413) (lf 16443613413)) (node (lf 3227955) (lf 16375513150) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 155655) (lf 3506497) (lf 155655) (lf 155655)) (node (lf 29140078370853) (lf 837756396002066448) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291179273090748661770) (lf 13690830888) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047274537) (lf 90169080578056) (lf 7047274537) (lf 7047274537))) (node (node (lf 900803497552822404) (lf 3408249) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1071953479747289230) (lf 1134990677302804504) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 114912858317001) (lf 9298059832039456702516) (lf 114912858317001) (lf 114912858317001)) (node (lf 64329148440629) (lf 129751768203276) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10035389073414974177288) (lf 116561319460892) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16577355943) (lf 86864371630108) (lf 16577355943) (lf 16577355943)) (node (lf 729113) (lf 9372081002112122585152) (lf 729113) (lf 729113)) (node (lf 141304224768237) (lf 936845490254381104) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 88520954929289) (lf 12885426211) (lf 88520954929289) (lf 88520954929289)) (node (lf 614467) (lf 837756396002148382) (lf 614467) (lf 614467)) (node (lf 141302345474209) (lf 1004403882979688484) (lf 141302345474209) (lf 141302345474209)) (node (lf 3522833) (lf 1153049059096592422) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503515783) (lf 360464) (lf 15503515783) (lf 15503515783)) (node (lf 100344827939107644646129676) (lf 864790088797028396) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726091) (lf 114358336749576) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476885643) (lf 3383707) (lf 11476885643) (lf 11476885643)) (node (lf 11289668610479358230546) (lf 954846689523728408) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1744981) (lf 138550545711156) (lf 1744981) (lf 1744981)) (node (lf 134705544077493) (lf 1153018271159943182) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 15944596496389) (lf 1597480) (lf 15944596496389) (lf 15944596496389)) (node (lf 4362543129) (lf 139646432772124) (lf 4362543129) (lf 4362543129)) (node (lf 1007643) (lf 9298113888429124780108) (lf 1007643) (lf 1007643)) (node (lf 141304358985975) (lf 134151156957246) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 1269787) (lf 1008918479804039244) (lf 1269787) (lf 1269787)) (node (lf 125907840311429) (lf 7822230222052832739358) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925349) (lf 122607358165040) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 1153022671488221232) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3539291) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 1144016568389681168) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707854109071898132620) (lf 13422362668) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590605) (lf 747685508469276684) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 81000834017453136196747268) (lf 1597456) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 64325255864371) (lf 9297969744653746339864) (lf 64325255864371) (lf 64325255864371)) (node (lf 680007) (lf 9298086856935755857978) (lf 680007) (lf 680007)) (node (lf 7986815033) (lf 96766955749396) (lf 7986815033) (lf 7986815033))) (node (node (lf 117108257235077) (lf 837768497676632116) (lf 117108257235077) (lf 117108257235077)) (node (lf 102816283967642) (lf 1144013269854748700) (lf 102816283967642) (lf 102816283967642)) (node (lf 9224371956932425629850) (lf 138552693194836) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1157564759124213952) (lf 8707628904894762926116) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1279072873654468620) (lf 16912449571) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8486430125394151096454) (lf 9298077834343338311710) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 140749837066296) (lf 7315726437) (lf 7315726437)) (node (lf 3260711) (lf 17181327410) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355835527) (lf 3228009) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964941) (lf 13825064976) (lf 59926403964941) (lf 59926403964941)) (node (lf 8191291231262545068174) (lf 7822257255745224917044) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718439) (lf 1153012773467504652) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671480967) (lf 1008913529116033048) (lf 10671480967) (lf 10671480967)) (node (lf 134702322573477) (lf 109961363914776) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023647) (lf 8265060184905422045248) (lf 2023647) (lf 2023647)) (node (lf 17114833147) (lf 11007164452) (lf 17114833147) (lf 17114833147))) (node (node (lf 10671562903) (lf 1135014320561684532) (lf 10671562903) (lf 10671562903)) (node (lf 1441187619047669808) (lf 954873077803057180) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980353237) (lf 9395920908) (lf 16980353237) (lf 16980353237)) (node (lf 3211529) (lf 130852890460196) (lf 3211529) (lf 3211529))) (node (node (lf 123705863954585) (lf 1134990677302771728) (lf 123705863954585) (lf 123705863954585)) (node (lf 128106595147913) (lf 1008905279020367912) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547813) (lf 720654014831771656) (lf 16443547813) (lf 16443547813)) (node (lf 3424565) (lf 129755526299716) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 1138821) (lf 1138821)) (node (lf 125906229436549) (lf 102258474024976) (lf 125906229436549) (lf 125906229436549)) (node (lf 15772278987) (lf 1135020364117164072) (lf 15772278987) (lf 15772278987)) (node (lf 15638249700) (lf 6789149491433807593480) (lf 15638249700) (lf 15638249700))) (node (node (lf 1138699) (lf 3506553) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 6641539518842936737816) (lf 1450033) (lf 1450033)) (node (lf 1008921229322191048) (lf 9298077846437966217268) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7852564565) (lf 1153029266142167052) (lf 7852564565) (lf 7852564565))) (node (node (lf 1204243) (lf 1597468) (lf 1204243) (lf 1204243)) (node (lf 1107986675349635222) (lf 954849988058529820) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 15101272265) (lf 8265096218100487585864) (lf 15101272265) (lf 15101272265)) (node (lf 141304224653533) (lf 11946688562) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 101715631349909) (lf 1135012670153392192) (lf 101715631349909) (lf 101715631349909)) (node (lf 1613893) (lf 10603528222) (lf 1613893) (lf 1613893)) (node (lf 141302345375905) (lf 1004410480049553444) (lf 141302345375905) (lf 141302345375905)) (node (lf 3277077) (lf 1153022671085568042) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483101701) (lf 3457359) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241189) (lf 900818886352863248) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871693) (lf 12080021548) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 1153049057083326472) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944059559947) (lf 3539327) (lf 15944059559947) (lf 15944059559947)) (node (lf 12550840499) (lf 1143997876691861528) (lf 12550840499) (lf 12550840499)) (node (lf 102762974726248130400632852) (lf 7822284280641524072506) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1103514964915290292) (lf 17181032462) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 46732801155093) (lf 105564055535660) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 113254932512796) (lf 12416622745) (lf 12416622745)) (node (lf 1810635) (lf 139651667968076) (lf 1810635) (lf 1810635)) (node (lf 9445881521099734106334) (lf 1099005863165591656) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 2080595987) (lf 13826023502) (lf 2080595987) (lf 2080595987)) (node (lf 8412670172895966150788) (lf 9371756724247253647390) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925351) (lf 1004417077924724784) (lf 1925351) (lf 1925351)) (node (lf 3440927) (lf 127555160834096) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999369) (lf 1008911876090232848) (lf 57728185999369) (lf 57728185999369)) (node (lf 61028331806735) (lf 954876376337989676) (lf 61028331806735) (lf 61028331806735)) (node (lf 138554371817676) (lf 882793497290637324) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 112159649513604) (lf 138551552344080) (lf 112159649513604) (lf 112159649513604)) (node (lf 31339638464533) (lf 7822257240352062128152) (lf 31339638464533) (lf 31339638464533)) (node (lf 581655) (lf 123157785346106) (lf 581655) (lf 581655)) (node (lf 1693418338862825528) (lf 1153022669609173012) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 954846693886673028) (lf 878307492533633076) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1126002723126591642) (lf 927843783054671900) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8389402717) (lf 139653010145376) (lf 8389402717) (lf 8389402717)) (node (lf 3187075) (lf 8560081973902582349860) (lf 3187075) (lf 3187075))) (node (node (lf 10551960965571011592206) (lf 17046986878) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 44535120437257) (lf 116558836432926) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693637) (lf 15839420524) (lf 7315693637) (lf 7315693637)) (node (lf 3195179) (lf 127555697705016) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40134925950983) (lf 3195245) (lf 40134925950983) (lf 40134925950983)) (node (lf 59926403915789) (lf 1135030259721961488) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 9371783757939645825076) (lf 1712209) (lf 1712209)) (node (lf 1990771) (lf 96766418878476) (lf 1990771) (lf 1990771))) (node (node (lf 927828394254614662) (lf 1135014318682636312) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134702591025301) (lf 9298077831044803428376) (lf 134702591025301) (lf 134702591025301)) (node (lf 2023575) (lf 8265069192104676802624) (lf 2023575) (lf 2023575)) (node (lf 17114816755) (lf 792724804620124198) (lf 17114816755) (lf 17114816755))) (node (node (lf 1237139) (lf 900827140340645946) (lf 1237139) (lf 1237139)) (node (lf 175926222979120) (lf 13690830876) (lf 175926222979120) (lf 175926222979120)) (node (lf 778319) (lf 14161182740) (lf 778319) (lf 778319)) (node (lf 3178765) (lf 1153049058962374692) (lf 3178765) (lf 3178765))) (node (node (lf 123156108132504) (lf 2953019408) (lf 123156108132504) (lf 123156108132504)) (node (lf 128107668971721) (lf 1008908577555300392) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449927719) (lf 9002677715489687502856) (lf 7449927719) (lf 7449927719)) (node (lf 3277113) (lf 130855843250256) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 1138823) (lf 1138823)) (node (lf 1026919682161262724) (lf 138546786926608) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 59928551710733) (lf 1135023662652096552) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638233288) (lf 6789194527430081380360) (lf 15638233288) (lf 15638233288))) (node (node (lf 5033287691) (lf 3375485) (lf 5033287691) (lf 5033287691)) (node (lf 35737416572945) (lf 8264852997332330070040) (lf 35737416572945) (lf 35737416572945)) (node (lf 123159329751240) (lf 9298086853637220974644) (lf 123159329751240) (lf 123159329751240)) (node (lf 68727329169461) (lf 792721504877281294) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10403094675) (lf 878307491057238046) (lf 10403094675) (lf 10403094675)) (node (lf 35737953542185) (lf 98959536488476) (lf 35737953542185) (lf 35737953542185)) (node (lf 761931) (lf 9298167929425630068808) (lf 761931) (lf 761931)) (node (lf 1153060609606910172) (lf 140749837697080) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 119309428072601) (lf 927851487487967304) (lf 119309428072601) (lf 119309428072601)) (node (lf 97926681115943859833552900) (lf 864777994169057310) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9445746397716005126304) (lf 1004399485067329574) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3424537) (lf 129753781469226) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174537) (lf 1135006070465789968) (lf 31338833174537) (lf 31338833174537)) (node (lf 121510062301325) (lf 12482723884) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 78074720927756) (lf 1941613) (lf 1941613))) (node (node (lf 24740957921293) (lf 13086588944) (lf 24740957921293) (lf 24740957921293)) (node (lf 133603213615283) (lf 918817891967926296) (lf 133603213615283) (lf 133603213615283)) (node (lf 9003002018649834406084) (lf 9371810782835944980538) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 974963) (lf 936836693356052500) (lf 974963) (lf 974963))) (node (node (lf 83417800140907063963435012) (lf 116561319460908) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1531963) (lf 837768490630152220) (lf 1531963) (lf 1531963)) (node (lf 2056415) (lf 9298113889528636407886) (lf 2056415) (lf 2056415)) (node (lf 1148555360443678942) (lf 6494001601647080685604) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10671579275) (lf 1135023667417153620) (lf 10671579275) (lf 10671579275)) (node (lf 6912860231) (lf 9297996769550045495326) (lf 6912860231) (lf 6912860231)) (node (lf 1990891) (lf 140752455073840) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 17181311024) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617319431) (lf 3539297) (lf 2617319431) (lf 2617319431)) (node (lf 12550758539) (lf 954873077803057168) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929465358) (lf 14227767340) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438324303) (lf 1098966279404814348) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1171471) (lf 107212584615960) (lf 1171471) (lf 1171471)) (node (lf 11363446580124630417428) (lf 9371783742546483036184) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1827033) (lf 139650460008506) (lf 1827033) (lf 1827033)) (node (lf 1693417238545760312) (lf 134150351650836) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 954862087250813060) (lf 954862087988478004) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 69823350956063) (lf 1135009369000722460) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820701) (lf 1004392885984198664) (lf 6241820701) (lf 6241820701)) (node (lf 3260675) (lf 101166076067876) (lf 3260675) (lf 3260675))) (node (node (lf 88521357615247) (lf 83565568262160) (lf 88521357615247) (lf 88521357615247)) (node (lf 99135164195684672269221896) (lf 9298167906335885885470) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906709733) (lf 2097363) (lf 15906709733) (lf 15906709733)) (node (lf 3178801) (lf 936849882932035640) (lf 3178801) (lf 3178801)))) (node (node (node (lf 40134926082057) (lf 3162479) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879637135) (lf 711652306021744664) (lf 11879637135) (lf 11879637135)) (node (lf 53331750412361) (lf 7822284277342989189172) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662515) (lf 1153018271025725452) (lf 16443662515) (lf 16443662515))) (node (node (lf 26939175854089) (lf 10939105308) (lf 26939175854089) (lf 26939175854089)) (node (lf 1098979476296319124) (lf 116558433779736) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 5973385289) (lf 116561118134336) (lf 5973385289) (lf 5973385289)) (node (lf 16846250171) (lf 1044926383753330726) (lf 16846250171) (lf 16846250171))) (node (node (lf 1253401) (lf 12483584058) (lf 1253401) (lf 1253401)) (node (lf 141300197630113) (lf 1008922871206674460) (lf 141300197630113) (lf 141300197630113)) (node (lf 1827023) (lf 1310803) (lf 1827023) (lf 1827023)) (node (lf 3326221) (lf 8560081975002093977638) (lf 3326221) (lf 3326221))) (node (node (lf 303139) (lf 112155286536208) (lf 303139) (lf 303139)) (node (lf 8560262142083443769540) (lf 918839882200645672) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257831) (lf 10738532360) (lf 15638257831) (lf 15638257831)) (node (lf 3211583) (lf 130857722298476) (lf 3211583) (lf 3211583)))))) (node (node (node (node (node (lf 90117) (lf 3408193) (lf 8560226106682844512324) (lf 90117)) (node (lf 1368227) (lf 139646432673808) (lf 1368227) (lf 1368227)) (node (lf 8560262142083443753096) (lf 954873077803057192) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9076870068535266164902) (lf 140748226887688) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110511187370119) (lf 3309941) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040419471) (lf 927825091356753944) (lf 16040419471) (lf 16040419471)) (node (lf 53331750395921) (lf 7600959377255090946100) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852679253) (lf 107761535320076) (lf 7852679253) (lf 7852679253))) (node (node (lf 44533509398541) (lf 112155286593564) (lf 44533509398541) (lf 44533509398541)) (node (lf 16577405107) (lf 139648178307096) (lf 16577405107) (lf 16577405107)) (node (lf 6510288921) (lf 9371954901322555981888) (lf 6510288921) (lf 6510288921)) (node (lf 1711436586065690716) (lf 801737501433020464) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10330573028832560988180) (lf 927847087293972544) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1153027619828400288) (lf 16912449564) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1585320401457348696) (lf 17181696160) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440913) (lf 114360350015526) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1597579) (lf 3342667) (lf 1597579) (lf 1597579)) (node (lf 10847144904496058220550) (lf 113254932512784) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100344827939109294114947140) (lf 17046683688) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7181262891) (lf 8560117987306438590472) (lf 7181262891) (lf 7181262891))) (node (node (lf 10403045515) (lf 3506557) (lf 10403045515) (lf 10403045515)) (node (lf 1369129474381381648) (lf 837753097467265048) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1728707) (lf 123157382692916) (lf 1728707) (lf 1728707)) (node (lf 139104664461525) (lf 6789194530728616263694) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15944596496403) (lf 107214866432040) (lf 15944596496403) (lf 15944596496403)) (node (lf 3825639449) (lf 123151745089564) (lf 3825639449) (lf 3825639449)) (node (lf 679963) (lf 113263388508236) (lf 679963) (lf 679963)) (node (lf 14093884496544902529118) (lf 15839002732) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7969822186296669536392) (lf 1135017070347386952) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 117111478853765) (lf 6862999530218191224862) (lf 117111478853765) (lf 117111478853765)) (node (lf 942187) (lf 11811840048) (lf 942187) (lf 942187)) (node (lf 3391773) (lf 7674674293757002055728) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128485) (lf 1008908577555300368) (lf 57727649128485) (lf 57727649128485)) (node (lf 8707854109071898132676) (lf 12885426220) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429720636300764741676) (lf 720657313635139596) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 81000833945388945089052676) (lf 112163272884240) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1482805) (lf 7822230218754297856024) (lf 1482805) (lf 1482805)) (node (lf 729159) (lf 112162668904506) (lf 729159) (lf 729159)) (node (lf 17114783975) (lf 1153012774004375572) (lf 17114783975) (lf 17114783975))) (node (node (lf 117108257235091) (lf 138551552344108) (lf 117108257235091) (lf 117108257235091)) (node (lf 94905178124557991190806554) (lf 1008905279020367900) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2056395) (lf 123159530176596) (lf 2056395) (lf 2056395)) (node (lf 141304291885280) (lf 1153012775078117412) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1279038238836817932) (lf 1135030259721961539) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15503843527) (lf 109961766567966) (lf 15503843527) (lf 15503843527)) (node (lf 1597603) (lf 1004410481391730744) (lf 1597603) (lf 1597603)) (node (lf 3162407) (lf 11945885746) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208302727) (lf 3342691) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416811) (lf 1008918473160097808) (lf 59926672416811) (lf 59926672416811)) (node (lf 131405532717199) (lf 17046683692) (lf 131405532717199) (lf 131405532717199)) (node (lf 17114718443) (lf 90169349013516) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671480971) (lf 878307490654584856) (lf 10671480971) (lf 10671480971)) (node (lf 101716973740181) (lf 9298023787849274884120) (lf 101716973740181) (lf 101716973740181)) (node (lf 2023635) (lf 109964048269376) (lf 2023635) (lf 2023635)) (node (lf 8389615675) (lf 747687708834709540) (lf 8389615675) (lf 8389615675))) (node (node (lf 2080563219) (lf 12080930868) (lf 2080563219) (lf 2080563219)) (node (lf 1581121) (lf 12885426204) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 1004392886252634124) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 114360215797796) (lf 3350935) (lf 3350935))) (node (node (lf 999887088878010510) (lf 954846689523597328) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 110514274869385) (lf 360488) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 76974940848136) (lf 15906676933) (lf 15906676933)) (node (lf 3277107) (lf 2097214) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 155659) (lf 3522881) (lf 155659) (lf 155659)) (node (lf 88255274378863047984037892) (lf 864777994168942608) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893214411) (lf 1135019264605519912) (lf 13893214411) (lf 13893214411)) (node (lf 7047028777) (lf 8560027915313891016712) (lf 7047028777) (lf 7047028777))) (node (node (lf 109960357789828) (lf 3424633) (lf 109960357789828) (lf 109960357789828)) (node (lf 130853696258190) (lf 1143997876691763224) (lf 130853696258190) (lf 130853696258190)) (node (lf 123709085573325) (lf 9371846808334429126708) (lf 123709085573325) (lf 123709085573325)) (node (lf 8389566565) (lf 130851279847436) (lf 8389566565) (lf 8389566565))) (node (node (lf 10035389090457605750796) (lf 123158389325852) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 101167016493206) (lf 810734797835190300) (lf 101167016493206) (lf 101167016493206)) (node (lf 15101272277) (lf 112163608428616) (lf 15101272277) (lf 15101272277)) (node (lf 139105067245805) (lf 1044931881311469616) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 101715631349911) (lf 12886237248) (lf 101715631349911) (lf 101715631349911)) (node (lf 1614019) (lf 900806791724859422) (lf 1614019) (lf 1614019)) (node (lf 141302345441489) (lf 14161313828) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178773) (lf 96768432144426) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1089541) (lf 3359055) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 139646432804880) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724082885) (lf 927840484519739436) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726059) (lf 127552476479496) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624500363) (lf 3408255) (lf 13624500363) (lf 13624500363)) (node (lf 11289920815357093109794) (lf 1008889885857480728) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 64327135043605) (lf 139650057355316) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513980628) (lf 101164599672846) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 29139004497941) (lf 138551552344104) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825541145) (lf 98959536521244) (lf 3825541145) (lf 3825541145)) (node (lf 104576584825608356753915930) (lf 123158993305676) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358985967) (lf 17181179966) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 2080612379) (lf 13691805772) (lf 2080612379) (lf 2080612379)) (node (lf 125908377182341) (lf 8264952079822667284510) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990885) (lf 950367285326413872) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 11811668016) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061833) (lf 900825483422728208) (lf 31339370061833) (lf 31339370061833)) (node (lf 8707854107422429315212) (lf 1144024264971190316) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413930598604) (lf 765699906978791436) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 81000834017453136398098436) (lf 138546786885648) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 29140480991253) (lf 9371756720948718764056) (lf 29140480991253) (lf 29140480991253)) (node (lf 679959) (lf 8265096210403906191418) (lf 679959) (lf 679959)) (node (lf 7852597305) (lf 97866467393556) (lf 7852597305) (lf 7852597305))) (node (node (lf 117110136316053) (lf 864790088797028387) (lf 117110136316053) (lf 117110136316053)) (node (lf 137451504287914) (lf 864793387331960860) (lf 137451504287914) (lf 137451504287914)) (node (lf 1810525) (lf 139652204838996) (lf 1810525) (lf 1810525)) (node (lf 141304291655872) (lf 6789194542823244169252) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 10478164980977407000588) (lf 16912769148) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1646665) (lf 113260301500446) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 14161576004) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 12348538936) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3309929) (lf 13356032135) (lf 13356032135)) (node (lf 26941055082509) (lf 1135020364117164048) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297806) (lf 8264979113515059462196) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911055) (lf 6494019602851450667020) (lf 16040911055) (lf 16040911055))) (node (node (lf 113810124955783) (lf 10939990040) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702322573461) (lf 9298059816646293913624) (lf 134702322573461) (lf 134702322573461)) (node (lf 1826967) (lf 112163071557696) (lf 1826967) (lf 1826967)) (node (lf 16980599027) (lf 1044925284241702948) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268893319) (lf 1144021519816441908) (lf 10268893319) (lf 10268893319)) (node (lf 175926223028280) (lf 13422362652) (lf 175926223028280) (lf 175926223028280)) (node (lf 16980353229) (lf 14161117196) (lf 16980353229) (lf 16980353229)) (node (lf 3227913) (lf 134151425392676) (lf 3227913) (lf 3227913))) (node (node (lf 123708011454623) (lf 1143997876691730448) (lf 123708011454623) (lf 123708011454623)) (node (lf 128107132035269) (lf 12080021544) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 6493893499862860808200) (lf 15369543845) (lf 15369543845)) (node (lf 3506485) (lf 17181474884) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 98967120789636) (lf 116553870016528) (lf 98967120789636) (lf 98967120789636)) (node (lf 13893197963) (lf 1144027563506122792) (lf 13893197963) (lf 13893197963)) (node (lf 128108541542600) (lf 91268592222216) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1006739467) (lf 3539321) (lf 1006739467) (lf 1006739467)) (node (lf 35737416605737) (lf 6862900447727854010392) (lf 35737416605737) (lf 35737416605737)) (node (lf 1008921229322191048) (lf 7822347327737772490804) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7852564533) (lf 1153035863212032012) (lf 7852564533) (lf 7852564533))) (node (node (lf 1543675923) (lf 138551552344092) (lf 1543675923) (lf 1543675923)) (node (lf 135252279607446) (lf 1008893184392282140) (lf 135252279607446) (lf 135252279607446)) (node (lf 15101272217) (lf 116561655005256) (lf 15101272217) (lf 15101272217)) (node (lf 9445872513900345131228) (lf 12349341752) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 101715094446217) (lf 1135014321366990912) (lf 101715094446217) (lf 101715094446217)) (node (lf 46734412161093) (lf 1134993975837786142) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005191888) (lf 1004417077119418404) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3293461) (lf 107763548586026) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630585349) (lf 3539279) (lf 4630585349) (lf 4630585349)) (node (lf 31339370061863) (lf 918833285130780688) (lf 31339370061863) (lf 31339370061863)) (node (lf 130306155323589) (lf 1144013269854748716) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846250155) (lf 720654015100207116) (lf 16846250155) (lf 16846250155))) (node (node (lf 24740957888523) (lf 139651063988259) (lf 24740957888523) (lf 24740957888523)) (node (lf 12148170899) (lf 810731499300421656) (lf 12148170899) (lf 12148170899)) (node (lf 102762974708232082422267924) (lf 8265006138411358617658) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9298262528114529304756) (lf 936826793187852302) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 29139004465157) (lf 107215269134380) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953526425) (lf 116553870049308) (lf 12953526425) (lf 12953526425)) (node (lf 2056413) (lf 9372081008709192351820) (lf 2056413) (lf 2056413)) (node (lf 1153061709118619870) (lf 140753058922600) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 2080595979) (lf 1008922877850550356) (lf 2080595979) (lf 2080595979)) (node (lf 1630279) (lf 7527109338470707314718) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 1044951123838697520) (lf 1990887) (lf 1990887)) (node (lf 3473695) (lf 129754184122416) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221798021) (lf 3473761) (lf 13221798021) (lf 13221798021)) (node (lf 10994736873683535806474) (lf 12885426192) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 61028197556239) (lf 13825065004) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135037413930598604) (lf 936836692819181580) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13691363466) (lf 139651063988240) (lf 13691363466) (lf 13691363466)) (node (lf 64325255864357) (lf 8264979098121896673304) (lf 64325255864357) (lf 64325255864357)) (node (lf 974871) (lf 9298167921729048674362) (lf 974871) (lf 974871)) (node (lf 1693418338862694456) (lf 9932619796) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 954862087250813074) (lf 918833290969448500) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1126002723126591642) (lf 954865381221548060) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510321693) (lf 9372081019704308629600) (lf 6510321693) (lf 6510321693)) (node (lf 3195139) (lf 8707655926492527198244) (lf 3195139) (lf 3195139))) (node (node (lf 10551960982613777399830) (lf 17047249022) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729259970569) (lf 9298113863140357341214) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693605) (lf 15839518828) (lf 7315693605) (lf 7315693605)) (node (lf 3244331) (lf 129754720993336) (lf 3244331) (lf 3244331)))) (node (node (node (lf 22541666230281) (lf 3244397) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879669927) (lf 16912449552) (lf 11879669927) (lf 11879669927)) (node (lf 44535523156041) (lf 7379562419573154644020) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852679219) (lf 792710504392294412) (lf 7852679219) (lf 7852679219))) (node (node (lf 9346855575561) (lf 1144021517937393688) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322458773) (lf 113259898847256) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002143725928598) (lf 113262583201856) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114816747) (lf 828753601639153702) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671546503) (lf 1008908582051905594) (lf 10671546503) (lf 10671546503)) (node (lf 106115288670369) (lf 1135019264605519900) (lf 106115288670369) (lf 106115288670369)) (node (lf 1040479) (lf 140751649538068) (lf 1040479) (lf 1040479)) (node (lf 3195149) (lf 6789194543922755797030) (lf 3195149) (lf 3195149))) (node (node (lf 1008911880453079192) (lf 98959536390160) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 119311039013001) (lf 12482723880) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040927463) (lf 738678308946083848) (lf 16040927463) (lf 16040927463)) (node (lf 3359035) (lf 17181573200) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3375433) (lf 1204359) (lf 1204359)) (node (lf 1026919682161262724) (lf 139646432772112) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 59928820162629) (lf 15033172008) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 96766150443016) (lf 7449976939) (lf 7449976939))) (node (node (lf 9597722763) (lf 3391869) (lf 9597722763) (lf 9597722763)) (node (lf 11215908654132547092496) (lf 86871619387416) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 123159329734856) (lf 8265096207105371308084) (lf 123159329734856) (lf 123159329734856)) (node (lf 112434676543674628493180980) (lf 10738581518) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12013707411) (lf 954849988058570782) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542169) (lf 102258474024988) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007709) (lf 9371954905720602493000) (lf 1007709) (lf 1007709)) (node (lf 1139548161054703836) (lf 1310782) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 119309428007049) (lf 954873085252239432) (lf 119309428007049) (lf 119309428007049)) (node (lf 117111747322053) (lf 918821190502809630) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 1004403883113906214) (lf 843877) (lf 843877)) (node (lf 3473689) (lf 134151828045866) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999399) (lf 1144013269854748688) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306155323533) (lf 1144016568389681196) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792478765) (lf 639588117061419020) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 42333143965709) (lf 107214463729680) (lf 42333143965709) (lf 42333143965709)) (node (lf 12550824083) (lf 1008889885857513496) (lf 12550824083) (lf 12550824083)) (node (lf 8117540287063797563540) (lf 8265042167208377647162) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1040503) (lf 1098966279941685268) (lf 1040503) (lf 1040503))) (node (node (lf 83418980732527781374738436) (lf 123156241842220) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638576115755) (lf 864790088797028380) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826971) (lf 123159127523406) (lf 1826971) (lf 1826971)) (node (lf 141304359002337) (lf 6789149506826970382372) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 12550660251) (lf 1144030866671910996) (lf 12550660251) (lf 12550660251)) (node (lf 6912794631) (lf 9371783745845017919518) (lf 6912794631) (lf 6912794631)) (node (lf 1925315) (lf 14161428530) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 1153049059767681072) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764803079) (lf 3162467) (lf 4764803079) (lf 4764803079)) (node (lf 15772115115) (lf 1008916274136809488) (lf 15772115115) (lf 15772115115)) (node (lf 100949364644900102929432590) (lf 1144030862041055276) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438291535) (lf 140748226920460) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 17043571204107) (lf 810737553325326360) (lf 17043571204107) (lf 17043571204107)) (node (lf 11363716797751741530148) (lf 7527136356769936703512) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1777863) (lf 9372080998813587701818) (lf 1777863) (lf 1777863)) (node (lf 2056315) (lf 17181081620) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 954870335466537012) (lf 1237015) (lf 1237015)) (node (lf 69823216705567) (lf 1144016568389681180) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369933) (lf 1004399483054063624) (lf 8389369933) (lf 8389369933)) (node (lf 3285391) (lf 7674674287159932289060) (lf 3285391) (lf 3285391))) (node (node (lf 88521357582479) (lf 83565836697616) (lf 88521357582479) (lf 88521357582479)) (node (lf 99135754527523827993837576) (lf 9371954882630858309662) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443580645) (lf 2097375) (lf 16443580645) (lf 16443580645)) (node (lf 3211569) (lf 140749836894264) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79791760605864921497911300) (lf 3244399) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040468647) (lf 83565568294936) (lf 16040468647) (lf 16040468647)) (node (lf 44535523123217) (lf 8265006135112823734324) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846315699) (lf 97865930522636) (lf 16846315699) (lf 16846315699))) (node (node (lf 44531361898505) (lf 107214463729692) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002839869819446395028) (lf 9298113859841822457880) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 729173) (lf 9298113881832055013440) (lf 729173) (lf 729173)) (node (lf 2072701) (lf 140748629737510) (lf 2072701) (lf 2072701))) (node (node (lf 31337759301641) (lf 13087752250) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115221553312) (lf 14227767324) (lf 106115221553312) (lf 106115221553312)) (node (lf 2089183) (lf 1728672) (lf 2089183) (lf 2089183)) (node (lf 3162383) (lf 1153018272770555942) (lf 3162383) (lf 3162383))) (node (node (lf 319523) (lf 113254932381712) (lf 319523) (lf 319523)) (node (lf 7969930299079227113608) (lf 954868679756480552) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911047) (lf 936836692550746120) (lf 16040911047) (lf 16040911047)) (node (lf 3244351) (lf 134156257230956) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 155653) (lf 3440961) (lf 1153051260938453072) (lf 155653)) (node (lf 1400995) (lf 86864103194640) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 1144024264971190312) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 6125057697579801018376) (lf 1908841) (lf 1908841))) (node (node (lf 110511187370117) (lf 3252619) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040386703) (lf 1008889885857382424) (lf 16040386703) (lf 16040386703)) (node (lf 53331750363153) (lf 8265042163909842763828) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852679221) (lf 114358605185036) (lf 7852679221) (lf 7852679221))) (node (node (lf 44533509398537) (lf 112163272884252) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416508055) (lf 9372080980121890029592) (lf 12416508055) (lf 12416508055)) (node (lf 729161) (lf 138551351017536) (lf 729161) (lf 729161)) (node (lf 1711436585663037532) (lf 828759099197292592) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10330573028832560988168) (lf 954870336271843392) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 565315) (lf 17046683676) (lf 565315) (lf 565315)) (node (lf 1585320401457348688) (lf 1004393987374891044) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3457297) (lf 17181229094) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335443) (lf 3375437) (lf 1335443) (lf 1335443)) (node (lf 1368199) (lf 116553870049296) (lf 1368199) (lf 1368199)) (node (lf 100344237589254090412032012) (lf 1144052852273938472) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 1153022668803866632) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 3539325) (lf 11476787339) (lf 11476787339)) (node (lf 1573041) (lf 900803493189976088) (lf 1573041) (lf 1573041)) (node (lf 1990867) (lf 9298167918430513791028) (lf 1990867) (lf 1990867)) (node (lf 139104664461493) (lf 96766553096206) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 46731190509587) (lf 107215269134376) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953443865) (lf 327708) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007691) (lf 9298086866831360507980) (lf 1007691) (lf 1007691)) (node (lf 14093884496544902398014) (lf 16375873652) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7969822190145161576584) (lf 927853686511222860) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 125908377247941) (lf 7379508364282998194206) (lf 125908377247941) (lf 125908377247941)) (node (lf 106994141370981130044981282) (lf 14161412144) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440925) (lf 8560118009296671146032) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074084997) (lf 3391835) (lf 11074084997) (lf 11074084997)) (node (lf 31338833158153) (lf 12482723856) (lf 31338833158153) (lf 31338833158153)) (node (lf 8117504253868195217548) (lf 1144019866924613676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13429788191944442740780) (lf 81373255860236) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 81000834017446539126980612) (lf 123158389325840) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638579237) (lf 8264952076524132401176) (lf 31339638579237) (lf 31339638579237)) (node (lf 974937) (lf 8265069188806141919290) (lf 974937) (lf 974937)) (node (lf 2089207) (lf 93468420816916) (lf 2089207) (lf 2089207))) (node (node (lf 117110136283283) (lf 139648916504620) (lf 117110136283283) (lf 117110136283283)) (node (lf 102816351084699) (lf 12080021532) (lf 102816351084699) (lf 102816351084699)) (node (lf 1663131) (lf 9298167936022699835476) (lf 1663131) (lf 1663131)) (node (lf 141304291885248) (lf 6494019616045590200356) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 10478164980977407000588) (lf 1135030264486920288) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13893165191) (lf 9298059819944828796958) (lf 13893165191) (lf 13893165191)) (node (lf 8929278100447367282850) (lf 1004417078461595704) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211559) (lf 129754318340146) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355786375) (lf 3178857) (lf 13355786375) (lf 13355786375)) (node (lf 24741897609229) (lf 13690830864) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532684431) (lf 7084387492795500675124) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943823) (lf 8707601870102859120652) (lf 16040943823) (lf 16040943823))) (node (node (lf 113810124955787) (lf 918841536568459288) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702591025331) (lf 7600959361861928157208) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728663) (lf 9298059838636526469184) (lf 1728663) (lf 1728663)) (node (lf 8523833451) (lf 792723705108496420) (lf 8523833451) (lf 8523833451))) (node (node (lf 2080563207) (lf 12080144436) (lf 2080563207) (lf 2080563207)) (node (lf 35738356228145) (lf 1144019866924613660) (lf 35738356228145) (lf 35738356228145)) (node (lf 16980386013) (lf 1004399483322499084) (lf 16980386013) (lf 16980386013)) (node (lf 3547567) (lf 127554355527716) (lf 3547567) (lf 3547567))) (node (node (lf 999886538786652302) (lf 1008889885857349648) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 128107132035271) (lf 837768490630152232) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676901) (lf 7674476113383164837896) (lf 15906676901) (lf 15906676901)) (node (lf 3309875) (lf 114362363281476) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 10603446288) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15772262603) (lf 1008919572671741992) (lf 15772262603) (lf 15772262603)) (node (lf 13282128667113555558440) (lf 1153011673687425032) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 109961364447366) (lf 3449251) (lf 109961364447366) (lf 109961364447366)) (node (lf 130853696225422) (lf 711652306692849688) (lf 130853696225422) (lf 130853696225422)) (node (lf 123709085573321) (lf 8265060178308352278580) (lf 123709085573321) (lf 123709085573321)) (node (lf 8389566549) (lf 134149814779916) (lf 8389566549) (lf 8389566549))) (node (node (lf 10035389090457605750792) (lf 286748) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 135252279705766) (lf 837756396002066460) (lf 135252279705766) (lf 135252279705766)) (node (lf 14564368585) (lf 113263120072776) (lf 14564368585) (lf 14564368585)) (node (lf 141304224719085) (lf 1062946279820984368) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 101715094462601) (lf 12885450816) (lf 101715094462601) (lf 101715094462601)) (node (lf 1630403) (lf 954849988058611742) (lf 1630403) (lf 1630403)) (node (lf 123709622460577) (lf 14966620196) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195157) (lf 8707655929791062081578) (lf 3195157) (lf 3195157)))) (node (node (node (lf 872488965) (lf 3408207) (lf 872488965) (lf 872488965)) (node (lf 31338833174565) (lf 837768490630152208) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306155323595) (lf 954862082686615596) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846282987) (lf 129751499767816) (lf 16846282987) (lf 16846282987))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11289920812058490978322) (lf 10200875032) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 102762974726248130400632900) (lf 9372080995515052818484) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135041812513980596) (lf 114358739402766) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 46731190542357) (lf 139651063988264) (lf 46731190542357) (lf 46731190542357)) (node (lf 11511056563710483300376) (lf 102258474057756) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1827037) (lf 9298167931624653324364) (lf 1827037) (lf 1827037)) (node (lf 141304358953199) (lf 1044949473497514064) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1946378251) (lf 1135019269370642508) (lf 1946378251) (lf 1946378251)) (node (lf 8412634141899923931268) (lf 98966650126366) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 1004410480854859824) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 107763951239216) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (node (lf 57728186064937) (lf 918839882200645648) (lf 57728186064937) (lf 57728186064937)) (node (lf 8707854109071898083468) (lf 13690830892) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 138554371817700) (lf 792721504743063564) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9463480452) (lf 138549404860432) (lf 9463480452) (lf 9463480452)) (node (lf 64324987412517) (lf 7084387477402337886232) (lf 64324987412517) (lf 64324987412517)) (node (lf 778263) (lf 116560715481146) (lf 778263) (lf 778263)) (node (lf 7852466233) (lf 101165002326036) (lf 7852466233) (lf 7852466233))) (node (node (lf 117110136283269) (lf 864790095440904244) (lf 117110136283269) (lf 117110136283269)) (node (lf 137451504287898) (lf 900822184887795740) (lf 137451504287898) (lf 137451504287898)) (node (lf 6510321749) (lf 9372081013107238862932) (lf 6510321749) (lf 6510321749)) (node (lf 141304157438144) (lf 96768029491236) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1279072873654419468) (lf 16913031292) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 57729259986953) (lf 9298086841542593069086) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258149) (lf 14161674320) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 107764488110136) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7305658333200028598407) (lf 3342697) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416805) (lf 14227767312) (lf 59926672416805) (lf 59926672416805)) (node (lf 8781650092566125265038) (lf 102266661453876) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718415) (lf 93467883945996) (lf 17114718415) (lf 17114718415))) (node (node (lf 13892706439) (lf 13087473688) (lf 13892706439) (lf 13892706439)) (node (lf 101716973625493) (lf 7600977376260437671960) (lf 101716973625493) (lf 101716973625493)) (node (lf 2023623) (lf 9298077853035035983936) (lf 2023623) (lf 2023623)) (node (lf 16980599019) (lf 1062939682751217700) (lf 16980599019) (lf 16980599019))) (node (node (lf 1253527) (lf 864793393975787578) (lf 1253527) (lf 1253527)) (node (lf 175926223028272) (lf 954875276826345500) (lf 175926223028272) (lf 175926223028272)) (node (lf 1135030266232471756) (lf 14966423564) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3293449) (lf 17181212708) (lf 3293449) (lf 3293449))) (node (node (lf 123708011454617) (lf 86863432089616) (lf 123708011454617) (lf 123708011454617)) (node (lf 114912455598217) (lf 1135006070465789992) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944167) (lf 78074452492296) (lf 7449944167) (lf 7449944167)) (node (lf 3522869) (lf 127557308317776) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 1335429) (lf 1335429)) (node (lf 125356406513826) (lf 123151745089552) (lf 125356406513826) (lf 125356406513826)) (node (lf 8634004080183119200394) (lf 1008922871206674472) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108541542600) (lf 8560036922513145774088) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 2885787659) (lf 3187075) (lf 2885787659) (lf 2885787659)) (node (lf 26941055115281) (lf 7084261376612771282968) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912791199944) (lf 8265069185507607035956) (lf 114912791199944) (lf 114912791199944)) (node (lf 7852433461) (lf 1153049057351761932) (lf 7852433461) (lf 7852433461))) (node (node (lf 3422724115) (lf 139651063988252) (lf 3422724115) (lf 3422724115)) (node (lf 135251876954262) (lf 10603446300) (lf 135251876954262) (lf 135251876954262)) (node (lf 14564270233) (lf 9298113886230101524552) (lf 14564270233) (lf 14564270233)) (node (lf 1153060609606975724) (lf 101165807681592) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 101715631349897) (lf 1144021520621748288) (lf 101715631349897) (lf 101715631349897)) (node (lf 97926681079912863791333380) (lf 810734797835304990) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8302034753247350751392) (lf 1044957720103157796) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3375385) (lf 114360618450986) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409392645) (lf 3244369) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 1008905279020367888) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724033677) (lf 918836583665713196) (lf 114912724033677) (lf 114912724033677)) (node (lf 15772246187) (lf 6493893502061884063756) (lf 15772246187) (lf 15772246187))) (node (node (lf 42333143932939) (lf 107212584452112) (lf 42333143932939) (lf 42333143932939)) (node (lf 16308936883) (lf 837753097467297816) (lf 16308936883) (lf 16308936883)) (node (lf 134704738771093) (lf 105565599039546) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041811574325428) (lf 10738630676) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 46731190509573) (lf 109964249595948) (lf 46731190509573) (lf 46731190509573)) (node (lf 106115288703129) (lf 360476) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810587) (lf 8265096221399022469198) (lf 1810587) (lf 1810587)) (node (lf 1153061709118554334) (lf 140753327358060) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 3959676955) (lf 14228414548) (lf 3959676955) (lf 3959676955)) (node (lf 5302198343) (lf 8264979101420431556638) (lf 5302198343) (lf 5302198343)) (node (lf 1892547) (lf 1044957720908464176) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 130853695766576) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90068884532266470469812234) (lf 1135012667535654928) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100949364644900102929465414) (lf 1144027563506122796) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 138554371768524) (lf 1044923083876270092) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 112159649513604) (lf 107212584484888) (lf 112159649513604) (lf 112159649513604)) (node (lf 64325255864341) (lf 102264782405656) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038938879508502) (lf 9371954898024021098554) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13872483031964266987576) (lf 114359142055956) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 7822230218758660702340) (lf 918841538447507508) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35738356244511) (lf 1008908577555300380) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820749) (lf 139654889193596) (lf 6241820749) (lf 6241820749)) (node (lf 3227907) (lf 1153018272636338212) (lf 3227907) (lf 3227907))) (node (node (lf 10551960982613777399822) (lf 1144052856904466556) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729796874249) (lf 9371900839435329765406) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564549) (lf 16376291444) (lf 7852564549) (lf 7852564549)) (node (lf 3309867) (lf 134152767569976) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40133852274697) (lf 3309933) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879669903) (lf 17046683664) (lf 11879669903) (lf 11879669903)) (node (lf 53331750412365) (lf 7527136372163099492404) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577896691) (lf 7674638245168773726220) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854093) (lf 107212987154460) (lf 26939175854093) (lf 26939175854093)) (node (lf 828761849185206420) (lf 9298086838244058185752) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1777753) (lf 9298086860234290741312) (lf 1777753) (lf 1777753)) (node (lf 17114816699) (lf 11141382182) (lf 17114816699) (lf 17114816699))) (node (node (lf 1302679) (lf 1008913531397734458) (lf 1302679) (lf 1302679)) (node (lf 141300197695665) (lf 13825064988) (lf 141300197695665) (lf 141300197695665)) (node (lf 778271) (lf 122606553661476) (lf 778271) (lf 778271)) (node (lf 3244301) (lf 96768163708966) (lf 3244301) (lf 3244301))) (node (node (lf 123158188531870) (lf 102258473926672) (lf 123158188531870) (lf 123158188531870)) (node (lf 128107132035209) (lf 1135009369000722472) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577798375) (lf 792721504474628104) (lf 16577798375) (lf 16577798375)) (node (lf 3391803) (lf 129757942218856) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597575) (lf 3424585) (lf 1597575) (lf 1597575)) (node (lf 1324080283297005574) (lf 98959536521232) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 44535388872717) (lf 1135030259721961512) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742795) (lf 8560081958509419560968) (lf 7315742795) (lf 7315742795))) (node (node (lf 10403029131) (lf 3416479) (lf 10403029131) (lf 10403029131)) (node (lf 1369129474381414440) (lf 9297870665461944008728) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 696403) (lf 116560312827956) (lf 696403) (lf 696403)) (node (lf 139104664576213) (lf 140748226936846) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013756563) (lf 954849988058832926) (lf 12013756563) (lf 12013756563)) (node (lf 4362543157) (lf 109955994943516) (lf 4362543157) (lf 4362543157)) (node (lf 761883) (lf 138551887888456) (lf 761883) (lf 761883)) (node (lf 1153060609204256988) (lf 13154648132) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 6789122479188201341064) (lf 1008916280780783688) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 125907840344261) (lf 954849988058644510) (lf 125907840344261) (lf 125907840344261)) (node (lf 942181) (lf 14161362986) (lf 942181) (lf 942181)) (node (lf 3490073) (lf 17181261866) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3490133) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241161) (lf 864793387331960848) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306960629957) (lf 900825483422728236) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792429613) (lf 7674485122781442850828) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 42334217707533) (lf 105564055535632) (lf 42334217707533) (lf 42334217707533)) (node (lf 16308986035) (lf 10200907800) (lf 16308986035) (lf 16308986035)) (node (lf 9003002018649834406036) (lf 109963645616186) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974951) (lf 140748226986004) (lf 974951) (lf 974951))) (node (node (lf 83418980840614172431630340) (lf 123158389325868) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11585104751532957909018) (lf 900818886352863260) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1728715) (lf 9298167932724164952142) (lf 1728715) (lf 1728715)) (node (lf 141304359002305) (lf 91270471270436) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 12550627475) (lf 15033720928) (lf 12550627475) (lf 12550627475)) (node (lf 13893181639) (lf 7822284265248361283614) (lf 13893181639) (lf 13893181639)) (node (lf 1925283) (lf 14161477688) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 101167015591986) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617368583) (lf 3195235) (lf 2617368583) (lf 2617368583)) (node (lf 1053944578863022218) (lf 13422362640) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100949364644899552838074382) (lf 15033172012) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1648386740300103782) (lf 6272631652368769122316) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 17043571204103) (lf 878300893584719896) (lf 17043571204103) (lf 17043571204103)) (node (lf 11363716797751741530132) (lf 7600923333064909127704) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 2023641) (lf 7527172407557188288576) (lf 2023641) (lf 2023641)) (node (lf 8523849851) (lf 1153035863748902932) (lf 8523849851) (lf 8523849851))) (node (node (lf 1677910035) (lf 1008905279020367907) (lf 1677910035) (lf 1677910035)) (node (lf 1432179870104240158) (lf 918839882200645660) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 6241755165) (lf 1004403881100640264) (lf 6241755165) (lf 6241755165)) (node (lf 3293443) (lf 8560118002699601379364) (lf 3293443) (lf 3293443))) (node (node (lf 8191075032088930599054) (lf 810731499300257808) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135754527527676485877768) (lf 138549069316126) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241477) (lf 5239505895649074839560) (lf 15638241477) (lf 15638241477)) (node (lf 3309873) (lf 1153049060304551992) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79791760605869319544422404) (lf 3285391) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040468623) (lf 810731499300290584) (lf 16040468623) (lf 16040468623)) (node (lf 53331750412305) (lf 105565196386356) (lf 53331750412305) (lf 53331750412305)) (node (lf 9224480056519836713138) (lf 101164465455116) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44533509398543) (lf 107214866432028) (lf 44533509398543) (lf 44533509398543)) (node (lf 1098977826827436180) (lf 9371900836136794882072) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973385241) (lf 9371900858127027437632) (lf 5973385241) (lf 5973385241)) (node (lf 68727732084845) (lf 792727003643379754) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 31337759285257) (lf 900825489529700416) (lf 31337759285257) (lf 31337759285257)) (node (lf 140750441873584) (lf 15033171996) (lf 140750441873584) (lf 140750441873584)) (node (lf 1826975) (lf 1826976) (lf 1826975) (lf 1826975)) (node (lf 3293455) (lf 7674674288259443916838) (lf 3293455) (lf 3293455))) (node (node (lf 352291) (lf 123151744991248) (lf 352291) (lf 352291)) (node (lf 8560226109437932765320) (lf 12885426216) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 1044923083607834632) (lf 16040911015) (lf 16040911015)) (node (lf 3326271) (lf 17181802604) (lf 3326271) (lf 3326271)))))) (node (node (node (node (node (lf 90119) (lf 3473729) (lf 1153055658985029712) (lf 90119)) (node (lf 1466531) (lf 810734797835190288) (lf 1466531) (lf 1466531)) (node (lf 5302231115) (lf 1008918473160097832) (lf 5302231115) (lf 5302231115)) (node (lf 7047274569) (lf 6493992579054663139336) (lf 7047274569) (lf 7047274569))) (node (node (lf 83572078723204) (lf 3375481) (lf 83572078723204) (lf 83572078723204)) (node (lf 130853696258214) (lf 10200776728) (lf 130853696258214) (lf 130853696258214)) (node (lf 12396576851988690042896) (lf 109963242962996) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 68727329415253) (lf 127552744914956) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10035244958226898321416) (lf 116559171977244) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 16577405095) (lf 86864103194652) (lf 16577405095) (lf 16577405095)) (node (lf 5973286937) (lf 139650862661696) (lf 5973286937) (lf 5973286937)) (node (lf 141304224768245) (lf 11812470832) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 10330573028832560971784) (lf 1008913531800387648) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 581699) (lf 1144052852273938460) (lf 581699) (lf 581699)) (node (lf 1585320401457315920) (lf 1004399484933111844) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490065) (lf 1153029267886997542) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597587) (lf 3391821) (lf 1597587) (lf 1597587)) (node (lf 1892519) (lf 123151745122320) (lf 1892519) (lf 1892519)) (node (lf 100344827939109294114947084) (lf 837768490630152236) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846266603) (lf 107761266884616) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624270987) (lf 3359103) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 918817891967893528) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 9371954894725486215220) (lf 1728659) (lf 1728659)) (node (lf 139104664330421) (lf 7674638246268285353998) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46732801122323) (lf 116561319460904) (lf 46732801122323) (lf 46732801122323)) (node (lf 4362543145) (lf 138546786926620) (lf 4362543145) (lf 4362543145)) (node (lf 614427) (lf 116561923440716) (lf 614427) (lf 614427)) (node (lf 14093884494345342271550) (lf 2097312) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 7969822190145161560200) (lf 954875284275494988) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 117111747289221) (lf 7527082316872943042590) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 14966718512) (lf 1892581) (lf 1892581)) (node (lf 3473693) (lf 8781478938181588418608) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999397) (lf 1135009369000722448) (lf 57728185999397) (lf 57728185999397)) (node (lf 8707800064226900869260) (lf 1008916274136809516) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127639757) (lf 7674512144379207122956) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 81000834017453136398098442) (lf 1335312) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 31339638579221) (lf 98966247473176) (lf 31339638579221) (lf 31339638579221)) (node (lf 729111) (lf 113262180548666) (lf 729111) (lf 729111)) (node (lf 2023655) (lf 6789194534027151147028) (lf 2023655) (lf 2023655))) (node (node (lf 99516071190661) (lf 139651063988268) (lf 99516071190661) (lf 99516071190661)) (node (lf 138001260109995) (lf 1135006070465789980) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056347) (lf 9371954912317672259668) (lf 2056347) (lf 2056347)) (node (lf 1157564759124213952) (lf 93469494558756) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1279072873654468628) (lf 1144037463741677664) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 15503777927) (lf 112160789856286) (lf 15503777927) (lf 15503777927)) (node (lf 1876069) (lf 1044957721445335096) (lf 1876069) (lf 1876069)) (node (lf 3227943) (lf 134152364916786) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208351879) (lf 3211625) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964965) (lf 1135019264605519888) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125297862) (lf 7600896326860307644468) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773452495) (lf 91268860657676) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 13892706443) (lf 954870333587488792) (lf 13892706443) (lf 13892706443)) (node (lf 99517816152213) (lf 7822320290746845429784) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827015) (lf 7600977398250670227520) (lf 1827015) (lf 1827015)) (node (lf 8523833403) (lf 828752502127525924) (lf 8523833403) (lf 8523833403))) (node (node (lf 10268893331) (lf 13087703092) (lf 10268893331) (lf 10268893331)) (node (lf 1441187619047669808) (lf 918844280247222300) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 14832804045) (lf 1004403881369075724) (lf 14832804045) (lf 14832804045)) (node (lf 3178761) (lf 129753378816036) (lf 3178761) (lf 3178761))) (node (node (lf 106113677910169) (lf 10200743952) (lf 106113677910169) (lf 106113677910169)) (node (lf 114912455614601) (lf 954862082686615592) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547845) (lf 1152998479547695112) (lf 16443547845) (lf 16443547845)) (node (lf 3391797) (lf 127556503011396) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 1106053) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 98959536488464) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13758980235) (lf 13825065000) (lf 13758980235) (lf 13758980235)) (node (lf 128108541542600) (lf 6494001586253917896712) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 109961364447364) (lf 3473785) (lf 109961364447364) (lf 109961364447364)) (node (lf 130853293572238) (lf 711652306961285144) (lf 130853293572238) (lf 130853293572238)) (node (lf 123709085556937) (lf 112162266251316) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389566517) (lf 17181016076) (lf 8389566517) (lf 8389566517))) (node (node (lf 10035389090457605734408) (lf 1335324) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 135252279705750) (lf 927828389891653660) (lf 135252279705750) (lf 135252279705750)) (node (lf 14564368537) (lf 9371873840927309676616) (lf 14564368537) (lf 14564368537)) (node (lf 141304224719069) (lf 140749300826160) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88520954912905) (lf 13087801408) (lf 88520954912905) (lf 88520954912905)) (node (lf 1663171) (lf 1008893184392364062) (lf 1663171) (lf 1663171)) (node (lf 141302345441441) (lf 122606552858660) (lf 141302345441441) (lf 141302345441441)) (node (lf 3227925) (lf 101166478721066) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409359877) (lf 3440975) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 864790088797028368) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871749) (lf 1008905279020367916) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 17180983304) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 11289920815357025861650) (lf 1134990677302902808) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 102762089264516544363790356) (lf 7527136375461634375738) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1135041812513849524) (lf 134149948997646) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 46730922074117) (lf 107214463729708) (lf 46730922074117) (lf 46730922074117)) (node (lf 12953526453) (lf 112155286667292) (lf 12953526453) (lf 12953526453)) (node (lf 1810643) (lf 138552156323916) (lf 1810643) (lf 1810643)) (node (lf 140204578889967) (lf 1098992669026058320) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 3959660571) (lf 1144026468625399884) (lf 3959660571) (lf 3959660571)) (node (lf 8412670170696942895236) (lf 9297969747952281223198) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876131) (lf 950373882396278832) (lf 1876131) (lf 1876131)) (node (lf 3408159) (lf 114361021104176) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128457) (lf 927847081589604368) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695823) (lf 1144026463994478636) (lf 1695823) (lf 1695823)) (node (lf 130307833233612) (lf 10738565132) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 112159649513604) (lf 138546787147792) (lf 112159649513604) (lf 112159649513604)) (node (lf 64324987412501) (lf 7600896311467144855576) (lf 64324987412501) (lf 64324987412501)) (node (lf 974919) (lf 9298113878533520130106) (lf 974919) (lf 974919)) (node (lf 1693418338862825560) (lf 9002839851673342902292) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 810731505810817156) (lf 864790088998453300) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 137451504222362) (lf 918836583665713180) (lf 137451504222362) (lf 137451504222362)) (node (lf 6510321741) (lf 138553498501216) (lf 6510321741) (lf 6510321741)) (node (lf 3162371) (lf 7674638258362913259556) (lf 3162371) (lf 3162371))) (node (node (lf 1302559) (lf 17046683683) (lf 1302559) (lf 1302559)) (node (lf 57729796874309) (lf 8265096195010743402526) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852630117) (lf 15570985064) (lf 7852630117) (lf 7852630117)) (node (lf 3162411) (lf 114361557975096) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3178861) (lf 1122313) (lf 1122313)) (node (lf 59926672416781) (lf 15033171984) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092016033906830) (lf 9297996781644673400884) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144045712696983758) (lf 8707628891700623392780) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 13892837519) (lf 1134996726496591896) (lf 13892837519) (lf 13892837519)) (node (lf 134702591025317) (lf 112160387203096) (lf 134702591025317) (lf 134702591025317)) (node (lf 1630359) (lf 7822347334334842257472) (lf 1630359) (lf 1630359)) (node (lf 16980598971) (lf 140748495519780) (lf 16980598971) (lf 16980598971))) (node (node (lf 10671546515) (lf 878307492936286266) (lf 10671546515) (lf 10671546515)) (node (lf 1441187619047669808) (lf 1008918473160097820) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 794719) (lf 14161133582) (lf 794719) (lf 794719)) (node (lf 3326217) (lf 1153035864822644772) (lf 3326217) (lf 3326217))) (node (node (lf 105563922088088) (lf 2684583952) (lf 105563922088088) (lf 105563922088088)) (node (lf 128106595131529) (lf 1144013269854748712) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274535) (lf 81372987424776) (lf 7047274535) (lf 7047274535)) (node (lf 3211577) (lf 129756331606096) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1597573) (lf 1597573)) (node (lf 125355399856260) (lf 327696) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679437) (lf 14227767336) (lf 1679437) (lf 1679437)) (node (lf 15638249672) (lf 1153012773199069192) (lf 15638249672) (lf 15638249672))) (node (node (lf 2885804043) (lf 3219847) (lf 2885804043) (lf 2885804043)) (node (lf 35737416605713) (lf 7822131139562495524888) (lf 35737416605713) (lf 35737416605713)) (node (lf 123159329751244) (lf 113261777895476) (lf 123159329751244) (lf 123159329751244)) (node (lf 68727329300565) (lf 1153051256375050252) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10134659219) (lf 86865915215902) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 1134993975837704220) (lf 1515577) (lf 1515577)) (node (lf 1008925627771322520) (lf 123158724870216) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 1153060609606975708) (lf 1044936279357980728) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 119307817394313) (lf 918844288233209928) (lf 119307817394313) (lf 119307817394313)) (node (lf 97926681115941660810297348) (lf 837756396002181150) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9445746397716005191840) (lf 140752454975524) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3408153) (lf 127554758180906) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128487) (lf 12080021520) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306960662733) (lf 1008908577555300396) (lf 130306960662733) (lf 130306960662733)) (node (lf 9224444023324234301610) (lf 6789041407241773760524) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 15944059559941) (lf 13086457872) (lf 15944059559941) (lf 15944059559941)) (node (lf 102816485367955) (lf 900803493190008856) (lf 102816485367955) (lf 102816485367955)) (node (lf 134704470204565) (lf 9298023806540972556346) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 87970862841876) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 112163272884268) (lf 46732801187861) (lf 46732801187861)) (node (lf 105565532881048) (lf 139646432804892) (lf 105565532881048) (lf 105565532881048)) (node (lf 1827019) (lf 116562057658446) (lf 1827019) (lf 1827019)) (node (lf 1153061708850118878) (lf 140753864228980) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 10671579283) (lf 14228676692) (lf 10671579283) (lf 10671579283)) (node (lf 6912811079) (lf 102265185058846) (lf 6912811079) (lf 6912811079)) (node (lf 1892515) (lf 140751649767472) (lf 1892515) (lf 1892515)) (node (lf 3522847) (lf 134152230699056) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1006706695) (lf 1006706695)) (node (lf 10994736881380117200906) (lf 1144019866924613648) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100948774286038799349235726) (lf 1008922871206674476) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 1062937482385784844) (lf 1957999) (lf 1957999))) (node (node (lf 13691363460) (lf 89620398571544) (lf 13691363460) (lf 13691363460)) (node (lf 64324987297813) (lf 9297996766251510611992) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777875) (lf 138550948364346) (lf 1777875) (lf 1777875)) (node (lf 1693418338057388088) (lf 129752305074196) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 954862087049461892) (lf 954862082686615587) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823350956091) (lf 12482723868) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389369941) (lf 122606285029384) (lf 8389369941) (lf 8389369941)) (node (lf 3252619) (lf 97867541135396) (lf 3252619) (lf 3252619))) (node (node (lf 10551960982613777367054) (lf 83564762955792) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 99135754527527676485877828) (lf 123155906297886) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6778560549) (lf 2097235) (lf 6778560549) (lf 6778560549)) (node (lf 3326251) (lf 17181376568) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40134926016521) (lf 3342701) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040468651) (lf 1144052852273938448) (lf 16040468651) (lf 16040468651)) (node (lf 44535523155985) (lf 7600923348458071916596) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846332147) (lf 8707655913298387664908) (lf 16846332147) (lf 16846332147))) (node (node (lf 44531361898509) (lf 13086556188) (lf 44531361898509) (lf 44531361898509)) (node (lf 1098979476296319140) (lf 8265096191712208519192) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510288981) (lf 8265096213702441074752) (lf 6510288981) (lf 6510288981)) (node (lf 16846315707) (lf 936839992696242214) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237127) (lf 12482723875) (lf 1237127) (lf 1237127)) (node (lf 141300197695649) (lf 1144027563506122780) (lf 141300197695649) (lf 141300197695649)) (node (lf 1843423) (lf 122607358967856) (lf 1843423) (lf 1843423)) (node (lf 3293453) (lf 7674638259462424887334) (lf 3293453) (lf 3293453))) (node (node (lf 123158188531864) (lf 105557411463184) (lf 123158188531864) (lf 123158188531864)) (node (lf 128107668906121) (lf 1144016568389681192) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257863) (lf 828750301493657608) (lf 15638257863) (lf 15638257863)) (node (lf 3522875) (lf 17181769832) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204363) (lf 3457353) (lf 1204363) (lf 1204363)) (node (lf 1324114368224616482) (lf 102258474057744) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 59928820162573) (lf 1144037459110920232) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742763) (lf 1153018270757289992) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476770955) (lf 3441021) (lf 11476770955) (lf 11476770955)) (node (lf 1369121227708629008) (lf 9371657641756916432920) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 680003) (lf 9298113875234985246772) (lf 680003) (lf 680003)) (node (lf 139104664576181) (lf 90169483231246) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7748434236364146507923) (lf 10940039198) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638497305) (lf 112155286634524) (lf 31339638497305) (lf 31339638497305)) (node (lf 680011) (lf 139651399532616) (lf 680011) (lf 680011)) (node (lf 2089087) (lf 13959954512) (lf 2089087) (lf 2089087))) (node (node (lf 7969714099905612644488) (lf 13423108168) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 112713432342661) (lf 1008893184392396830) (lf 112713432342661) (lf 112713432342661)) (node (lf 876647) (lf 14966669354) (lf 876647) (lf 876647)) (node (lf 3522841) (lf 97868346441776) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630814725) (lf 3539285) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061861) (lf 918836583665713168) (lf 31339370061861) (lf 31339370061861)) (node (lf 130305886822541) (lf 954868679756480556) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792233005) (lf 8781289767206029213708) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42334217805837) (lf 107215269134352) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308920467) (lf 1143997876691894296) (lf 16308920467) (lf 16308920467)) (node (lf 9002984002601856041108) (lf 9298059835337991585850) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783987) (lf 90169885884436) (lf 17114783987) (lf 17114783987))) (node (node (lf 83418980840616371454885892) (lf 1335340) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11585104751532957843482) (lf 918833285130780700) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2056403) (lf 138552290541646) (lf 2056403) (lf 2056403)) (node (lf 141304358772929) (lf 7674593222366639472676) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 12550627467) (lf 15033983072) (lf 12550627467) (lf 12550627467)) (node (lf 15503794375) (lf 105563719991326) (lf 15503794375) (lf 15503794375)) (node (lf 1990851) (lf 14966784056) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 828760192132251698) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9597689991) (lf 3228003) (lf 9597689991) (lf 9597689991)) (node (lf 26941055131685) (lf 1135017065582231568) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405666967751) (lf 1144037459110920236) (lf 131405666967751) (lf 131405666967751)) (node (lf 1648378493627318350) (lf 6493992581253686394892) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 43432789811215) (lf 878304192119652376) (lf 43432789811215) (lf 43432789811215)) (node (lf 11363716797751741415444) (lf 7822284261949826400280) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1777815) (lf 7600959383852160712768) (lf 1777815) (lf 1777815)) (node (lf 8389615731) (lf 1153049057888632852) (lf 8389615731) (lf 8389615731))) (node (node (lf 2080579607) (lf 1008913530995081268) (lf 2080579607) (lf 2080579607)) (node (lf 1432213955031851066) (lf 927847081589604380) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 8389369885) (lf 14161084424) (lf 8389369885) (lf 8389369885)) (node (lf 3318163) (lf 1153022670682914852) (lf 3318163) (lf 3318163))) (node (node (lf 999887088878043286) (lf 837753097467133968) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 99135754527527676485861384) (lf 139648580960286) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241445) (lf 720652915320127496) (lf 15638241445) (lf 15638241445)) (node (lf 3162419) (lf 13959299134) (lf 3162419) (lf 3162419)))) (node (node (node (lf 79791760605869320014209030) (lf 3342703) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11476983951) (lf 837753097467166744) (lf 11476983951) (lf 11476983951)) (node (lf 53331750395977) (lf 9298023803242437673012) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 1153022669072302092) (lf 2007157) (lf 2007157))) (node (node (lf 26939175837705) (lf 107215269134364) (lf 26939175837705) (lf 26939175837705)) (node (lf 1098979476296204436) (lf 123155503644696) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510288969) (lf 123158187999296) (lf 6510288969) (lf 6510288969)) (node (lf 1711436586065756268) (lf 11409817642) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10330428896601853558792) (lf 900827140743299136) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 140750441873568) (lf 1135030259721961500) (lf 140750441873568) (lf 140750441873568)) (node (lf 1843297) (lf 134154579869812) (lf 1843297) (lf 1843297)) (node (lf 3375377) (lf 8560118003799113007142) (lf 3375377) (lf 3375377))) (node (node (lf 417827) (lf 229392) (lf 417827) (lf 417827)) (node (lf 8560262138234951729288) (lf 1135012667535654952) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781927) (lf 1062937482117349384) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 17181818990) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p39172 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x151c38b51978aa6140c89a8183232b21448c9c88d0f3146462b2918f8dde1c5a87dd0fb03a543de87b88a6a02715f4809518d8afa43a28c5c57b03be151c3995151a2a21eb28c4c6f30de217128c3c049029e007c06a5185894a1bc433e51838af61bd439c51818942159c25e517f894212f28bec39b097145ee2ec864ca2f3128425c517790ae21528bac62521ad45ce0d781c6a2e3060c8b7c1c722db44043cb50ef8356057c87781d2a047408c0c1408f82e60f04279408d811a003c047516b8af61cca8b4c5650e2d459e3d69165915220041b651638be617643095161898e160a8afcfc91eda3b6c16281911fad457633186690b89456e1408348a2b304b4886c49d22191ace2ed86b2a2af0ac41a451558dc61c028a9c2b10699452e2b9914aa2a322a4426510f8ae6443a8a7c57d229b05d40ef514b8b062134454910f8f5a229c88751118abe44428a4c8570f52071a88ac4fd093a44528a3c36b228b215442b8808a28721348a0c8a9114d44fe158830ea27b03cc0e2511f826e447a89cc57d227144ee12d85c4a27305d4809511186b2444289bc227062944d62818582a2671c9445388a9226320041b5512f877a1002896c89d113544ae2ba8355036a074a894c89f107612c2893c83d10ae228c3805125817601d46ef51238e02448681f90109077223441d511f8ab2447624e84f70962446e8269010a23315cc36e90f10e4a445e44d889d115544562588183222720e444e8796a22315cc36e90f1113622743d788ab221f074c2698724a21b12c441d888d0f4a071a885c7010b0640fe81f889aa21305b40d051078a521c02882c67f0e011ed642b87b4a20741040e35101913a1e8a87fc6d321fb215442b8890a1f70dac87cc7ad21ef22a440050f582da43ce362830ea1e31b7438050ef838e43b63d690eb91521e82874c169202519562bb8654a1cf06e40ef420b807e082a872c567073612ea3e1c3290a120612300c07b0f8622543b345ff8c0217fc27950e38dea43863628732823b16e42de811d0581437e44890dd90ae1e7286dc7df0f7143662f384b70d69435e2ec864e800b07e41548005041d4356315809f04b9434e054854881af178438b40d381a6004406b50d18bb2433e2fc8610a193081c86450cd8bce1ab2865c621218d432608d82eb2101431e04b8252a18b158425e50c3870a10841cc48179096205a860d09d0f7142fe21884410a9142f61e08028a177025406450b9812603d406050b78bee184285ac50d09e542ce2ec8610a163176c3084869910a21a2857c6250c9942b60df81bd00511dce44b8772a15715ac38b50a98fa61d5c110474f8e9e003210fc1fb0be2087a853c1bd069942963e188950fb20a6a3a9c7530019428e2f2864ca143221443942a3a12a0a8a1d8c38b087e0ec284fc3850baa12ac1cc478f8f1e22143ba443d8a1a12f2217c43d085e1522441c78b0fbf22543ef47658eca1e7a3afc69b027e1c763af88828e2b1c54299871c90ef0e2c1d847cf8f9e21c23a8c61f03fa1d423e7c8970fb51d4604a84210ea1086e100821a8ea3190c43787510f9e094a3b1c76310ed427644a87c2a1370254210907704a9426610080530bd608623e3c5f30c211d5e3ab87c690c716943b1886288cb0e3403484650bf60f2284bc6270c52152214ec29d212b1f0c44a87d88453171401482290b8a00a436381770625424e3e287d1912e1f42848c11505511f8e315864c8eb71d6c3f1508fa1161dc2846c38b00a617ac1d643af8716014c2f583ae8f2704f43afc75f0f25422e44a87cea11318ac327400983fe0024156444d89be0c4a223c44d0a62111a843c8750eef212c3bb50858eea420e4428812a10319e4160507f8402014c2f58216a0fb21cc3dec8850f7941ee2e9803b041d41e631a80ab04b9086e2f486790582004c10d485f8eae217c2d250778c8641d63e7889510dd19562b0850b0b29194632885a90ca908860fe805d044141ce45487aca0e31774307506f8bc61c4a836c67905d21ac2835d06d20d629942398a68a0db297468584771a1941ae240847b1a45100e02c8402a0d330843468c16a0cf177c307506581561522831c6bb0dae41861b7888b111a201230cc6191785417e447905d9102207a30cc60b1721185e30c85a70c2d416e2bb84a10a1613ca705c2370456382a82cc5770916102c23450358af240d282bc09f019936b66d68dab09e5415637c86f70b89414e80d81e50c5f06e401444038bde088a1fec40309b60ff2316c62f0c5a1522828c5150345413e28a81a4a09b213c825c89d107141262ac84af208f0714822c83b111a1e92821c553038a1604820c7a3207f2274427503d880e109281dc41308dd133626984cd0e4940e62bc83bd0816122423450378aee123481ac3bd08d940ce1de8577091a11a2818c6f50e6940be2bb848f0ac6164a816c6ef0e3540ae2bd86c50dea1ce4814c283069d19ee37a867b0581409e7078e1904763872812c18520471eb44548794a04315d40da86e703aa407e39287b510ae22ba1a5c1af0679069e31a8548833b069c26f819c86930d2c2a38348a03b17b4310865ea03705bc0db81e4a033176c3075017863a0daa80ac6470c921712809c1bb03bd40462b784f70a9a160a807c1df036e053a806c54f09061092805c09d01421522804c1f90415) (ReplayFast.packedGroup 6 0x28a430580771f4a065470e4783a366043440e888d0f0549de1148c43097a2f8c1ac9251054a49dc81780d324a239e451480bb189949de5f1832720c649d63058c48a4e70ed41ee521f8aba487a886c559221949c610082f6a4df013c0a85269826e071a92ec2f724ba0be292cc137221912f625e8c5c92670d6435d83270aea057c28489332421467612787c28ebb0034425875c9de3154c0d58c3d8aea467241cc6a7187912f61148c430aea073c3778be30a020c9c8de885510a2215c44688910f3212f43a5857b0d8a1ce441c81f324b20ac48fb8349040a18c4334828104ee0c540ad9269157a061411e824f1de149a65f183270db219fc8c2871b12823c842ec85c4a4b32f8c1938c3124d22af290bc15f030520e637786c50af61ce42ba91bd109e227441c87a30a02154c0d58c47128224fc618925918b249bc3318669242d49be61881c724b2048462c91cf894215a48e7526d86b20daa934c15f0256060a25ecc430452073c5f1926f03e6498c2ba91bd10aa215c448884f113a1e8c19385010aa606ac938926d24d2128425e52718a6a15a49299268a4df08a46c190e31e560d6463144bd8a1e12f433f86d30d76318a934c575237a213c44e88390a02154c9348359204e30c2936c16d0dde0cc415887170cfe1b4c935c6b7061d49a6619925918b5499e0398184a4cb28ac05d8c4e897b15a40e381210979498e2bd90e2a4c3127409084b0a4bf213c44e87a3039149760278216a4b705b42795259893a04dc34a84b0a4af13bc0cf4ec7a2021e02620c88b111a3102114c2291d8e2e8241ec85710791e264068788a4ab1e54415c8a910553b1e6218be3064e310c0dd8be321d248a4929833701d228a414c82a517c62af46188073025638647638043010d494e3779152a4a30a645144ab780e601dc55b4187808203320bfc187098e05fa3cfc79f0ae211644068832a1d315dc0f490e8a49f14a428d81c6a49b060c925d1931009214e23e85530ade101c8e1877f0f0a22a4440882b10a6115c2618580a39b127427d81370d2a1564258517d894245f28e1c0bb08ee042a872c4a121c946ce305850500ee0ed423d83dca28b202c1b850278ade46f48a29016845308a491d8ba0988f0ac49234c45874212e2620c80506e110f625085690d4e10f261fc4fd238530f62508569236530a613f831291733de4128902684532f8c1148c4518be0c9c2b791bd10aa215c4048371053228aa114cbe304522e845f186bb0ae61bbc0dd834d069e081c914913905760ac445c81f6973309047ac48b9814a0c9c45c8299173224f461780e904ea36940148fa1032206540cc8ec91c3604dc03b8c57188e15a41d184ba97330a641938a25a37a215442b880906e122e651388b9143a14048de80e9242a21540148a2510ae052425085690a1e22448e684bc926722a440088870f2a0dbc36b824f030908a66208b99045224c60fb9138845306ec2be85530a0224c449986bb0ae61bbc0b4858310aa215c448834d21d20d3c0f280a5057a0aec1588c290642485436b86d3187e182c33f84a10ad2143c25e84b9187a15240c88149074218d41145249825a071a87dc57521f5491e19890f4a48b12848d952438da64826904889aa1f30d540af836b21f244aa920d12d100548fe2af812b235648f68b68182a47706ec91cd02b245148de373923586b6407e2b9901ea41f142490752338a12157c24e812d0d1a12c48efd1df0da544ce2b99132a4631b74913522f85020c2a8f9c49d025a47ca916d22b05f21a8435485c4a45705340a28028a45315f40ba81bb03c9489e34791d6a44b06bc8d5522389de13b418752218ad21c6a90fc0bb0389486e2bd921aa43b102c2a4521b8e9a438a90cc1430051485e351869d0b89485628090110d2a43fa909c33103ed46ee2b785510dba46ea908c7ad114e074c2948724a41f060c86f86d2a41b04dc2ac86952219482e2bb873f21c5482644e8888a40f0d24186c27306170c2c278830ca40b1ea442b88a2a4071b8c900c68f0e0146b68d686cea03f407c0e951c98d8a47228ffc6171e4147f60b691fb8a1e06828e4c57b0e7a47228fcc2b106fe0dec1a482730e861b1418651f78a6614d41a651f5893a47ce34684b0a3e3157c284868d22b147be35d8357226547b60e991eba1f20dba8b8c5090ab204b48b851e9a1ee0db28f3c121038d47962879180a29b14d4296914ca3c71d3479351e18ade440c8de51dfa09622228eec31d23b71a5436951d98d7644628ebc56f0a02154488547f5913a1fd28eac8890da5474e33191d18d7e1b0c2e251cf8a1e12f28e6c67f0da5202e406880a9063220441851cb825a1a3488a500da01a149c0e451c98dd21cca8e3c0750309471635385690e2d470e0968182a38302ec72b51bf8d1e1b4a8d0c4a10d4e46828dec5010aa6160a8ddc7252286160a8dcc741236946de39d91b58aca165a8d9c14b097944ee82a913aa36312942a4513b869a0d3c15e913aa35f17e430951ad899e0f728d5c12b038d46a603a8180a21f177c10a50eb838e43ac88751a7a1d6229a8d2c57d234a017c0f151a58afa453c87381b70051468e27f84850b0146862b484bca33f154c89a51619002202445488570f5a21548b081d2a18b1284862519da26a057c42c81d30f6f20343db519b9e263c941698ee8a333)) (q (ReplayFast.packedGroup 6 0x161e2b78586855f07fc15742ad83fe0ab2155c1ff05550aa60ff82a884a707f4129425583fa095212bc1fd04ad0e561c28394872f0e141cb4399870a0e62259c49d0965083e0fc820e88af15c422b44b1893a12c2256c49d095916162b785848e4b15cc39241d18aea07420ebc57503ad1c8e2b9872288bb15c422e445b8ae2116a22ac57108a911662b88458841b07e410647f7901a1fda3f6c80d0fd9210642b88408f0f215c3c347a990ae1ea23aac8850ea91dae442876a9087225c4214753912e1d4a408c89710211e3644b878c8f77225c3dd485b912e21c2414c88110511e16440878489ab223426a4827911a222a3f4c88d0fd1208644e88209047227441347e7913a1f9a3ffc8a910451fce45487f28ec31ffc3b0484b8ffe21fa424c7ff10d920663ff88188813212c204477d90961df23b6c84b0ed91fc643e87f08f2321f43c845a5912a16923a7c8950e9d211e44a88788ef722543bd45a590b61692422c8610b49210e42e85a48a5721242954841908e14aa411c8430a552086422852a89ab210426a4409904210223b0c823081100363b0800c8eb31d6400647558eaa003295fc6bb246b1b9c0da9234a57b17bc111c1fb0445074e2ba81d2a577140c2c0c56f0b0145f6286856722f94ae60b481de8e4f15cc3934c458ad23112873c57d21cd46de2bd91b6a37315dc8dc509f807a427a865c1fd219541b62f4906ca103081c84052a785d2086a818c57b206140ee2bc903a8cf7081c33d42198402086233ec4a50cf9047e253811e842b080410a42178402085a109c201042516662bb85988b2f15dc2cb45958aee16522c9c5770b25130625084c08977128425d44bf894212fa20ac38f08290eb61c583ac88d315e423443c9871a0f2212ec20504b911ae2bc846a88cf15e4233446d8af211b2237c57908dd1ce62bd87388e6315ec39847358af61cd2160c2070581078e2be81e283bb15f40ee41e18afa078239bc57b0e6d461628892a68d7f1afc8c250d5840a435283cc20520f140be288902ea03715f480d41e58afa079295bc3bf09e54ad60e8852708ad4ace00d8154a563010404352af8e1a111a956c5b30c21226e2a886dd0d76226a622c4a10d463112908c131242112e630584b8a55715e41de84f2a5530b5416b8f58903f1a6440f52a78aee158c2478594a143157c89a4813a142204a952c55f22e54a7e34c92a4903f12742af881ea33f20f445151358356071a894c6dd0abe1c02885c56f221521560b681a2903f1c0409b91288e6715ec37a87328f3315bc89a885510a2215c44688910f324a1a3cec56f233d12e625080790a120cac94f84d3099e06143cd879d1102215c40f889107b61b641c8867f097147ce284855f23e54a1e284832b00f2182c94350b787fa0fec2ed90b6a54b157c92c45838ade160a44dc50111354a8e37191d6a54345bc0bf529f89421424195860b253a1b5c268888f1122220442b881f0f3a0f6c0bf8391024212ea94ec509065601e4305818521be1b5a94dc1e903414a662b1848b0885468635d86dd0abe1a3c44d50f78d761b742af84fb0d1a226e3698889113a226c3804a2591121b3a3d1c331029647f2114c7a3144a310c1148be3064e30e487b8c5d0a22142c8d052898aea057c0e952798ab204b48b950f7a1ee28943d186e90af6317439d91b721c607ba3d1ca2521ee08a43d18be2a3432af462c92891891207655e812d18b11e8e2a9856f0dd215ec61c8abd234214048de84dd109e214444e888d0f4620748b9812d18b21ce4286866d1892314c03c860b08f249ca8d0c5530ade2af48de884f113a1e8c91291731862048409691a118b1289662192790a26289462e529790aa215c4049291864e0dc2887c201221d49e66218be3064e310c94890f7144a15ec5f18c5d0aca46dc39d81e90b262e8492882a5145211c41aa927906ce40bc2468807189a314c44080bb01be1e140854a2597c60c9c928856f14494a56090917ea1ef310c5f1832721ed4a4e09081a0a1ef310c94891ef18c50da687b8368a52308a461c528f8dda1bac2e2528d8a6a151c38d528b911a20728cad19502fd1eae40687aaa51301e42ac812d02fe45b48b94a2180f22882943d063030947be2b986e723dd229e4548573114e1c928dac57723691f8644287e0a50b154c3739283835e0d6c8a5d14b098e131480f478380ee1e0a940c6e921c315ec870527f8a021b9c1ad914a83bf15f40ef527d8dd2438a41cc50f1071438e2be90e09267042c1258108895f127425747ad8afa159428981e90b2d12f62418e9284531eb41148c43097a2f8c871873b1266318a93dc4b922fa0e843275277825649369268370a1c712f41148c430f5a49dc2bb90e318c549de5f1893392662af2932c12b0ab2484634a9114a3db01dc08747ad897a499439d87ad18c545962ba91eca0c7134c36b5037a202200a3d6c4bd0452310c2ba8be306b249443d684c7098a459490847ad97c606ac92883590aea0c9c35d906324f6182c4008a29189222a43d688a703aa1c9c06c80df0cae40dc6295265897a144c2bb85650b2e0a945f18c4324a208a40d5927724ca131c2ba8be306b2074c3d688a91002494493dc32706dd49de25e85130aee15942cb9277054a2f8c621925124cb49e481790e301a6499473c527997c60c9c92886171892) (q (ReplayFast.packedGroup 6 0x1a543478afa8fb71f443ed4e99835e157c0e44e339c6637a407f8e98a26b154c89a53db8aa64f6c43852cba5963162a03c12b204150163b18642a0eb187c2e7864320ea094aa01c1af03914b2e9658abca22f1b741ad92cd222e1c929f8c2b123ed4b2e62193f125962cd291bc6bb02be06ac91b52cb89fa04b40f5855914522e840d5815f106e19fc9658c610aca1d048c78c3928064d643d787b12202464c0e28181017601d4626902f1891500e51481eb17424b2c9fb8c60a7e34fc455e540191162ad2826d04d23994ffe195815980e605fa0a9c1590026054a9fec4b1107e1fb416e4a2180e628829f8cb35025a15646218c5d2022213c880904b239a30c40f893e527e14fee0779038a7f301cc95053f7a392318a9fac68d0da54fce2ac93db20214fc68b98c38a6031b74427912d240f1a34380513da25a1eba889c32f240d20de0af81ab09fa04b42ac9113096220dc41f90730f5644f40e852ff835e47c2965c15f03564bfc8f992cb01e64c029f7c12b064640829f6c0bb01620e5440c800ca7d7012c06653e9814a00a29f3c5d90e294f96197922905620c2c13f83488b4b169440753e38c56428a9f0c12d0ab24f629efd2a527bb41043ce53db909e440489a53d9a2061e729ebd1930301499e1959266a7ab018c95853d3871e15229e8c68d23ad4d863479360a79f17a435553cd895a0e4422253cb8a9a16029e4c66d0e6d4f1e27881e4a78b137c26e913ea78706ec929526f8562494c17c82f7023249ba9e0c5e5277f012c10c53bd8d761b4a903c2b1240e0df2422c845102e0e529ddc2b127731bd41a653b7a1ba06129dad08507294db606f936d08b14ece12d834ea763037c08453af81be07429d6d12d0aae1c029acc1b526b14eae1208fa88ccf20643e046618cce19842e253a9a2fe45e4389814903bb178c1d640e5837203940ee53a78356074a9d2c3c909e54e8e3579000a74304dc76d539f81760e4c728539d8dc61ffa9cdc7a120e620ac9b9d37303a14e661e280ed20b14e5e83981d487bf12ac1ef47f78b661ab219ec33d0fee229242ac51310a94e568208582a72719dc3565391813603329c7c8270da54e360b681a4a7170ef42335389909e4ba6880912d25d14e1e2928426a587209c94592c2a70b101c3ff538389ba13c40cf538189e206829bfc3b524fd4df62028456a5eb4bd4258537b83ca4de607180e90051187630e87fea35b01dc30591aca6ef0af433e537589b613bc0d148778bd621da9b9c4d108ad4dc623a927ea6df0e441ff536d8a4e07429b5c3bd092d4da6312864ea6cf0e4433f9178a6cb1cec93e536389da11ba9b0c3230da54d7e1c884248f3f057c06f879f03054d7606f887ea3bf477c258535b8cae1c8a9acc35b25114d5e02683aca6ab0f1c82d535382be037c0c09351a3264c5a9a7c4f103bd444e88984b0a69b155c0988699096143ce0ba90f2a62b141c33f84c107220f7c98a83d8a6971b1439c5349899e1b4a9a3c0d903c94d1641487a6a687017c044534181be430a99fc089267b006c0a7533b90621eca99cd28f0a91498633f9260a66f0c8c0c1933589a61b4a999c04901994cc68e6869523bd4cbe36082b50cf94cb62948724a65709641a751238a16448a994c8ab225a4b32992c50926494c9e36e855f0d1a449c8f9532586464682991c61b0b921834321885b10cd4c8636e86bb0e454c7e0dd81e4a63b010c044531b803e053a98cc66d08d54b960b892e4a62f1ec441790c2a62b13443658184a627006404453118dce4c3e35d8724a52b19fc94a44638c5a118c20a530d8766116a8ddc6bb23754c2e1da8456a613458404453078bc21932982c40d0a914c0e04d80d4a18f05dc8635301a5ee20da957d17d07364aba97fc55f025a411c8f952fd82be06ac0e852fba09a12b297cc5530b0606ac42692f7a0e60742876d0ed03a1450e8a18582a5eb412c4278582a5e7213c2c04841908222ba978c16f00514bbe35d92ed8dba1c92975c54508dd4ba69278700a5cf1a9c26052e58566047a971c5e707591ad620584668d5f1ad42d586aea3ab13f434685570962445482584d323a94b861da92df880e115a96ec52708ad4b6e2c0904d09614b660b7811ea5af130484682fea5ab1d7442252d38e764a02968c73b24c54b3e286917ea0c7464c413850920c630fa966c55f22a94b2e284812d23e6444e8898180a593027c06a52c3a5861b3a963c7dd05351e2e3a7878aa58b1ba48b552c3899e0f5a960c5090b0d4ad63748730a4ff101c22a527ba202220293bc55325754966158830a8847108c2928702a4a301441d651bd885a15228d2c7bf0eee032a8d1c3bd07f1465e0909180a2c3010c02384baa2b305dc03284f29dab04ac76a51238ac2164a88ec04f097d43be31c8702a18f05c401450c38ae24ad284dc4a124f5424618d9276a0f7174484d478388f61e0a829c55924b141260ba91a4a087154489150218ade465a807c57521dd382e2ac9158915315bc8b0489d8afa414a44bc49d209122562b79042911b15f4807488b836a49fa442c54d223922062af91aa8ea309a43a8487f86b6408243ec29324a121e62b791a28417175c10548718ade46f2047c57d011d21b60fd90c690c31744861485d846a382a42bc1ff2121100e11e8402901b07e483d41d58aea075210ec1fb0439) (ReplayFast.packedGroup 6 0x359c6d44d9b8bbe366602582169b2735b46c6826b1b4d363e0da92889b1314147074d878bbe357602282169ab716c432747db84c21f6a6accd5d1ab2361c1228d5a9ab3092c11f8d589abb36846c482411ab9359e6e0823f1b1d35963a587169ac7358c6b3823f1b6210746b24d679ace10746e24d639ac610746c94d9189ce13a427584d91b2236b411f8dc2901b1ef44064d859b0a36846c3822d1b313616aa88d85047e366aaa8c233045636223a8c5d10ea1436e30f825285530aa486d820eaa9f376c1bc8d7caa9b186c321515388a2407229dc53b0a72454aaa5c80d21b6215aaa4c0430115551e8609532aa8b13fc67055438aa2222a941c55f0dc64a0aaa0c0592a5554fe04b8252aa7b0164111553b8af615dc3a55539887651726e3c5790afa026c6e355378c42094aa9ac5ed0c1954ce02e952aaa630d645fb552f80ba088aa96c5f30af215ec312866eaa5717c41115529813603c295ec05d2579549e0d585530389549635d887eaa4714042c353cb89ee4f2aa90d25f0b09547e6be85770afa07d2a8ec2232a371834a8cc8490f99371e02f80f09b2b36546e38da104863622a8bc5130b2d54561688f6a9b2b36546da82471b0d365611f824d1b29544e01c8395210a030aa88c031201151c62f694708fb702543ed54718b9a51c4a87c037201154361f6908c8fb7188414f87db04a5542e02e85ef212b0a7c84a82228b37166c2cf8642aa1301eca83c8190edd541604a8252aa070ed423c8456aa03144c0f681a0a9ff03bc914530380824c0a686cd0d1a1611e46914d0d88ea11fc68654fd8c4a192aa7dc3a508854ce62b59338a76311dc9d850458962411490f54f989fe11e42c040a38232028c014549389fe524aa7bc4ff0b0d53d62a991470b0553ce7388f4d04e23eca1d6c0470bba0fbc1d654f18c56179432754ef80960352a76c01500420332a37c4ed09ba51baa75c5e30bce1c52a37c49707f1383e23f946e9c0f0f3c6854e059c0e090c11b824f1c09381e70382490462383aa55d4eb1f71381ea558e06a9d73db41358e8ea9d33e5c7b2825f1f61539e7b28e8704d63ec2a72c3cb0729538e2b586490e31538693a8be2a97f52fc7b654df9ec6099474254b7a9be52dc73682671cc552de13494b6a9bf3a247b382651f3153762f28714a9b7004400f8150a9b3003c00d8150a9af08c411b8f4ca9ab008c00b80d4a9a7287c59680bb186953460c78086a99f0114a66c5e5042d532e4df89a108fe26aa96dc4f725b5532619d8f9ca98f1e2442c54c583ce077aa61c0bb021d53062458592a97f3a3c1328f9ca97b07b48dc54bb8bd208525a7cb4f017e02e451f47ed8d2a1fb25a7c9f5017a2d3aa5ccf631d0a09ac7d754b784e23d1aa5ac04b042552ce8059332a0df15a4351906f22f152c63cb94afa202070aa56c1af20a54bce88092f28fdb473409b883f0fda0b7a87ed0fd0dad52ae11e8f38a9534f74912523d8a0648f23f5c2dd22921faaa53d00b28ee0332a52c92f11f602e445d54a38bca0852a50c04902ad527e00a801723a152762ae80bf039530de2b0850b0b2d073661b80b91485070e0e1851d0399526e2808582a933116428c8580a92f153c2c0500d909e208c8808553201952560698e8e870f013c26041b3809e014c25d41b18b5e00542e0814f0d5a45fa09fc02f2512075c29181ab036606c402b84d5027e0e1c3c554938aa216024a4c207040a0d244a4451f8f6620c43d8857501be0ed426a851f08ad52462848182a91f17843565487a2f2521c8bf548d837607c2a45c6ad0bce12eaa44d17f22f2046ca43c051029d52162998535069d520e9479392a90312648728496a8ff406ca3f81e5113a15141e28468a8ff13bc0b984690827104c014547d88da11ac277947b8a8a0792872c50d21c951e630286d6a8ef012402684ba8c5f05bc0f181e102e618baa3ad1d10e6d51ce8c491d3a2d6474c39a54718c1a21243e0546f8726153481e882325e551b60dd81e0a8d73c4475a82cb1dd151a614181e4a577454495d416f836e05bc0ef54678d32221297ac54d25e951963338394a5b306dc96c546382be501a9f6c0b727d95186306807b0eda21aaa2fc84f0f3948f60958553247a4892a2ec461092d516e2038458a8b319b469c54578cfe483a998c4fb2661515627d920ca88b04c4a2254538dde0d32a28c5430e69513e0958eb4a5e305cc978534f89f61414573518b8e7e4d3c2cb84dd09be462aa06d40d05b94d3e29a8533269e45aaa26c81b07b1512e05d855d039151262dc864ea88f1a3c95154458aae44529a9c3b526a5449e89384b0a8871bcc39c54418f7a1dd2a1fc63f0e0550f61418738a8771a3c44d54378d1e1a3464d5435a86a50e4a1b8f8aa873097c1358e6ca86f099473854359e9a50bea178f46a867097c1368f98a863099c7d9542f84c2398a959c00f256550b6027942b8bd20862a13c501284d408e0af902325114d4e03a9352a853146c2c1542789f6142457b43e587e20f9427954258bee17d427954238bd21ac29f3c5db27cd50860fe825f0415507e8008fc9059a3db2a08d4111e4950762f28218a8371a542aa91dea833467c87854178d2a28e287ed0fd0b015056284882723261b5c2698182a82718fc7fd54119e220b34774540f81be3ac2a06c7ed1125502e2888596a813)))) (q (q (ReplayFast.packedGroup 6 0xcf619e9154ac1b16b42df86acac1756bc34a8d48ac1316b42da860ea3bf13ec8ef5607a86e3cda554c31306161b0416049e3955201dc4f14a61980a581c530487780a621da602ca1b180a01d470156078c1601e47185605811a380ab01c2ed009e0862996c6d3110e41cc8a0932d251158061fa8616abff013ca0e55fd82360b02afdc50b218a4b8c5cd55f9a18e13caafbc3c108c551262d59448abeb18ac12e55bda2824c3a2cbc73f2b7a165aaf9c225062957c608d834ca3eb13ec8fa55ef86562acaaf6c66d230557ae26e84df061d57a60af920eabcf16a42dc86acabcb037c22b55e382be0c8c35d920eabc3017c04355df8e7e4382aeec5a90b721aaaaedc4fb0a122be2aecc5e91b31575e185831302e20b02aeac15f275d574e3628736aba319e4adb55cf8bc2178c260539d8aea4e72ae6c68f2b7d525e23a9496ab971ba438c55c98d7648d2ab5d56b08da03b60768028a1ff1a3c87f52fb8a02153c34a92faab8f40fc8aa50ff8d7643faae2c2091ed9570e371943e889b1374226531186b64c42ae0c63f017a109aadfc5010b0621444139193266d4dae1ff936b07f956f626e8732ab770c8450b55b980c6022a97dc47f07264bec2c055b78bd21ab2143c34906020a1aadac66d0e72150ca7ec46b08de0ef424d5443a9fa510c32550658af61bd4832834eab6718fc29b55b186560c8c5f5455586461552ad7c68d0d1e327296bd2d722fd56b60af9266a5af143496b55ab84020bd2ad4c47f14b9569e34a84b0a59f19fc96755a58e36426e286909aab4745840cf5209a412131291ac15f246956861b590fb100614a4acfd12d2401506e92085368aab506c2698554ab3b49041b6559b8a2212348974fdf9e3616447ef4fd99e2a16447ec559990fa0a5c5f1533b880e037c0e8933b08ad565e8ae8738ab07560c7895595a4820dc2898c3592262563e83991412b1d564e14b8370ab130d6487d852922654e1eac48f22a423146c9c35131865244c22aac5552421564636383c320b5459635d835906de45944008529114d563e1ac958da61e14a4944436986ae0da4aaa558b9e0e3ee42c88faeab133ff42c88feeab0f41cc8a081d50a524c3aac2c63f19ad560e7e785911fad4b1639d92c4ab035604347868d18f1560663f869519f555fe1c684a309e555f65b5860b164955ee85985d91ab555e613d8738aaef09cc1894fa7856e047a751cfa31d4611447d3411f82ce047a9c0c4dd270101b60b5806caaeb081c1018310aae73eb47db957189563b2292bc4db24ad55be1e0806caadb0d641ab8ba2a3b7017c020808a920f13ec8ed46d1893a15544104081920e2424014407f80fe000404044c58da2131436c539d836a4e72ab5c0e72075446635d8359223155a6374916b23a6137483755678a2212342ca541b8a1204c4a0d55658dde0d3c12c80d0aac705d40f15561a2fe2e6c33f83910db2417c1eb550b846e542aa69cb4f29a5511634c9444a4cf142493350438d32410aaafc2612a0955762ed87c6a9a3010ca6852db8a9a4b6aa8ac2d52a2950c612f9430a85f50e4a174409871210223b0c3890ec144460d59110aab717cc85954c18ac65302a62c169298953be04f94eeaab30114109534f8a124d3aaabc32f27894d3627e934c841707e410548618072218285ac16921692e6e2858b9aa97b144ca5e518b83d6462aa16c2f3285931162868c44aaab1b9c1ab930eaaa71bbc8e246bf85721afa8e5c55f23955406199816d2a01554627d94dea7e704dc9f9514b8dba0d648a5554fa2ce0752209c46d08d60f1420950b583ce404a231c4a12169029e2a480a708c544fe362913eaa5b0bfc17a86790d55537e94f8529103d4a660dd857d0dde15ac2a45151880e540a4b4d15112b61a344b4525b8b6a16b430851518d2a1a3c4dc51278d32449a707c9ab0c7e2502705c33506f5371e1c5838f253136e6285856122f1365e2b185969acf0e2c2df85ad0a1e12ec8bc814b0d5921767028d6710ba3d041208e149b230e2c1c6851507fd3636a6f8f949b0b0d6c39284d303a535de37787189aeb15ec251838d134b1b1492d49998dde15224cbc99708ea11fc4cc4997934a11e44cb4d679c0a38747a8822f1ef1358e2a6925f2795358693b9041244935660ba83129aaf027c12e4c3d865252425cdc56109751c1605c80bb17351bfe27e8e0a8a6f1bfc28d87048a5b0cbc1bd44eb8b0a45440ea44e98a3614a461e428b85162f8c6e98d931b52136429d90d489b3369c6c68d9e8517547c6e9828b065e3612145c4d91ba60a2ca8f8d5906ee13a226ccdd305161362274cd751aae35da26ccd971ac209046dc428baa3e0cbc031828b0406547c6e984e90af613ac2be8d950bf214ec187837b056a1364868852d075a364429b83f51ac630d46278b9b06b6359a29bd01905fe063c98e452d8a6e14b42258e0f008e022a26cc5370a5a1364020808b29a20fd41f782ff019a034c25d85db0046110c80a86aa8517547c6e98d931b520cbc6ac8d951b8e54b429d90d505150ec602685e3076142565fd868d17fd383e29b852d07ea0fbc2224dd3aa9e0a926e2c2e70699370e103820506a1370602e9094880707ec2014db180c6021a6abc2411aad36b6102825d0b7600a26c6c25f1b19035600a80d49b53374c6d3826d1b19368602594cc9acf) (q (ReplayFast.packedGroup 6 0x1faa576c66d26951fae2bd86c502da460c27985fb079245640359257062a048415387ea95cb1fa43d2482f863a3cc44f3965b0caa11c42af831d1e62195c336882f098e130c2828c8915da46145724c8981be589c22d482f88e20c74798882f091e2bba417c55f063a3cc43478af315d2037c1da963d08b502d605a882f16ff59fc6364b598ab61ffc20c8702905f4e6c41789c186c6478a417c0b5105e3224b3f8b58905f59c418e80b5035615745bf81ab016a59c432a84710e3e1a3c417964f148a4d9c36289c0a19b12ec866917e99131a3cb278b5696ff335c1aa965116fd20be18e855d016a1a3c79287f72032322479040b5a4ea0d8cb38961f105e02d42ad938f168614042c1884d228258fc5a4538fa4ea0d8cb38961f0e8e20bc05a81ab0ab64e3c8a58caaa71f4e3c6535275a4ea20bc5a24423904644b421196230a6d49d641780b52ce249d437244238ab6108aab0d205039149d632a84710ab6105c36291830cae51ac24681ab192e49d451b546bac821252417c82f273759c41b1968126ff1d1c79353678d1e0c742ad80bb283607243d287a722021eac3f488271052200c45284c506e248042f682990a4a1b84212865d072221ec5cd87bd0242082c16f51e78a0a1584285936723cd4dbe06f84072736072293fc3b326dd49d605d80df039249b6b12945a905f02d418e96710d8a460c32b86e5105e06ac79889c10cda1a3c18e926d111213144018371105a195423886c52306195c9bf816d20b60ecc93f8c0f052649d29bfcaf326fe2ba2936c50b0ab6105c88081c702422e6c862908d0bce1ab433c946a93830c7479881ab0caa49b4401882d06e2195424684712ac2279c4e08af2aac31954246847102da416c1d9927f181e0a64534526d8ab644040e481c7017604844f38b9b02da0f8482d482f8d8a460c32b831d0caa11c49368371105e105c3368494905f1954238848d16ea20bc2ad89ff150e037c0af962728b520be24684710d8a1a3c18e816d20b62dd41d983e1080e11545cd882d105e04843f3882705be13149a4c243164949b632b868f063a2004402882b104e19b45ba927f09864d22798c1ab02be142491f49c3900a131cb1d40b586c602d42bf967b016a153c2808583109e44042bf8363138606ac81381c906b202ec90d8a76970f119427949c3816a153c2808583063a216440589c324da2e1a4e1cf31016b32a4b3880b51706270cb4051e7aac21e948f35683a06e0dc2b40cc3706c61d12b12c7ab10652dfe0d5850b063a405c87d8803100a134c88088270da658940e349c38d8a460c33696710caa270c20b849493871b148c186570caa11c42468a730aba06ac05d81c90f4220ac69f89c181be516a05ac31d16fe27044e186e51aa602d42639630acff0d5478d567b9e6259eab3ec3632cf71d1c656938f86b23caa798c57f0dcb0d8c90d46938c2e3cc4689860b182d02d62ae81ab063a1aec1ac938f2c62405c89986850d26058c0b288011006201437291412202209c39381c703921b5c2f68133016936066c08d7f02da1b140cf918309e645642fd866d07914b5630b957d1e6102d605a92d4a0a713ec34a9052acef45bc61e5671ace259dc64e56798d760d6436e9132acef59dc357868f1e4959de6a49671ace259d634696738d5e3c92b38d6710d2a32a2b38cca909f62e0c829c1ab20a559be1aa836aacdb0d5480b436f864e0a641b752df88ea4b7ab35c327063a2fb2b34c35518d9599e6668c9d2b5e593ab32c327063a2f9ab31cc7d06422ff2830c35920c158e62039638991332243058beb2c9e2fca644ccbd2c9e490464455f782d657dab2ac66d1a75418635d9165098e4182a1bd655286e329295bc6c7256d59862bc83bd094a1b04279565f8532306ab2ed1610345596e3629182acb3090c262538f86b21aecac4836b098e4e3c40256578ab650fab2ac2c3286e1a546a256538d4a1a7c2e2564f863a06d41aa964f2ca3131c87d564f86aa06d418e901721f658ec402564d8eae1dd2b25c31d23dd47ae0da835523d60752b24c511091a164a830d0610da549061aa915524820daab23c6f520ca0d3cb22c6350829590e23b903cac831b14af6563f86b24bbab1ec82f2c4e58ee4139334ac7311dc22b4429ac4610a2a0dc2972835582e28590c4ab5f582cad78ca8ac6f14441de848d07f5506e31f941b06e142f61c690bc879b0f3426a56358dde0d3c12d864eac67142ca3b95faac631aecac4562f8bc617641fc4841880e2102b16c7730ed14d9e413928b0db24d9c1eb562b80ea58a606f83b526a21f0a86fd0df0f854cb619485090d760d6499655978db6565aab5c3bd2ad5567eacf8888ac4f20b4419912d0f6e480429481d0a67715d420380df08ee4cec0e884c910421eba6f2cde51bce16446ef5625824219fc8625623872219fc6dc51278262449ab10c25f1ed9587e3a28c36ac3b1b743718cb8ab87156cae1460188060164300561b85260dc2a96c2ff0bc254b2b0cc6a50d3e4572b0bc74d22d55636351917e827f0ca40af85090aea1aec1ac86dd0e4a563445688af110e1e543da86d30f86060c346813eab1b41cc8a0958cac2b0f9430a4d03880e20ac3ff84c924fd32ce6818cb306b23352681c35506b6340ab09c5af0b821ab23fbc5a70fed584619490f8ac1f3d647de82cb1d99) (ReplayFast.packedGroup 6 0x11c48c280b5096604845cd838b074e1b346638cbd24ea2912366c6c50562460c1a4895d050205dc18a43e1950e19542459185016a0f8418b879f0abe06ac32a84710a163244700867f0d9a1b2c6dc90c50722048485087a525162ba457983b507ad2dfe1aa8b7e9c032bcc56a80df06aa455489e81d4992359fc4ef479f8d8a0ac48c1915b06150f8628583e10f3e19fc862812121424404401966f15a91e7e2af924115a90f8632a918509161b148c182b10cae0f840ad905b062a17ec03583c887c3279c32a848b08e22ab414c8371100241cc415936d15e504fe09f83630e8a30dc581815f170a0ca48e58d4a827f0f8409f8b7087c30f8409f879f16b30ca487c8b568f3f0f8409f879f06522dec34689ff28362cd2553d477019d01561d1916128ee06cc02a479f816a1b148c186570caa11c428585090652243c48889ff0cda2dd4203879f0242431435486a122b90f86543813f835604fc1f08aa723e2349a0e9d16703a52a9e57783e187c20ca4441c32715590f8609f83e1035647c487c815f0356333453686c52896460c3d0866d20e64ebc69b4423827a220c15643e1827e157c0d58af913ce576c34690452836207209fc13f07c20c9c1948aa687c304fc57790f91986158428585090966048425d865521f202d421183e1074615842858b588dfb45749a54423a8d6330a09fc6550ac204fc19484232ace1bf478d49578d8a0c4a37ec47106aa2b542af86f512ad108e09f8655092a3c6c19483552c822b5209fc65508e21584285855f035602d409f83550dfa057c28484b30242431425d86a90d420e2c211956707460f8464886c5148a25e46639597267534862039345084932462b0850b02422d6625d838b0d8a416c0bb895d85624eec1a482052159108e37e850909661954238813f06aa108c05a46fd8caa11c409f83550ac2157c56a86f50dfa559c4abc1ab13ce2bcc05d80df2696072432b926c8dfb51ac32a44238d8a0484789850b218a0b9421144b3a42e45b485044238ac2142c16190c52c661aa41778e4f28863ba47888eb5017e552c791413f8abe06ac2ba90fb06d6132c4008803100a44048968423104e072441786fd16b102d6690813f096602d4b3e44e98a020d6435d815f2b1e13a44269335203d02d605a8d21027e324425983630ac6255ca048ac892af348409f83630966587c64f8cad0652057cac78795187e2d1a09fcd2109660d8c700963f115e45dc4ab87471e6e04fc3579606827f58fc45791771e6e257409f8ac511564404b3c831723fa2d0c09090a09e6f14046bf49579c02348425980b506c6255c79b856328113cde289963f11564404b3c831702da068409090a1167d3ca62ab91f492af348425983632c3e255c3469111265a29f24abc957027e2b0a700c4b31a4232aa699c60b09893486259836326fe12cc1b18d330ac650241b184b31a66587c35791851e6e3ca48988d4d1a4229dc34a813100ea3aec70092b3263934ce6998f3789660d8cb0f86af1e6d50263a295169e6f0d8c34787451e6d3ca635784b3160a50241ac8f289a670d8c259961f063a02d46948d330d76241c444904b239a2dca9e6c557093a455444c88a3273a20f420293cc8d27342c3058c08896712cc3498ca8993319b464c559d82424f6a5bfc6e32b3a1c02349c4b30d262dfa949c1ab03a6071c0ad9292ab43122c2ca46e58a261652349c6e50d261bd433f86c526ee460c25980b52b42323a0d8c0250361568633f896712c656bc8ae9445874a36e2349c4b30d26479e1938bea9b030894aa4469389662d142af81ab0966511436291830a0a0f2c33691e70d5e1a4c56391f119391a4e0d585131b021a4c090910ca3cf06ac32a847123ce2b1c51b9275192d479e362816d20b60ecc8f3860b17d551162599445230a321aa22c4b3016a323a9cbd073104e20bc0e85393881a096c31b53358a3a160a4e0c6af0a8614cc9c983a5266912ce25989c0a66b178422152d58db6475a797c5250a3248026bfc5510b051fae42587c0896735fc3f580b50966144c69785630b2a122c66b8a731a7e06d41aa966d01be4e5c4004de9900a209c2624d7f8fd602d425985131a5e46142b18595091629cc69f80df1bd2128435795af1afd37a668e857b0d8a05b48c184f308ca17ec1e491591bd201dc61044b38fd60c7405a8d2f230a4b5432a86af269e35245808d1d0262485c3cb87652096224cad78f2f09660f3c26252d588e2122c5398b011a3a34fc93ac15f2c551fae05a868f2c9e1fac93a8513198646142b18595091632f45228cc701be4cd45f952758fd61a3cb2780b519864614347964f063a2b5465e815f288a599c32a847109162914b158cc68fd702d43f592750d5e1a3c96a539b8d8a57ca96acb71230a4b529c7cae915e611ec4f352758fd602d493a865516e22dac4ff848b16ea2c949b3c0df266b0a643c15275a30a2dc292bc15f08e22dc45b589ff091601d4b148b749e631a3c18e836b100a209c41795a10a3a43ea417c4c726691fae05a95510fd61abc41749c3938643ea417c68f0d26461469347eb8356195441787eb091e157c347831d0af61b140b6846307ce495c09081c70f4a44043f4882710060b7c2628371048630223f5c82f0caa142c25087eb191315ec362816d2306117c27947eb8942157c0d5868f063a))) (q (ReplayFast.packedGroup 6 0x5b960969022adc7057c9f753cfa79e0be2b70c5530b05470606991c0adbf04b480756dd836a0d540ea56dba3121bf2b6cc82b20e65aa2a4cc7b3293220c4261845a906716142c3851910655a9e06f907310561cdc32b96a6823f06f408f53778d824ddaa53c4a1294d46b628291aca66f142499b53a98ad24ea28a5c5512295147e23d851ea5871414961507b83fa41ea9b1d3630e6d18de2068636ab8f1544ae38d7eadaf1544b594d85836a450483986e71b0920ce26384588a3b14742c2445981be20cc22c536d81be11f42c2884d0e7241cc415865726d953de24294f6adab19ac23748a7914e2002601c26f1cc5284e509807518054b7625b92dcada750b4aff871aada35b441b983771ea95b467af83791e955b3e1368be2ad9b0e3c1c5844a9d4f1b743814e3d9c7a03fc75356cba07209f49c55681ad02338a96ed3070895075e415907301be075c0ea84d125b9569e28095a6ad931b14b1d86fc9f4f14047d356a5ad4a44eab51c5012d455b1e2a89202ad8b0364a8156c3acf21a7c2e286a52cf14f4e25193d2ad830a5c08553cfa79e0bd2b5ed6bd19c55afe7fd8f9b04c63edab5ec48514a55aee2a890f0823f0aec08f50c381be11f486156b9844a4962ad5c2072b555ade0419050ad6b102c23555a78a9a569ab59d03f0e051e463c88814a37f0c748df56b180de068aa1dc323287548762bc921cad5f11f406f9373905641cc294852526e55ab61d384baa8af4394864917c81db43948be812128ad039e07380ecad4b089c146536dad4a4db2b55c81110cd4db623e936cad53037cb53d36d2d4b134422d538b881612249c556a38646485ab50c47d0a9e1604426907310565a7a8d8c5c520aa46c2b4fc4072d3b037c9b954998f6641cc418884d29315a6e1ce8442ad3355e418953958aa64e54a9356978dd24d2a036c22500d95a561e184f2a09b413480856938c160c8436b5691a84a1842995d0ad265600a2932c15f06464992b47c015004a053ab46c0bf19d55a2e33f93bcad1345fc260850d21195a1e1d384c0ad0b153409886952b7d5a0623c8cf2acff16ac160567d84ce3bfab15d1332c560daab3dc11b2b1f013c0ab4fa7910e3e9c448484b90961f32a98c3552a614b8e0909172a51312ec971917e8f870d541ac8b5a8a43013c10943cd8652057c28285750d76563c1ac901f110e1e5494485210dae1f0c1e687b0acf34cbcb38d0150e352a8618e832706522a82b37cd1f23de32f21f0c14107c159462809650accf14540a48054aca320044048fa7a28245dc7d3563d8d764852b1dc20704060c52b15c8032202493ab14c27d2695589e0d590faac4b1a9cb0552c5a36e137496256238cfe582ab0bc69d26ed581e11a9540abe70a4c60d539b86ca3c1a0bbc1772735576e10382050691565e3a58f26aa971a7437e52218d4e4882a7ac2b105f94eb637193aca8d70c848d05443a0ba49caa14c5e30bc245e2a0dc121226950260248150906720cc3db81d0a7eb4a949e6d16d242d4d7e2088466a69f157c9a74449889220829a7c63f2212481438153458cfe12fa99ac3a107f94c76203935ea567182c5fe5293a7ba3a6293ac5b10c9934ce1908d32a4db16f4326502582be40940e852578d1a4a8a893c557224d4906350932e8893101422451f580be00a28f4c4fb27e9472e1b69037a06e07228d3d1a722e5459e1ac913da3d2555286fd1ef15ad3e9ea14930e87c306f47d340b587c259fc05a413f8a32072205ad13d06520c9c09f8c25027e02d486f8aaea27b02d41b1913d06623c643a280b5027e311c66b51098aba442289ec13f22322c04610815f06e220148c9926714e54466610829318c1442605f81c8a1bf311c5fa50c586522c02850c35529e941162a3895c8f1f04f43c780c49e2b155c700c68d22a9270e4e1836a980b209c33f882e90af215c3c9c1150f2529863a68f1892bb1b14b0b44b38d520e94260413f86c6478c4ae871f027e144c1b18745186e545c2a584b314c20c5cb3c4a61ac7e22bc3da88ab22020d649498b7a92bb29844ae813f016a380434685570a26301409091f51076227c8aa8b569c0329844ae813f016a1e8c1988b5306aa2c84648c3271e2929864ae81ab027e144c05a8a6109f61a346484a61827e144c05a87a3180a048485091011006333460b83272cdd25764ae8a61170925764ae868d09f604fc28980b5035632468868121180921f643e9599142d3016198910892bb25746a58a61827e311c05a495d827e1e8c05a47938f261f9236cc29706d912ce3469118827f04fc1f0c3590e3e0d8c3a28f2a827f04fc8c2836307c21d14581808d0c2e380c602807314c10f86259918507c24d3c543815f230a2dec3468b6b065255f459286d900f2437a259c3e1035612cc4ae832921f247c4666495d89660f848c2934f0abe06ac2b189e715f22574346848b1c0125762af8ad515f21b8c34693cd0e0202bc45187a91d3112ce1f080b5096606ac8f88563230a25742ca84710916344c69b927514d9257626f84dd0dea0ac418a86171a26316460b95790526182c78544b38ac602d44ae84b30b2925768c284710916157c36291830cae06ac57489e715e6037c1da845b105a2af4880879f81720722259c4df09ba0ac48c1915b06290f868c284170caa0f8492b83e1065243e428486550916) (q (ReplayFast.packedGroup 6 0xb7c1ec83dd236602dc05c85cd0416199c1cc5363a8a24d8abe9c0bb0ac2142ca2587a523260604090975b2c66378a9d8c0bb0e3a1dfc9d857d1829a0152be7c1ab28955f3602080890032033abe5c12103855f262ac812d03895f1e3a08598821b0a6408651b983d646e2be2c47b26154c562ae80bb2c8505ee98a812102fe0604365817aabcb15a42a4514b8356452a902d20522514c3eaf28525261d5f0e0b4931ea74f06ac1ac81c90f4241cc8a093a709a64bb28f6c29523d94a5e94b8870a8d351a42c2536f835602ec23b936eaf831c743d057bf81fe0dc28b2c15f06524592bdec4ed07f55dbe0b4976eaf77177cb4857b9840e080c18556e98b965ba2bdbc1bb0dea0d3ab9dc5f10c425cea273d09d211608842cf886c87d3139c26d84ef09c250941f48612af6b06ac06f9024af670c9c30586bb21f95ec62b3839b08855ebe07787390a86151c23784ef03c95eb62ab868d23b15eae1958fa0af530644b055195a32a160abd3c6950646477abbed2592efa0d22869d0790c56434c12e46ed8d4e15a43a091231b721c5438b85e308661bb43275147a28e1e72bd2c0f303015e8e095868f266d5e8624b917d09315e7e090960aaf3b00dcbcdc61f012a0324bccd08f04a550cebc69432af2f1294160505fa0be46cabcac0b517215e4e05a8a0caf2321f4621978f97fa0a545295433a8662ebabc6c68f0d2a2f4abc5ce4d01e637d2aeed085019150ce3468ba8934b15ec4d24f4584d23d1293ac5a724e950c6aee9306a82f505c53642898406081414454178d1a505a483c6bb120d44ce1ac81ab0dba44cc7b3c4d321f5390605d8e409e8f3d1ca1994311f153d1e7a68f6704c63d1abc4c68d259a467e8cf8f28af0f01cc6fc52a99fae3db41168f84a4d3034c2b5900a9f7b40043658ff69eaf10ec06942a985523b32166c2cd05920b4c7ab42cd9eb20b347de42a9a5523f5212ac55924d1002e0cc818b09e5001600287d304aa000c00582a8800b1ef43f08004af0b174c138950ea4e707ac0f046c98a0a11ec945919324e61b248e3578386ea0c32bc0c63f18b156862b195a0aeff0ddc783577d84e60dea881c12122055dee197837caef305d40f394c506f6078c051827909ba0c4abbbc12b27bd5dd639f95df0a663482bb9c6e3069546ee28091baa60b4c142e2577189165ad2053c0a70e715dbe0f485132dde028c0ef576d850a48a219ec6e30679450e28091432aa9413e0b58083209d5daeb688eeeaed31aec1949132aecf3ff47b6976584ce3e7295ad1d125694f1e9e38738aec70ca48f757618eba1f52bafc09f27d55d768b09288aeb715848b095faaeb305d49cdc1f703bd21161c28844a1533c6c9cd8f1295cf42a44364a59ab9e13048bf843f0a1a4d5a509ceb51e4a0b5478949e393c6284c03c807314b1278e4f18ae6aa7f187ca9f575788360f441ca5755887e4222ba9c5f92161121e2288486aea30f9430b574f9e360cec77f574d8bbe433a83ed07d041d551e1f79070841b551c1064fc7803200440454ecb85963afc7b582cf1ead0b2e1658ecb059a3b62165c2d705963f1aba5c0190022021aba4c03d0f215d1e02090568337066c1fb808cae8b0fc430b57438ce60ab2ba0c011042d5cfe2e6820cae7b1f343eb973b8446001c129573982ea4d2cb9bc54703c951f633680ef28f95cd61ac900ea38f141c8e357338a2a42f4014808307f5581603a9604ad3f0484a804d2183da545a38ec82b20e606acb4f469b8aba582c6dc8121072234840e1413d822a12ac339813d0e3a1a6a3c8c13d0f220e6209cc11502713dee11782411ef5016e02d807cae633db476d82cb1f915bde71783d31fd554f62ed86acaa4f15342a7855316d9541e2ae855f1a5943f628090fca1db06ac8769526a98f4404427858489d706ac2755469a98e042a882d1052c153c1678296f68fbf06ec399903109e251a22d0d09d0fbe54f42d082ac80ff172c1e9807f2a0e0e52b97c4fb0a02326a0d2d0412549028e0d281a100be010c051572d8bbe0862b95cbeb0c16321ab94c27907055c9e13c837a9b1302f46c457258b7e005c160815727020c3aad1c50f0292568a979c55b01764bcc74c572380ae00b4079807aae4317242f783d50c195c7e2e584032e3b0e54b8dc8110f895c660ca8086addb175c3dd88112dda0832b8bd22b2c1553ce8e68137107e1eac0e14c03a9e6300ab8ac0a7278d40a60dd86f52052460a0bdc50709a205ec1ee52458a1e491202ac50d00a95c4e3d588a521e15c460f692ca8c6718cc12e570f9f8e3dac1628fd4ae1b082477448a78dba0d640d581d306da134c453570b988e07bab84c50906521b4ab83c55f220244b4952962322a95c163d088992e074a9496696238242588ab80c32f06fd522e28785672916460281fd011207e4b32b7fc73f186d5bf6177942aadf7090ca8756f9812603127aecf4b1eba08dc79d56f79dca3b9c1268eeaa9e75bdca79826b1d115bde138826d1ce1300e7b38c0329e53c167828243047e3c5a782cf0b048e3c12b7ac5ff27491e2e37485650e761c5a09dc78b02755a7641590732d39468e24491a2ade7153c2418584ade315a43748712906704640a7451d88fa5b64426851d10655bbe0b481e903c55bb60988396add700b42e484212dd30f4c1ca56bdad7a33fab73c1371c89) (ReplayFast.packedGroup 6 0x49c6362874aa4bb1e740959388a497187caaf51fb81ea3ac26b9c7a12895316e07a8dde912f06bc2838393017604b444b4c51866a3142629d2ef0d1a4ca2628c14b23f5313e17794dd042d30ae938925c944314148d049079c1208d479e46d5a372137c809418598c2061436a47138256492a200c40107fa0e7c85e46d5a5a6318a0c2c18518c10f768ac9161010d0616c25871318560f7459a89073096611c5f18c430e821c7c0468a211c0661046258c5b030a1b52615c3dd120e610cc2543ddb0961c4c1ee8a288e270cac5f143ddb096241cc2383dd18861d040f596050a450f7659a89070d76612cc239309307a1bbc9e194ff245206ec62480d90aca15dc03a8c2b18a60ed41ee8c4f02a605fc6b987950a9220ac9be43dd8aca15dc25484a12246152424a8c31082e10b41ee867f0e2530ae238847b224630acc278c50a613612cbb18c39166a241cc2598470aca4f0ca7f9229227203a42c7859118921aec03a8c53186211ecc278e2926123162483cb35120e0f2c29185113096611c62d93c3237260f46214c5b83de1bb4c1549078d76612c2b2890718861d0462d923518620c8c09595e90cfe463c61c4907b09a0d645d0984b2ec630e4c258c310a22611c2b285770dde53fc91481bb01c6241c514584f82561564bd3490786521aecbdf9709120e19fc62c84a1291245f42a4964506a56136c258c31025661127a7c6231e9d612ec238abcb09308b47d25847a97a6072997c69f265d0d2e153834ab08b1aec18e962ab0872e8459a8c4903560f32c20c17917c60234c1fc32b1c4960f6bb18c38b07709e4189583989722f8ac1bc12b226941160ba9045273560d636082bd061d3dde7bb96f2a08302ecb799041038560ce0a584beb0630ccc9c656998d8a5a62c17d65b05620cbc8add15b24b160b62c184c7225543068609540a76311dc9d8513d86ae44f2291c52318915f0633697eca1834304a88577d86525fda291c52316693136152887d1c99148e8c28c4d01a628a405d8e4e8a3f0ac4197977c89ab147c26a8523275d487e0d597c1243d60ae0f78363259546a628391a8a6a3037c23d83b502be4d448e358298ac63482bb0c1b328555b9619496e48dff06ac37f4fa3802a5a3cafd4f7d8bba0fac3094f77a082512a7adc3f50935069e0d383529e9f5d841294ef99df2091c7714f3f9e7e3e8c7be822b1eb53cfe7bb8f4f04663cfa7bbc22d047e3ddac13c2a70fce0b72a24c6eb2156512299fc5b30d8e0b04187516d80864cfa61fd16d187d5ba601996e8ade31a9cb7858259efe090c7b9582383a221342638580b04311940f2581f80860552c0ec22916695b960d584fd2dc9606e011802703824f4a55bcab71bf94d6609895a6a47f528ca5d871498b71594625940a989f04ac91f4c4b83d62e8236ac32f18621aec0af8509062e04aca488765112630e42b28317231e19fca7086d4830b057c28481850f2a1e5c839910126b230cc932923d244a316c62f855d0a16313ca608c4ab02f01ccc0b581983d644e2c0bc1b520495ed6a5d838704255b7e2ac96dea6df15749b7523f825a30b262ac1ab02be48fa625cc4b166e28ac62a80752f69605688092789c0f107470347918f225c82017c17d005e01f2c05c43501a51e46c0588648e9f07f404b80570e9d04f625585d1022a04f431f8790b027211c32f58118a1e45e2552c17d04a22a92a8dc23d2a35600e0209390aa3717bc1e985d12a36100ab3ec6392cfa3ba4c008eff04c63c1c6cd95d91e42600c7898f2706ea0a922d0c1150b410636030818d010d547611885ef00ba5472c00d8011c9d603eb3e8f22addb219c43596ed0eda01f2c04c04703b93c367869688b00f299405f89fead133bfc1328ee896db60245b64f0db0025a2443b98071e1a3c72c02c2ef29453c36b4498051d6a3c34792580d8ece602e84e840293c3278405e80bf13ad27864f080b91501602605e8a6cad135a24c0098078ca21c347935689ad12601602794cd3001600e3658f24ad135a24c00cf2304d23bfab44d6890ad21942bffc0d32d3b5a7478357fd93e61a3c500569d9c9e098477f4f0d895629b405c80bd16d91d7e255803d022a19cc167875e9dfb3c3413782691df93c3678082611e19392e7268e5704c6392a09fc0df035602e414b810b0efe1e04b4e9101027d5bd611296f4aff70a5c05c968303853f7e7ef8fe2aff34de444e57f7825a4752bfac1bb0afe5d62bf9c299252d5fc60a5960aaa43154c0d780b92a411c9ebb886570e4d133645587af0dce133489557ef8bae0e5c333c66704150e1e0298386afdb453c2a3934aafd707dcbe181f4a01f15640968355201d5fa61998956afcf0ed423d845aab83101cae057e58356074c1b684d31002200c8a09101249e1c92997c6eb265d50fe2af943eafc7154c05c9469852e51a2bf0c12d095d5f7e1ac8ef0afbb1a3497a57db82be06ac1ac901e814f404c37a84f1014e0782214c7a70f5620a445287030a6e149421457d9a21214a4b2b55cd8abe04acae64c3d865220bc61e57d782560c6cbeb81c30f4a44048c9880302fe04141b857d782060404925c371249605fabdfc8891122224c88090dd10165efabeac52903915efe095831b03865efc0bf54b182565146a58817e87bb0ca41da80750a0e04ac0bf87970f3644043f3905d0386))))) (q (q (q (ReplayFast.packedGroup 6 0x29b406c847d2fc624e217dc2fb0a96516c0dd857f136222cc2b68417077224bc4a1891309be06ec2bf86ce9287137c2a581bb0afe250c4dc86cf8d9e14549cd494390e2213c89681bb126a250c0f249358d1a44a2497c9b10376516c2a588b30afe15b420b83b9130a264c495c6dd27a122ce17d84df037615fc4d8838f09464a644598981130a4e6c6218515117e36244bf48b3871e128c94c82fb28b626c445998170d7614044d88017004e008c00e8475292e2134415922901b24544497922901b206ec2bf97590a2a24d4bf188c091670e3c25192990a0226ec4d78915292e213c825892a85f7516c280857f13620bec45989bb135e525c427904b0ada2454495d1cd278625aa459c2fb13621aec2a5857f002e009c011801d0ada22cc495892f81024f0c47d831d242924ae459892b134e11d449c922901b25f8c536492b90e2213c82591cd2fd621c4427904b239a11d491493c301b252944979469117522ce280898111fe2614a4b884f209647349e1895085f7152ca2d81bb13620e3c251841725320bec1dc892b130a264c459897e92571b3c4d184792f6624aa493c33124b122ce98094f88d9f1b748eb899b0d1a11e4bd9892685f70e3c2519299082e152ca2d81bb0a0226c417d84710b02213c896985f077322cc4dd89d522aa234c36781690771617e80790f113990bee17d91388d9f26544dd89d5122a5df447942fb871a0e2c1fd83f90a9614042bf858310a2209c30285bf0b5a0e3c25192990d5615f429281f703b606540c7957f0d6e1b3c4b482b11b0e0bea801d229128703644a1499ba006266aa2dd45b309f15fc90d4937927261bc49b584180de04224a1c94311a211f4bf158238d1a14daa2dc6f5309a0e3c25192990ad2516cc0bc905134e21c4427904b239a5fae9e18954a8b748a44d88501292e213441584750dea0364a2d865726955ac624b925b03ed595e36e91d6a68f0ac419793cea4871aec9219128a5b752f4c3b49998aee0e3c2518565133122860d581d48dbf20a445096568a4b5faca3643b989ee11f42c2884f225a412c426882b095a4b6c3808537007a149437086df0ba24d1ca81845707722112a65c1212d6149ee93d884ea9331c346014de580ea3792939c1bb24e50436039810ca7bb154c0d5847d01be5264b6c9822a75b0484820484190822442924c5532491496e28a838b071a22d692d83f8908326c442088b5119254844a05237afda0a140f14841937e21044889237297a2734c2393ad136d48de4888841067223b4a6589cd30ee1d049ee89b713a61aec91b984f1242259cb04c1eb2e01532e488838b25fe26dc5cd8db92927048433f8d60a7bb15942bb918b30e94eb6b4f9788a5cf1a344d9527981be605a8aac9bb0d1a2752807c9b70d1a2732801c68d134522d623e88c8915b056c8954841915a263c4d888b5200626fc4888559035e12742b884a3071a144480788ed134a274c8aa86e710825552807d00f2ec624844e986c53079400e48889b7116a400c4df838b173636e4090867f1ac227328aac9bf30be26aa801c8ad131e005c286838b0ad212ec01391790d4e053c8018d7513a5400e80191ee916b22b41c588b5122221c42a9884f220245cc0909155136e1434c3551558aa621c4427910122e6048489689b7035e0e2c28690e5097e19fc96688d1289626b245ac98f115a26c4488854d09460e34438914324ae213c880927922aa22d4c3488d2a2ab11f4a90822909460e344ea986911e1358e9ee92789ac3157c95287ab114a4552456c9b1115a4eb46b18569071626844df850508f2524c4768587109e440448885531ac245cc4b3812125cd524e1c5850f1222610425d500386520c74476883912cd358e4568d6329961244b04838b134226dc4d583932006182c4944d63936e268448893ad115a26fc0d7856b13620e2c1c784791ac602bc24c8444a75b22b44d89493134226fc4e689b708f24f2c34693ad109d524e4d8838b134226fc4e684790dc61544a49884f225a4554900867f12ce60cc4768799125122b64c79861115961de1c58017004e2e6c6dc86a7029d6186b0484a3071a2684c308911035e23b4c3b89b70ab204b4c3988c8b0ef23b4194838b002e009c5cd8db9029e0bc47e68fd1079e560a456c98f136226844e99555115a4a2c46491b3125161d6374981ab0e70ca403a92a0b0e33e747dc82631ff961be2b38d66b0db128c1c6850f134961ae2b484bab0d314544d258178a120cacc0b58678d1a2612c32cb9b285a36e2c31c57f03e5618628989a4944b1c048968a24b0bf0e2c00b838f0046158c24780cd08896176871973782ea5cdac2dc28503c9497e05c925eae1f11e446042cd859a5c3ac2cc67f22a94cee0af933a818b1b8c2af8e99254a1c0c01a8095018a423e84790daa2df45bc90b58578dde6132c2ac68d21e1449e27e9126b0a707cc05a5851a3d21a349d68888b09b15f40dd93d2afbb1404bee584b83da005c01395010a3e055ac23c5611acd610e05c8e4eb067143cc195841824206bc2a991e0b01f603c774583d8afa05d4abf57cfa2025f3a29cc53f0a7213ca37fc68d0dfd60ae53a8bdf01be3502b02c1a9268d57a63aa87faaabf154c6b054dd86aa33629e6d47727213156284832318a94e269e681c2a6fb15a48bc53298ac6164a984c5650b25) (q (ReplayFast.packedGroup 6 0x3d02473c22b0462612246fc47514d1237610a82130b52004412e48d38ba65442468c4772b81067e28a8085033d2316749900504e23dba45dc757043921060ba8aa8906f16ac95644eb8aa613aa278d01309e2460a37fc66d2f5d0ee633680ef26c65ebc39493c685e319b40b480ef2f5e079427692ea816f156405b813503890bae42089cd12220bac17883b9108220dc4c7857f2296486c4e942f385264a5a175c2f11082244441b81ab077222ec46282f3132623c40af832905d645c44dc42eb91e20e2c2858b9b1b7224bc472867f05d64cb446889d485e70bc44208911106e22ec462838b11a6238c62a89510dfe2e6c6dc88e502420bcc175883712220bc462a89510abe06ac1dc925906922494139832b1f422e6495046ff91c61bfc4c248d385e2210441b88bb039e07bc05a48d1a2b6596a462c1cf30a6261a45dc2f11082244441b83b9071622ec4c389c51202271c1ac91111e6219fc49c983312bd22ee1788841122220dc4c789cd308e144c8078d752222274a41bc84112b6237c46e883712220bc40e789b10046007407888bb138a23144af80df11cd22ee438884d11a625a44689231117525a60d58871109a1404b5096af12ce413491389ad30de26e2469c9d512d6234cb57922692b70ee442088dd11d30cd400b85bf0b5a4fc41588d670d56085c17b48df922223a42a983b90dea237417889b1188e256c82688df30da29b246fc55311bd256e46f88ba91e719fc346983314d923a64208837138a237417883b9039e26c4011801d01e2231406f88e7188e257a473c2c30d1e583475748dd85e20ee44208911106e256c473838b12d223a447888f30dba489c46e955727e245e433f91d692e31b749a7496982be26fc3a193ef2226259a4adc91110820ee417889cd11da3154c17896691cf005c01381510b7e4d1c4734939a5ce2712473d42712d2239c49c89b31372256c2a9925c927322cc932895e91cf23a4473904d11b924a62b392dc916b048c3aa48378b7e21042d6883707161aac5cd8121308e142c17889b1071a24a446488b5127124a617889b11252123c464893991da2684484c505121124a6238891105e226c4464921f135520de42089cd05e20ee44888929071636e4c25868d119220dc4764929871636e44db490988f64d4a482c5650b324c2428981ee91bf1b149b6484190820bc40e789b10046007407888c901be3a6a460c741222521061dc82f11082230446f9263039e1cec48581f31203311cc36895f20a626ca46fc9051182210417881cf1362008c00e89bf13a60d6448485911202268407888df1192037c7594909918226fc48889050df60bc44d889091342237c4648923827e0612484c911137e0bc40e789b1002e008c00e902f119226ac06780f101be3902482c841131d240692d81ee918321041dc82f1039e15fcc3188c10e962444623986d12ce414c4db48c191820ee493189d291832104178857f0e3e1d2c4c783591fc5210617881cf1362008c00e884101e2503c464484186f20bc40e789b1004600740788911002e008c46480df1282033449480b9052a38d217dc6bb2fb50bc6420897b05f6230417888e912420e3c25189012532152c4d489b3278615544af490185e20bec48588c111d2005c2df80270b5a271448089b30d560544346812d1db12406490913905e20bec4e2890b118223a400b8027003a23140fb93e512be58340a7893902561a3c4ce808900ea37c2178c921037623041c58999303248a4480850b173636e449782eb05e20d2413f9258920327344c78911136e5df447648e597360bc46dc48df88f62322460c92107720bec87489be85f7248442082fb118242d44bd48c191ca2104460897111be23f42a98799124523064d888e5120a005c01389a702a206ec2bf838f0b7e128c2d6890127ca1ac446092992aca124c4d14901a7ca2402482c47d2e1d240689c837906ee15fc47289a70a2e005c0dd838f094616b446092990dde615cab2899709260d343888219120a0c24c1e48c1934e25a4460890112b62424ae689b8934f44e4472857f0716005c01380230a9605d491493e52c1a24bc0a784dd0982159c4cb8493019e268c1bb8c292909268e2d6801704323a4c8038edd1ede0b5ca52499ba2f20bcc25d494385ce0ba42604937829e1302482cf3f18062f8a472c8e5077206ec1b18017071e128c01185ad126e24e44b492990dde615c067834f227248a413a92cb0432300c388890514da1a5445d49059d1e02f405c89049273152c286892e926f4f941dc48e5877223942a5850d27ca24be1c58017004e053cb0684be91cb0ee447289011212154c9f2895b122704acadf49018a0222ccb4293e511f523961dc88c1871e128c472929911e22354473850129be2302472c8d511ce14044d888e5292e213c82591cd11834f9446e48b3825a4bd217dc92105f60ee6420897a85f70bec2a5857f07725fd4c3796b122711b3e14c91c2877315fca2d82fb0a961d1c4d883b9126214044d8847d0b0e2134415854b095215fc00b802330de033c24992291d26036436780bb017224da367c90122a224122a5c56930ad0ee60dd857f071e128c45b88c110e22134415852501b24544461929930de5d6217dc2fb309a1b6cc2b83b9130a4f444c943b993620ee48018912877326c49e889092452) (ReplayFast.packedGroup 6 0xc642af86f515a204842a393d1229e3f5436d8b531ac31a3c90088a3113e4374413933696a72a4c3478d6095a32b442a393d1229e3f5418c86db16a63ad4a07812b016a489c54c540f8a8e4f448a78ad116a60c6437a80b5161a511c5894b538de21ba4299904295a3151c9e8914f1faa0c6437486f502a62b44357940e95a32d4ca278a9706aa2b42a07c6991db204dc0988a7f06aa29e29e8d3d10a8e3f541b1940f2eb23f5437483630de214cca2dd45b20861abcad79000a8b705d437886f52bfa4ddaa07d3d102ea3f5418c86e90dea0d8c37886db0a661d342c7945b2bfa503aa2dd0cd0d5e15b4ad791271db204ac5bd540f86c64dda9e8cfd527430d8c0f74b5396a60d5458853098a8e4e84bac50438a1643327eac6c506321ba437a86f10db614cc98493c727a21a3c9d486af1db23f5418b904327da2f442af81e914da489c665940f18294fb658881e923ae2de2821c6f50db6155c821813727da2c540f48b5513fa503e90193ef853256529f6cb0703d22c8a7eac31d1fa94f4618c868f06aa1bd437886c526124f1c374853327521abc76c93d1026e2d5a9e8c6f519994f1e0b695fd03220c3a984c319016a4c242a3914f0dea2eda984c547229e1ba437a86f10a660d5498495fd27521abcbc68f24a753143c866530986aa151c8a7816d0d8a1ba43788533062a4ea479286ad2b6e176c2f08ee91e423c8c98482432d9d4ea633f978d2822143c84c9178a52b05a40f481de9f170a147c24c118abe1b6c2999101225a071c94a870086330c643748c111f162f72984cf111e0e09ccba74f8b86aa1bd43748cd698234c241b1831918220c747c59353866e3f2a7c5d053204e1bc437486f50a663e2c6a2850f219a57f487a81911e353e2e82986e91a923c6c289831d0de21ba429990cd03223f2a608c6e917b9302e3958fe2869706448664319863215fc2a3817503ca1ba41b193c706c61ba437a9361063215fc0ba854727360d2c37895fd07720bac0f280d90d8a58ec9848f8b2bae06549d493531d922864608813710a63064a458c0aa7531ba488c4f8b8cf6004c37a86f12bfa1bcc3748227060209fc2e28f8b04263d1c6304f8b8bca1784154434b8a8e05d40f286c50dd20c5414293a88633151c0ba81e50d8a4d8437a86e906c60d2c18c831504f209fc9d08cd314e2307414c8f8aa74305d40f493768633151c37486f526124d840ba81e501d21b14378867b2bfa004c9d0831304f20c640f480872cd63b347d095831c4204ac08289e8863329c460e831905323e829d0c5470dd20d8c9b0817503ca0c049d0939b14e2065460e829926a64f1e13e93a98e9a574a9a9c67b00261bd437895fd1d92386c7ba823d26a65cb47d853a1a6c20d8c0f483368697151c0ba81e50d8a4d8498486f50dd21b6c9d081e919a629c460e831905320d9c7d5880104f21fcc1a58314a74305d498486f50dd20d8c37893772bfa3b4c0958b00a6ef1b1419b830ea6c3151c8a753538de21ba47a694d705ae3ec4a9e8fb6a6131ba45c14f8b9f3e0cec7c55301894e5e5a83ec1532741190e2e9907d0c854bd619881a2a5e70bfc386952ca5d71d143a1837723094b9e2108dcaa5bb065404652c79b9e36f43658dd4a55b533c6af52658c36108432144a3840a1294251862b0bca17128fac23725791f263f887c8a2e30a04189515b91ce2f8a8aac62522a31784386864ca297138c2728310a26f138c272830ea127205c43a886b0b36183283dd6ab0c1941963b692c6a01f173411885ef0c19401e0c9981e9d670f4c7595005968a04b464e500380b208727bfc0ff053d30b63468c2c9ef3015c07c807a82ab063c0aa4f738082128c253809b23e93d266b8817d1abd121e07d841b090d39be2f895331096197a732cfb31ce209a47c54e5d9cba09ac13782611e91397672e8e6504be39ba72ec26304da3972685c4851a153dbe4139193250d0aa615495151d7e0b4c76c4f5d99c612045294f51991e321c2408a369e83176c3584f3f8c4255048498252906b00b4080807a890f38541e89083106a121a79dc11b02a13ce61e7895a8b0f5b5c2c3439787a60e5a76ec6f523a53ace019971e80ff00cc03f4eaf89064bca4adc03f12b522ce27b88b291a3156c468475f8baa1d7a749c03f2fdd39060b697e89c4713f4bf04e1d8a165d6a70ac5d12ead384613596fa934709a44d143998bae0e626f8c2632a7d1b560f586d49b8f18948bd46758cea54f26cbc5532a0d267637b899c816b1bec05a4d89808a5bf2055c0ab2c89340e6e382ea85130a24b524b998ad65b0a4eac56b2cf1271e2b495a4937714c4b2349b9870a4fb24d9c5711a0526c628793a8935f1414b4949ad8a124d824d3c1bf20c9268e30f907a933b1b04b0b49998d8e44da4cbc5612c650e6601f8398932702ec2ad9101225a512c0e18529024244124b5c1ab0f3d25a6113831292bf2b2c0968b4890c31bdc9bb46458b96108443088130c89256e2eb9465041524e602782ed042524962e990088adb2be4aa88a86873f0e8c1cf856c9203159cb5648f1892a365c24c48b991e2240445c824d04963852480c8f11c223dcc1278f7e91e323c44808235046e388a480c8f11c3208f47d248f1846608ec11c8e1c91cf23c44738f5d046608ec7a848f191e2609411f82471ef123c679d8f39049a))) (q (ReplayFast.packedGroup 6 0x1ca63948b44936705d48a786c5179a0c3c1bb95d28e530954235c68f25a9116e19181310d2a3b3a12ac6e91706151c4d98255298a26cc12a816908d60c6437886e90dea151c29981df03d234042a98cb7035e2f24881887084ab26cc3748255063211ac22d8d151a0a06ac37886e90dea14ccae987290e7e05b4199830f2bfa4ea4a2a8d449a2b1ba42998bc117b231a639f8d2084ab11ac374825506322f0463489b2997f17742ed917898d31ba428086f5177206bc37885330d8a05b4199830f2bfa4ea49bb4255936611ac37886e90dea14cc63486c502da0ccc18795fd27521ba428096e1109e44040d582551a9131a6374831908d626cc378853327e633ecace93a8936732fc63489b308d60c8c37486f50aa604ac3ce9021109e057c8809225177132fe3748cbf1a9e116c68a4cbf98d211ac4d981ef06460cdc7894c699366116c23583190de21ba437a853318d232fc65b8d01035e4d84284920d19f6410cafe9308997f26cc235845b0dea0c8c09586f10a8e574c394914f02ea0ddc18795fd1d9931a609586f10dd21bd42a385330aa6517c880904b244a32dc19195a7199e1e74428919324ee05fc0ad86c5229e574c1bb8a47061e01d4afe8c69197d345639f95d293671ba4580445b8dd2116c4d98b00999319b457a4bcd82ea616c18a49b3979a26cc395846b19920ccc720827b070533263748d4f0a8e531432b86e90dea34546648d19026e2f4c9ee94589a331ba468c8d25226a2f4a692c6e90dea34642808d25295a335a692d1352f1934663d2883b2b4e3522664ca4714da13dc6644d158e5e1bc437486f50a664f1c9d44bcd88d60c64374845b15c626cc68086f50dd21bc465b81af0e5e1cac2998501241a33ec9d493c71e4d26ce22d872f0e5611ac18c86f10dd21bd429989b315c6545c9e38bc9a75233ec09b917693671cac2998d210dd22c0422dc6e90dea335c374845b179229c45e486e908b64d4c5e486e908b606bc284846b241a3514191923d025605e432b85470db626cc76a8d2d17b22f3426f850d03ca346406c80752fce49540bf4bcd8e5e195c37886e90a8614fc299857b219a34a4a1483a5089602bca3b81c3029e1e8408b901b105613cc06c930c979305e4397872b08d60c6437886e90a6615ec68a850b2246410c69485a728522f245e694c1074a46a25e6c12b0e5e1ba4692855d244a1e948c98d390a120c8c67a921723162f3269cc45f0a72056c93b4d258cda34925e4c5331a2a142c0bc86e90de2410c69494290b4e1cac91e872f0cae11ac18c86db0af6113c69c90d9136646a4676918b179146a628585430a7e14cc817844b28ee053c00d811727492f265e48ed514cd26ce0d7855d13661e849124ed582be06bcb6c84590f4214649124d398b4e14fc299948722f2006c08b83a1274934a629986e9036224bc39786f10d5a4624a4385fb022e14e268ac6e908d648f476a817902a604ac18c91772316345466484fd14d934560d7812b0e561ba48d48d15205e12349e88d3917a6487c6944d15835e34549e8c4fd241946a60d7850723524dde9068bd2a35306bc095815f121246a43cb910104aa516276ac17902a63b5291ec46b08b61cac374853308e248f49bb91230b2613d42888cc908f634728bbc6af22ed4dde3748d4ea47b116c39586e9247a4d4e3368d3ca4ef0c8ca48523d88e211ac095817906321ba429991230b26054c35784db09ea45dc23881af02561ba42a1918b199234fc23480d917ba057c0e887af0f6244048c981c3020206028bbd5811db133260d7920d14d9116e235845b19913f562a994a899931ba437a8cc919ae0c8c91e4cc98dd2151c0ad815f03ca2f7222dc45b0dd229ca22dc0d90cda195c374845b08fa34fa22dc50302561ba437a92772abe21344288cc91056464c22d84d10646060a700c6c5279131a628690cc88d71ba465443198dd211ac18c8ca898170ca45644be583d2545a59cc24f1c5d20269a9884e8f2709dc7ce446b8f26157c2a3846b229e1b1437a83190dd21bc436d8533101207a49e393a91672475c34694172fe62f9a59ccc6b193628d45f48e01064e4fba404c46b0dd20d8c822846b0dd20d8c378853328b611ac2a3914f0f2605d418c858f06c61bc437486f50a662b1c9bb977d2bfa433464e479386322d12235c3190a863f5459c8793161602d46058be51002202483991772dba3cdc06c8b4313e6037c5a0846b0b224d8a5f2c31906d60c9c58c47939672157c7ea83190db62f9488087f5225a5dcc700870118d205e48b98e99022a00d43c9974298d3157c8968e0118d22a445d48329228e5c1c5d54c698abe44b47008363016a58440f9970715852f9618c8fd516722f945d69611158d2f9640186c50de21ba437a8533175a02d49e3836b27520c9c3578be70d1a3f8259ccfd50dea0c6437886e90db614cc59c8ba327a206ac634880306d60c9c5f24fd58dea0c647ea4c698abe440489681c70e02048433f868d2c1631a29e8c36316722e8c63580b527b6475c0f981210d1a4ea463453538a1e30427ead66917592d4e0f98f2695a30b1c76d431996a62b4418c86e90de21b6c299831d1e621a3c1b58803225a48042ab855f1f963f540c88199219a4fb27eac36315a20c749a94b539e362b4618c854727a2453c56880b516292b469e88319016a) (q (ReplayFast.packedGroup 6 0x411e82391cca5d30c8c789462fa6f218ba96ac50f24ed046e554831302364e0272fd09d2a81397672e8e5ea53f03bc17552778ad24264bb0937ca4ab15a42604f4582da068c26e830e9cef4efc00f967e9cd70d6cb6f4e5f9cee397c1388f449cbf397c1338e6a8c2b509430a401f803e004c0664f4b84120c847a5523d9b0a1e82768c18f0086053a760ced105a60b547604ed19da20b5c7af520f86463b42906c323025614249c452098522041407c8e3ca3db2c945568bf318424bfc60b4fe185de52ea334c6690d86460a77ccfe11df23bca7f0cfe11e2e08b47754fe1846208ec7734fcb80de530a7e1cf131bf209447904f118d8a05d491b831284370b2410d919b21923d8210dc21b05933c4c78882c505920b1c7928ee9285a3ad27b0cf131dd20b4475a421b8432086c5094219809e57f42d582189da73f2c7b08fc305a60b447f090c91da53f0e7e58f61058a3f0a19ec1af067946a6a62853517c905ae0b596b6a2071bbc9955037817247b27c6c5530f3e5814bf1461d8dc218743814f538242381a79dc55f2ced39de72e8f531f1a099473b4367a06e0d9a77ec1531e760bda725cefd1c95138e27197149f9f19242254fcd84522caa780c5692b193bb60ba937a9c0f157c9744dfb9b724944b054d5b85d250aa68ac5d100720e52608cf091bf603fc7294bcd88c212525a8c5cd049240224d9c059045e01ea4acc5a71ab5236e11e86008e5f025411782651e7d180601686008e5759f472b8f0104ca3bb233dc5652acd145e2ef861088d715ac22243b985d651cc337439d8aa6531c0e1433ba60638ba18cc6a922fd09562a3825506762d444ac8a8506320ee41ce86db04aa11ac4ac9227150a2bfa18cc46b150a0c644ac8b510676095436d868f23ae2bfc1cecc5522050c664ac8bcd0de21ba437a8547073a0c64a4789b3229e574c33d95fd06ee004ca0e82a886330e7428b8547179a0bac542895911b611ac18c86f10dd21bd42a185330d8a26cc8a795d32e7219ecafe837701c6004caeb8227231203341098c0305524b2c5f185e70bb64334a408321089614347e78fd11f9a381c73e4517979a151c8a783792ba50e76175895911b62d4437886e90dea1cac8ae973705060e74a4785e51daa40047b695fd05ae3b6a1ced73704fa1cac141895908d60cec5a8839d0de21bd476a8fb90cf657f40098edb2bc204ac717810513cd0e7612a833b16a22f342358a850de2236c175915d2e6e09f4395838103b6145c4ac855f0a8614cc7f98497073a112c0578d151d31145e397872b0932119429c8517182241ac7f94c118a8614cca7d4a85979a1cfc7008bcd0e7e236c235833b04aa2d440d7855f05d62f9c542812102a6448c0e387ab114a6164562cdb9288a0e8424a4a85950a2f3439f895908d60cec12a86f10dd21a3c29990430d5e2be40958ee0950b256419d8a8516a125662358ac704aa0cec5a88bcd08d625648028ac497cf1bc4379915d28e92b166088be727be2b12608d78915852f9e8c5850925fe2ea49fa832b17cd25665e6846b16a20cec12a86f10dd214cc4ac8c110a12328c8c59043175a04848bb93f4982311ac563495988d62b1c19d825516a206bc2af8c110a1a321c3cc8bea91b711ac5a8833b04aa1bc437485332d1e46a446d92ff12b2433426e84df2c7546a6235968f0402081c37886e90a661b14b1d84df219a1abc7654ac5958a4bfc64d5177ab622b1a8afc1af0abe558496642cd855257f41665103aeee2f5a86cc50b290d4086ba78f109dab3f8ca648fc89d9f003c99e4ecd82560c7c9fc4a85835e5152404d209259911ae12a833b16a22f34404846b1d9a14cc63486db150a13d4287881f1a8511ae12a846b1013095419d8b5110122f32766c6db1012489c404853318d206bc37886e91d9920262998c69194606bc37488091d9d3b3676693a928aa350a767d5af25453b3637886f52bfa064487a4d8f89ee4a7a608cc1128bd34e6008931a9a5305b4692d6f506292f3619d825516a20c645e68c7d0abe1bc437485332406554445187a9254a04849d48cf89a4317fc18a4d198dd21d32394c729059934563d588a524053406ac093a2979b0c6463e831904aa0cec5a881af15c222043d29193104e5e8a5a8c3190dea2d4465a4bc980ea51425a8c2550dea2d445e4846b19a12f2637a8b5106760954299918b18d22edc62a8ad4901320244384b518dea31b219dc6f506762d5a542c6f10dea05b419990f52bfa068219dcb4504aa0ceca238b7c9507511c542433b97921cfc2998d21067629f412a86f514fe462c53c95d30d8a1a3c37886e90af6275c80086af0fee1ab42f385e10a16410c891847115062264901855b150253048d44a83ad4e19b454147958242457a394c1911d950cee5a2872917920cec8c58b7c86770cec3948b7c86771ba419d86af17920954347873f20010cee58a83230a1214cc37486f12086048437a92170f2a41cc19d8d8f16ad0cee29986e90de2410c09083231792142490b879502be0954347873f224611c437a920f0d6e1cdc19d89f52d4e19b45a8433b979214cc37486f12086048412a868f0646142490b87970fce0b7c16e833b0a661ba4378904302425bfc28492170e7e057c90786b70e6e1d9444984c50dea2f34aeb82811f212f3639f837326923ee25e4c31916c5) (ReplayFast.packedGroup 6 0x2f3c937825b044e09fc140846f05d6594a2b6ca6d0b2e349c1b186512f024b2c8e042878ada2b442cb8d2714da4f941438ac315ee2becb79884f2202512c2949226850f165c568856d27ca349c53686b1050e327c0959040850f48a40dd902b18320a1a358cad10ada4f945bc456d8d622a5c0d58afb0b2e349c56889710ada2b0a4b8d82f193625c457e4bcf8a8615141a646b195a21ac45e7925d17a65164b718c9ea4bb2f3c92e85971a4e2f3c3ce884f18ae2b4464dc3632596147a62bd12d22025f62358cbcf15a21ac4c178c9c979f2bdc5e7859715a206ac6a28d2718aa326cc178d470dba4d3c62b520d8a861c5a5d4c25521c12b465688ccc973b07c47934ad196f62be46a1879d0b2e349c427910118b224760d7910891a31e948c993fe8b2f2344a52891d294a48344688ba90ac6165c36a86ef0e824fe4588871914da10eca3a8b9c8b2f52945d4920d11a2158c2cb98190a3e2b42a52cba9241a23442b194a50df61bbc3a093f90e3229b421d81851cb602e45bd54a5975248348c288d1294a144ca8098310086147c0ab801b011552965bd920d11a2147ca4b8d48a8d3157c4b5868f2e254836a3488d1175207ac5e88b7b06c607b43a092cb14da02e457c9113241a3272a34cb7b28d22ea2a4bcaf918aa3272a34cd4914da07ac0f6836325962f442af896b0f4a2be460b91932b5923464688ccca8cb05b464948d1a8ca2ea42b194690a2607b45368595136a26dc6a5848b1a6e1aec9ae88d117a151a65d49469230a344c57c8a6d00ea02346fc54758172396aa34cba903d651a457c9473ab922f42a34d4651a953aaeaf08eaaa8cb2ea439f856318d240bc39f8a6d15f2344c03a9461811a38ba5d4c417262e350a568cad117512a1654295dea8bf0cccbdc88d0a8a30d6c78d45db8bb63f8aa27c3791fad2de65bc8af702a61abca1b8c9b02563b625eac35b1fc52b465888a9717aa4c945e942d59fae3b6c56882d52102400298bc18316f54bb614c8c16a4ff05bc9bc81e2915302e414b91ca89d706bc2a9835511520db493f81c9020603d4275527f8f424404839884f3059465612a895c8307060c2a98a6d10e2213c8809194a42f0cccbdc89b72ef1483e2a98af90f3a213c8808a6d232b31648b8c1af0f3d40de06c889c9f570cac7eb45db86f23eaa143c28715f9060e5bd8ccd0306176c5e8922929fe0364536903719f25f8c62c503788fa34da75bc5270f3d328618e837099271bbc15889990692096c5cc41838306176c48ed0b517a1246e0148147268d176e2ed8a6c8c6311bc17545db90e2213c880855303561e7c62c418396f6060c666421fa62e071a0c1c21f0afe060c498857f03e615fc90d857f26fd060e10f857f1262087c2bf8d2703e6060cacb965b22ae18c4aed86ef0cd219b41758b98830715fc10f81f315f2054c48d879d109a41cc2ed871f2cb6060c5d4815f035619b453693af1925176e48d857f0e96176ca27491b98f25b8c5de4361864a586a0c1c79d10a2464c42791010a06154c095831b1d6e070c0c19195242e071c1b0802d02ba058448e891b035a57a22edd7df24fe3af210fcccd0bb62be4a2893e5227205d40a9821f050e1b14b2d926306ee45c4bdb4287994257346a6421fa27229b491481cf0e3e087c1438c19a64a3272143c57f0e86483a10fc79d109a45041b1831706ee0dcc35d8c190dba4bb4391835d0cae1fec143875704fe4b2c7dc8f85052a087a60cc5030aa6327c81b8c18a41f327c095920ea8b704ac64e54518bb615fca289113305e1d0aa2cc7432225514657c85db24b922d609488b4a4bb1ac464e48e78e8607c41bf46b18f3a154c358812b10a2464cb5146b197a65e3492e45db95f2349ca288ccd02ea15ac3779857037644e491493c32bb60d341a782bd0d620de41bb827f06261b1c80a913b0e3617a42ed88e7182d1ac6377856b231e538c3585451999a15fca21941ca89f2f54b718ca0a88707c428f541d8f3a213c8808c9d306e2f42a07d77f1f714c5e0d4939aa4ff04ac5d447df8fbe5eda824c0b9038540de095807323291b2642c8789206d138e37a84e289ab037c0af85750a0e01d423d83b5262e1b2426a44e3837615f439984e3206123460f485133062412402195008847045421146df8dbe234281ed63924fe40f29fcc5652f8d1a4e31f8692911f14143058d3300f2510c44753efa2c241229f6c5632439199e3338398a7bf009400a8191029d4f4e5cd843522454f46a1a8be2985b1a3c61653c79c5e3db41248ff6a77f549c2c153ab8a0646529d1c2eb0af24f4a9c4cf6b1f6e09ac74653778a1e064cbae4ad195a23f2295ec0590bde5182301c2a32579136e26d84dd0c0502b6298853501594d861e988daa6a73ee46b6cd6d1f393d7e9a98f5f1eaa092c7065353a6a6389411f8e1ea6a709149d553499dd23bfc12f8f06a67b3e74b108fb8a6370e341c7846705d54c367d08e7d04de3f4a15bc2b7214d461e04f90d51f3318cc38c4e6d8ad21bac34e87169ccb461c52c4c3f8356057c61f97c881ab008406a4d9f9f6e3a341308f9a9adb09847474c2f9b4e367c1308d6c984f39946138c2f04c23a22617cf99184f09bc1318e6c8cfb1284af242bf8b821b0401482bf0cf92e566178c331656309c9428b94a61352f4563438386660e0a981c1370ab2)))) (q (q (ReplayFast.packedGroup 6 0x3fb208bc5612c164364a44811706214e669cc90ad27d93d9e0d58f672c5532669b68c98a8b727a4a2d8a46a32f19fc8cb530b88e64c2aa3dc149120151d69a597b9193551ce5d68fd51535519e35f94619936460aa2dc3551de10f7625083dca20f44048969107289551664159638a84f347c5e4c0bb1791507614c8c1ca68b06eca0e5041817634b2806d6f320823ddc316884f024214a41c8912d268a1c02316c0bb201a5bca08ec11d0c5950766e1937aa60b41549825419828605249bc43a3874612fa4d8d0ab1361502e401836aa7f311a4175511da13244729ecc3a1097d4efe872949322f94ec62a993d8a737425c3264d458306351298bc391262d3b8635787452b5e3b829c2d4cb020d028e289816903d20cc48a795632f7203bc17580a2a68f0cc4bb745718ae24e1298bc405088544ce89982f6a5db56641b84a63817e298a965c2711c9d4ad62a081e490c7120403b94c28cb7196432d8862a4df55c47d65261817e2992815cbad18da3614400902b06d9485e2ac8bb7242e2eb292ec1ab06b222a290bc13722e5483e0b4920b861e0c4c15982252ff147ae1b18930a3230d64bf2515d83020404be448a991520612899d26105e91ad624586b4a0570a645f54fdba09206127ecc0ef2f853c9613a8f9c9c8f4de4be1495f8952054c75e813712bd380e0d49758896350642584d7583764e6a6b9c25521c50ea61d484429ac3144c6ba816d0d8a55d4bb74d59a0e65b72323c56b0dd2538c38c87170c8e586495a4d4d8d3e1afa6a5c26f0e05352619f8261039134de7f183651fad0b8e0ba86c51a260b8c18a4d1990ba4f42689c6c51ab1333ebe0816f05d618ba666ceb51e3a12ac7924c9f83760d4a0b9c1732add059e0ca8f268037006c0b393a4993719b4175915c99270a6461094df17d52f4609b9466936f0d044dac269018925c65ee94df17591c9e5f285352529039607280eb00511c4e18d871286cf157c0958d6085f726dc4da828719f20bec4b8836717a243a466687271a9647bc60bc3172edd1c9e17d897106ce2f440f48a6d252a5bbc2a3828719f258a460b82991e0d0d9e4b8828719f20bec1b38d4b14da0d640d5816d193e1c9c693855d01764bb48e54727993633341ac86bb136e26d46498c9d202e20048a0958701b2037c3938d36993f35248998327182d326e976913c86cf33e45368367199a06ac969965b188e305c3368c9d2b5e599414c8d37194220044029073104e20bc9d7436783560d549698d49182e157c7988327053232748f583670662316607b8fd91fb525c617d82871a864c5c4b88bd102d233e4438884f220229b42418f8d18b125c64b88d4298331cec818961923212f4e2b184650b292de60d5835523952be69a58d192ba52b463c388908cd7102c9c586650cd659842e290152d3513a632b977085f72b442c58af905f613a45bc8d4b2ec6333419486fb278629b464e812b2ff606125bccad105f64d942744ad18b162be417d84e915a22f4257dc1ef28152b4619490f9199a057c19492d12c62352a36fc0ef28f640ca274cd4315f20a1c2748ccd0dbe24c45e846df8f3a213c88093170356442462c44e9a41e350a224c73309ba4ca217dc28705f615fc3a68cf908922bec36f8d4d2ec613a4667893117a51b7e57d828724c6333cb08904517a5112617d93170afe509c20b93bf109e315c62c42fb9a920a1c2248cf90e3e1d1436e8af91a865d8c66682fb17a248a406c8a6d29fe34dc60b887d18b21e0c36f8d27205e344a224c4490b16352c1438d490b1a48ec5e84ac3866e0c4a2c6c1cf03de02d2224cccd050e112467c8a6d035e157405d81c92202200c57c832906e20a648f64449999a35246a58ac31a4e162c5e88d4308ca158c57c832914da1b142af86e3035e1bfc69b91ed0ae20a641b88803100a4404896919303921c0c93380af0c72132c224458b850e33e2232c1750d8a15ec247858d229e5fb40f185410a8e1194871858b09e516360ba86c5091e16442c690e32ba6151cc10853895870a1c67c961115f10a1e1438b7a8d630ac49a385978d820c3a143c287158642d45e885970d62349c4b8ca6d2de65f3c42746b1850e1ac4a5e8d428d6325c42cb8d2714da194435891c092e32b4414385971a4e07b46a2874314da02ec4b84ad19586482c6a14ac39586485c1434ac38b2e349c1438ac314da33345e88b79297a2b425bccccd0176352457ed23d1d312b469428d4295872b4456182872eea352a561c5971a9229b46938ccd01763a64880884f2de6350a2b6c33321e90a1e5bd8ac30ada60641434ac395f22b0c14387410aca165c6938a6d17a2305c03993b11a6e5924a304ac39a922b0c2b685971a4e2f446a581ab0dba4d3c64d9496958715b4905828693c71ecc3c281088adb15b456182870e8215940f5940b0b2e349c53680bb1cb65f344f18e0295ef36146b94ad1a392352a2b6cd49050e2b0c568828703d6453c0d485971a4e1b749a7856c95a3462c6a54ac395f22b0ca398ccc95870a1c2cb8d271a961cfc53680bb292925c6693865101a65e0474b46b1af023522143c28716f5056618f8158850f2be46a182870d62165c6938a6d090625c254bd4fd092d25c62cb8d2715a229b405d93c302a6516ca7f849701a6391a358cd43050e2b44a0e95db05620cbc8ab92592446) (q (ReplayFast.packedGroup 6 0xc7460548638ac2142c2bb84a1291243644309445037a05c420746a1ae121b4c2828aea82e71144737413f8ac215dc5cd960b027e0e943fb95e702e5103e0d3834b8d8e34820b9c1bf081e46c209fc5610a1615dc250960b208624043608679218e349200dc50b06c605cc0f4801b0e8a04fc6aa8a7317ba0d641718ca902960d2c2fdc16d25e90d2e5cd8391224611c4285806f07da387468e94c10a0a34fc1da81d728990b8e1ac831d308a405cb138121100a131cb0588272d1504fe1b1801b0e8a448c238817303d21584285834b21d629d40b685fb05c6052c19881a31c3a53046a0813f18c517ee81796491a624dbc6a042e380360d8c0b981e90e8a0d2c8758cab0d1e15842858d1f0a0a0b8c35b86c1237e43347a9888885c7006c1b1817303d21d141a590eb1a3e157c655940b19b21a3c53a850b05c653046118d310532218c5688d328697448c23885610a162f7c506816d06962eb4922814b066219fc5cd81a322520e441f6889f17861864961434b8abe0c7434790f1114a202cac98ba0803705cc35085fb195209540b981e917ba0d8c1a5801b19ae34bc510c55d281517ee0b9850b0aee12841b186c5134a05b41a58a2102960cc42fd4a2183d228b412a8c0f1a522884766934b26de19b46634ecd8036330a694c31d23cd303e5db8bad2e0e200c6508bbb85322e42516c55f148a2834b82835528161fccbb98a37054e491a416c55f21e24b345dd46a18296142c2bb84a10d8a2694198816d0bf74dd48ac949286230c447fb401b8942142c4d286c5269645ac2fd866d0b22006c872839b22fa063c85b401b82da142c2bb84a12dea34a400d8aa921025ea21a5d2630b2205b4362963b2cb607a4b8598470ac2142c2bb866d05c6599cafb90ad27720af48669461031e32fc99a42e382da15842858577094234a4b7a82bd06960c4a0b9c6a105c605cc5808b0315aa5584aaa41738d420b8c19481731aaa47bc66b4173865205ccbb1970710060dc453a83dd8532308a0b9c3670abe1424194897b19b231b44bc94e324862edc33f81752c1629140908145029a3bb49bc97f903520894c3992a1197a01bc0b942e38d4220b41718b0115aa5c1c4018aad05324a42171c6a1145a335c0d7882d05c634bca25910110061e84415832906e20d8c1ee81ee94d3335c0d78ca91d9a3082171ca2d06520d8c41681ef05c632a4beb83372b0528b6350882d14d20d8c0f78329145a5c14b83882b10060dc41eec29902ea1b1482d83b30ac2142c2bb86ff222216441ee8c09181e11dcb1c80f91c5128b61b181ef19861b142b0850b0aee1bfc8888cc70b220f745f98477145929a6350836303de0b8c1b385610a1631b49df8c8709722faa516c0731c5120b64f38a2d0d420ca49d08a4514e629940d786e30abe5c14b8388030f2e0dc437f8a69142e15c441684cb233a23b2a05d66d2c9e200c33f910125c6582a516c9e70d424e845168a72a7db584466b4a31975a58446364a2d85c60d9c2b0850b145a4efc51884b9141d2886b838355281523b641394152c461312416c89f0f4a5c0a350c3632b6e07bcaca8745224620b46aa88ed1396273435048ed8d76272c58089cd037615842858577094232a4bdf970902ea19fca7f9489158a4fb2416ca2106c61d148918471105a54f447588ed0d4154f628483292bb654f4921867f1b720e2c350553dabb6274c350482daa7a2b1c5778b03063a468405d86dd09864414914882d01b203bcb1c8af2aa7b0ca42848367191e32ac05d92430cfe53fc34d8c9694430d8c3a281bb0a1653041758a211602272c6aa86bb02ea1a84a9e8ca90cfe5efcb844a2186c61d14ad6850b06c61d14a6082eb205e15840d895c1158e2c0c5108ae8ab8306ec194850906ce32ac921867f02ea54f2adbca7306c607bca7f836303de0bac4f388c706ce1a8451b55ad8a16530417595db0d41288618e8a20ab4b4264c32559586c6563691d81ee9e772a6c5d6836786521a3c1b3812b0a52381c79d8889105d561e353878aaae31cec89186a72de210cc6dc556f8dde12842bb86a7244210bc6dc55698d525112ab2c73b2ad155868a09704814f06ec05342e38a16557c0ba84a10aee1b1437f983d2c76482c472839b2dea0c5417182e52c15557e0a68900aa7f51dc9e9801f029d54f62b0850b094215dca22948927d9549e2b084a10aee40bc1cd9667091e4abc8059732aa2b128487293a90cf234a2888c50b0ac2164c0ba86c50dfe438cc1e963b04aa2f9c3548ac48dff1b1437f4999882a46c2350d22901d2038c0dd81750ac212842bb82b12e2e1a843548998a1d7157c0d5835922221b7433f960b024243aaa83c143023d53ee06c930a9ecf0d647b354e38abe5cd4b119110a20b157c880912d2f964412a6fc1ef236d535e3538db92c4a05342b2873b2de22bec0ee54c9829205b4a64927ea9970c642e254c982d205240a181912ff2089455445798af21b1cb4a54c79fb20bac91481bb0a1e506408f89011dd94c2e203930a8c630e341c7863093631ba439a86c502da143c83784a12556198434e89b0a9531ba42b48f012a9645fa8e9c4331ff92f9e5f391d2a94b07dc29284f105065edaa4bc67f05b9524e2b08b9b034645841f1808aa2df15748b753ed90c226664cc81a6867b157c19e41a7a0aa069c2e243118b22) (ReplayFast.packedGroup 6 0xc74034801b0df6279c5778ae9132e0614ac9880129fe48a441594fb15e501a655083630a16006c08b94df05be01a46558ad1175901a61b1850b0036045ca6f8069081b28341718a7485bf0d8c285801b022e537c0b88a91180a2b2a0b8c3630a16006ca6f82dc822f01a408b831d0652277208bc01b26ca01a451b806913ce04ac2848069003661dc2858561094215dc53a88c72ec629140dd899d10c605d433f86a3277a103cc13888880d3006cc3b850b0ac212842bb836300d24614817848f188a43948be839b03de4abc69c968f0d3a1c342219477081a4bc42e283bf284a0fe2034caa10036142c1b1806903de5684a6f82df022e05c45d28ad1191505c65d69351192d045e285836300d207bc00d91b50caa537cc3b8561094215dc322917922fe511486c842b2d1e05c408c93390d8e17fc19b811685bf2b1c16eca9b05c62c0a034c01b26ca01a419482dd05be0d2e65591ef18d90b7e2858561111a164c238806905ba05d400d9365082e61dc25084a90aee0b7c33f917f288a42aca44968f06964a3a16fd7bf0256142419493372e1220bc3cb879b099e424488087e720ba0a6414b81c305be59bc07f866707b1223603482dd065205d400d93650a161584beb864522f245fc1d3916d2cde01d444685911c511916bdf97d702561424194801b0df612a433f870d266e5c249de84c5105e4e1c3cb879b099e4244880905d0386347c07f864507b10b760ba801b30ee142c250857706c606ec377899d2532370c431840d0d46171436385ff158501a6034831d158d01a600d9365132e05d400d98770df6142c2b084a10aee06ec3779229133a4a646e18863081a19fc35185c5081e1b1c15382bb09e601a4bfc890102422b1c16e8ae51fb5265e5638b032c962b52232d16d1c39117e03a80771561029e285856128ee033c69c8996804305b493f401b80360084bc9801b014e15840b695a3308e30dc1b187450d8a58ec93f40a788be006c053445f82ea006c61b86550a161584250857706c61d148a786c52fda11940dc81b72c7613cc22f8495217a5f4419b8f10987b11dc90f4c0f989e084a366c5450d99104e98d841297a71be49c94bcd8b9255322d0c56b1f9d121e0198486872f172c1cb42c7858e16825a8c23d2e411c7623b871c954f1bd464f421985ce0862534c03116a125262108d14915f0ba4ae848a78ab2388a3dac0331c291e3e2e68e108997143ca3d41138dba157c1ac92ef115644b438189490aea06ac35d901f0996208420c88a7115e1ed40ea80f52202071c01a826f01265f6c0898f312f5a1e3a518c4172fa505ee282817a945b009cb924a2186c631324ddc417238110a62ad84289327576c995403b80765bb24a4c55f274d1cae19997788e0b4c6cab546cd8a7a26ea322c26f0c89168611c85a08d431734a8e45bda8921c52266c35b099904c609897a6879317b499141b18abe25aa053d793004306c4350801b014e1e8c1b18c370e8a15840b695a30b7a0f240108d2f19ae288465441b180360d8c61b87450042142c8c295a117a606c2350c363003630dc3a280a7231a008432a850b09421b3464486a08d9b142c00d95a1230a029c8c6802103630f2468e8d3f26ce3082053c021218a0d8c00d8c370e8a1b140d886cd014e008432a85610a1615dc25089cb1a5e335c2ae90f907925fb40ba914f03c613cc87381b714d22f34be890bc8d9b029c1b1801b186e1d1428581b117a600849f683c8814f0d8c00d8c370e8a590405341b180422c02053c01b186e029c1b1874524761c12053c363003630dc3a286cd06c6006c61b87450ac215dc25081b1014e596c336870580421a861e48d3f26de34ba1e4c02117b906c62b0850b036224bc1b1801b186e1d148c295a122721a843628863027e1fdc69c8ecf22da03c41e4905b218e51dc719978b01f2316a350c2910036142cad09139230a00845168561036224bc32a847106e2200440290731056209c8c98863027e19fc09086a1105e30f42678af526822a72010c01b00421e8c00d87050e5602d4607472b86c6006c61b8745004215840b495a30b7b333c1038201040a584c81094111291008600d80b5004216f454d8329178e264c401837105325e522dec01b004202d42b0850b230a2a6c5e184b92f290086518801b186e19542b0850b06c61d1479d97c1092a0f2cbe88ccf0b5e008410082050b7a192c553872b0a453cee2858bd294631c1400d80b51e762a6c1b38a309e77006c1b185610a1606c44978c3702ea558c8a7927f0a8e4584a3b8df91c9e03fc78396290e891c163829847003630dc32a85610a1612841b187450dea3cec0b695070d8a32244d295a32c7612541e0932a9e77006c87480b5230a18648ff4705803602d461b83631e761d1491d90230e0a034c626502386c6006c61b87450d9b142cad0955f05d61b3279dc01b016a44e479d4f538ac2599cc23857727523d4c36095f721593d4ec2385611736582c9d483a1290619e41a64eed89422e6cb05813f074a1fdca4193989d9b402c5534e6f8a12209c8c993bd2c464ffa692c32906e2200c4029101104e3f6cb119708980b0d6435d95892c560dac0908805180a582a690c6c726a9302e0dd85610a1615dc25082b102ea576c20786f724812c1686f8b0495a314240d5932d06b219fcbcf9022945b))) (q (ReplayFast.packedGroup 6 0x1fb4a2a93fd295a20fc0d482a70f5601a4a2980a799b24d9490b40698586054c35782ca8037006c03480e5014e20e451b40a788560ed41ac81cf01ca029c00d8069107240aa24ad5a300410ed621580e5014e006c034883918da06bcaaa91ef11560c5c880944b076a2e9c4a989552edd0ed641c83b5175a258cbb74465991e4dbc64b442b803601a441c80e505ba4a0465542e385ba1eb45d642dd8e7632aa072c0e505c60b7407280a72c96291216ec0e5014e01a400d964b05ba142c2b084a10aee2edc5f281e90caa4614ab384711986119466342dd80d205b416e80e52c96029c00d88390ac22edc4bd897903d2568ca6495fa85bb0394b2580a700d2006c26583b5176e25e40b481e924fd039600d92d30ac203940d581cf063a029c00d86fb0a160b7466c83551386405c33f880322fe44040908fda81cb0394034801b0ac229d4506840d8e762f92072c06900361584072840d0cf610acb24440d803601a4072840d092a4b4c5ef44958a161584250857717ca07a439d86551a623504238846581761a6c3838ecd1c9d1036817842b2309039600d80690a16103423280e512422f7c48f873b1361039600d80690ac22f940b481e90e76568c4e989d12bf6050c07296ee88cb5304ad0842b8e7607a45ef440d80d2006c1b1840d085612545ef873b120910ae0f484950ca91036175801b00d2132c206806902da0bac00d81e926ca274493f440d8a1615845ef891f0e761ba483790ab0d3a326c39886c3202a1c621dac50b07160bac681937d0e1a530216fc48d03bb1714332870482e34c745cd40a7814e006c034883925a207741da806900360b7c0b6850b0aee128495b899d25a231140b888390df610344e989d11a6217149b78d41077a1234332935e876b01a400d82df02da142c2bb84a1256e2674622856102e2029c41c86fb06c62eb448f8a0d12422f1c18e85c504b6061493b80d32b26200c88091090352425c1528e5c85bf029c00d806910720b7c96881dc85bf05c400d806910721bec1da82df081b0b8c647855d24b90b7e0b880a717862f1c24082de876b006c0b892d1014e01a441c8cab17be34c40d5944b2202200c1ee8ca082e3006c377806902e243948be848f205e050c92d870d2a4e5ec42a28dc282e3029c00d92d105ba01a426586ef107212840b8840d05c60d644b38963190e4e6464b83b508f6037c45087b30f6e20c4458930e881b029c00d92d105ba01a426586ef0942247c4908bc327322f2c23d82df8c2e186423242dd803601a441c81dd881a28da0b8c06900364b4426580a70dde1bec25089d313a229d468f8bdf2732350423d8922814f43a4034c17106520b7456880a705be2f1c034801b2c4a053435385612ec62edc816850b22f207741b181ef141a195433d80bb08e21a6c5e542df82e20ca416e8ad1014e247cbb18bb70036191403440a782e20b74bb180a70d76006c37d8a45030a0a5c69242dd82e2006c034962502420d8c330842b05ba0b7a215c0690036561c53a8171003601a4b1281210cc2561c698855d085633648b987a7105206bc19492a100de1e942b0850b0d4e45e41c88075262a59bc6a0848d225e1814476442bac4a05342b0850b0d4e45e42508577205a06ec2154661803601a4ab886a722fa347c0b883292c4a048437d8a7500ea05fc3cb91011fb51916c3b932f2c4a0534353850b0ac212842bb902d2ade40540df90ad0d8e0f1cafc446586223c82053c01b00d2158428586a722f258940a684a10aee06ec81680a70857425c84d81dc82e3220c1b1801b00d25894090817115360b747b38b0285bb55c4a6b4171803601a4ac38b032c4a04840b88aef0aba4f0c56a91a72aa905c600d80692b0e2c0c053811795aa220c8f740a7837655ba034c01b06c61584053811715f61cec0348ac7175a32ac1948ad0822f05c41948069003661dc4b1811700d2158400d84a10aee1bbc0dd8549014e258c62298770a1605d44ce92b70b8a18d41a74171958e01a600d83630ac2029c0b88afb0e760c7403486fb05ba04ac16f9131178e061405f81c32202200cac98a0c82e3029c18e806902e21424232842b0c8a5d8c6618a4501765efcbeb8175277a1b7c33f869b198d1916095831d1a6229d466c855d035e489495087a10f4a1e9c880882b1052200c03780bb0aba0c7428597d711da328430280f92b3640f46a0446582e204ac2848561014e0c7400d8c4500d261dc28584a10aee06ec37784e308ca370c0ba92b7133a069c15394890cfe50349de4465837604ac18e8c45094227446988a750176070c3d287e9232652440ad92b7133a069c1539497291105c6034801b30ee23ac0b89565132d05c64f38aef063a006c37d8185052e564c403922929fe1e1406c91c315e5045eab2834a814f05c40348117190e323c0538465146e3d4405d8de489c71cec27142df8a120ca45ef8d31035645ba0b8c2df022e01a400d850b06c6029c23281ef236e10340b89131178e44945e1442ba6ca006a16fc11702560ca40348fa30036029c16f81712ec610acb378a451792330a215c561094215dc37781bb0a921bec28594ff20d61254055818524ee363216fc01b30ee55920b8c12b065234c4a138a74822f2b1c0b88ac700d23e8c00d98770a16158408b873b0dd2164c83784951bf61a743308734822f) (q (ReplayFast.packedGroup 6 0xa947d0417f80d232aa08bc117013204d69688a74822f045c1b180b3039e07bc00d82fb0132159409a817f0a224614ab391b71a623504581812d187905fe4cf89a11832347a09ac09906c602cc0e781ef07960234968845f1bf1045e1b180b3039e07bc00d82fb013201a416e92d112bd02ce0598117026a2edc1ab801b05f615641718a0c826b01a40598117026a2eb450681d302fe2f1c05d80d3066239f20e9c0b3022e0c9c5c8417f826a02cc08b891f124201a45d69465013104d6059811706c607bc09a8bc3141a46145e380bb01a6288209ac0b3022e04d454d9763176d04d600d82fb0166045c54d8329013201a40598117175a04b42ac925303524a8403c8b90822f045c0e981350e3e0cf40bf41d3862e5ee40e9433da3de25e44bd934682ff01a41a5896712c6305a09ad0e9022f045cbb18135148a05fc14c8bf282ff25dc00d817f05f50b8e04c86fb030a22a436c8529055756f44004117822e04d609a93c3013104d600d82fb0cce026437d8069030a28dc14b896102fd02ce04c92d3026a02ca0e9d6ef253e5dba09ac13517be274c4e89346826b026403482e2816729d400d82fb07ba2c0c4e7817e81330cf41b28359022606ac35d8573076a12742ac84e31196233c0598a470dce133495f913d10fe208488087f502c6059404c917328060cfc09a82611e9d02ce034833d06ca044c2718a3906b20ed4b7289e90662233c465855903560ce41588c6114320a4c0e9919123960c9c0b18165026a02cc8308fbf0eb21a0c3ad82aa89c70cf41b284af86b206ac1da8559022622a21b2c36517ba138c1b28bdd06ca43141b2833d095e1c7c582976319ad12be0dd922929fe038c06c801b05f6156427d8365067a1aec2c68c610e0a27a44658a1914d604b433082930d061a441b88801100620148a091012096209c8c99415249e070c25792870c121c8c01c80bf0cb22112382c36518c2006c17d855909f60cf435d959901720dc42158803100a201c8808823104e1e147ed86d70216041c090812d09561814238806f07aa4b944778af52c862bac57885110801163600d82fb06ca0cf438f806906c62b240a9812d1dc10d962c6833d09c61c1419383650e625eb41ab8b888e63006c5c64365867a16342718705064e0c5c0b685130dba157c35d806900362e3427d868d2f5a1b0c8948a2506ca0484451860503461e1c41e806f095a0e445d682b1244628145f180b9021e11c41e783f917151c1600d90f705f5138e19e871f06c607a48a684e28d8713ec34684b08ccb0c9c546458d867a006c17d90f7064e5df4556440d862e0c2a19ec33d0b1a29ca19ec58d076a103433286c30d8a0cf452246c38b1a29d219ec1ab0d1a0d5478a833d13862264153831720e622b41874665881a02d40e783b50d1a163427d806906c61994361970b146d1b0e51d8331056205b450d8a2b061e0c9c14986b70855199e0348ac6881b0ed4346858d0036103433286c3141919961da977d13ce16362c687310b1a19941da870500d215646548667066206ac66b8c2106aa2de41938c592a9d1c162c68665076a1c140d581cf0ab201a41b18ca90562311cb858c61054a1e7c781910103fe200c0bf8371064e2aba382c6650b1a06ac1da8559184a318419396830f3d163633283b50e6a1c143cd829917e61e6c1b1858d09f6311c649479b8e6a06ac1b1858d0a2615d43d9816d0f4e2fcc4bb879a8f6706ac1b1858d0a2615d40348c4702da1e9c4b0879b17d51c1633283b50e6a3364acc83b50cca13ec0d5868d221a04841b1858d0a26073c034816d0f4e34c43a2902f298232ac2fd833105625ae47e38705054a03c41938ea901be304a3d3c4fb0d1a44340908559220e512c40187810f4a1eac1b8883b114a0c5c25698230346106c7e5479b8d1a0c9c3cd84fb0d1a443409a8559093a0dc4215880110061af435c904b225a12b4c11861d0ba221123cdc3270c1637a41b847358d1a156478a8b7f22be226407a8d588e0b49ac2154665876a10343328bdd0e0a1cc614c8c208e0b199c28981e9252a14d42ca84710a8e5bbcb14958a8ccf2c044e4817e8ccb10341da86670e0a1cc45dd86670e0a2edc5c886651e291cc61da840d0cce1c1427d8c4712e11c16346801b0d8707a4b3983311ac1199ebbe8a9b2efa006c91d866705322ab2333cad51e2a47b4332c8a5064e4512330d11509a6477a322c56309c71d145f2440d881a0d8c3a2872717bd10ae62086d2881b0ed46aa977d160505fe194812d0ab213ec926837109a605740b08803100a477c880904b2326418c34881c3114e05fc1e989b880d3006c03482cba0a60bea034c069063a006c16540a794ee480c5244069881a01a400d82fb239a20fc3d5869509f60b0ca5680a6881b01a400d82fb09f6156409b8695063a4ff415394550352514a034c01b05f6473441d889f107e1eac2ac813700d2493c9008a7280d30c7400d82cb00d10ed600d82fa80d301a400d82fb09f6156434a91cd28aa53cca56883b0a5202ec44f8d31240234bc1da936517650ed62b284e3178d01a618e801b00d20b2e35d80e5a6620bea034c563063a006c03482fb09f6156409b8695239a51549fe94ad107606a429482a7113e4804072945319b210345db40e597ba43a466b4069863a0b0c00d82fb09f6156409b8695239a) (ReplayFast.packedGroup 6 0x56645f183711f1a0c5c23e84850e450396053871f016616cc0728199064e073400d8a1517e20a5c89e41cd86625ee400d83631fb25f0c9e182b124b20bac3a395eb142a09e436685fb01720a5cc018e78833303942d9871f00360d8c0cc81cd003647bc4ba41cd81ca0d8c00d871f0b660cc40cc851b10725ee4366801b0d7647bc5f88a43039a332c14992ed09f6201440388270f0a1b5c348860b1975066619897b902823f64be193c30562496417587472bd609e413f93790d9a17ec7d48f91008a010412f82611cc1039600d86610d7647bc0b4801b067a1aec2d9801b03763f64be184c301b21bbc6e180e517d228546069331052e564c60a8807298e1e148e18c0681cb1bbc7ec82eb02d2006c1498371100a209c0728a35266226bc5368a5b2a0e15a4b33934481cb0a4c1b888070f0a201441388030fce44040dd86ef1b865f0c07180d91fb20bac0b49013003602e40e1810702160484037807708e2047c271819905b6039439a8c852e5e51e420042db83761bbc6e197c301b23f6417581690afa1284a638f010cce26742b487350cfe103c10482a705b5138e1b88803220202e40e18121100e1e140b4801b09c61a442878c85266234422d9c5b3064e2f8a2d9c01b0e3e16cc19883630cb116ce00d85b30cc30c741938be88b671aec0b4801b23de16cc19ec97512e631ac9988ccb29922fc400d93311996290c14c8371100620144039101104e1e144d78cbb21ca3304a2581a903ca0364077833c8b670d8c11484c3af8603647ec801b098616cc1b886cf21ee29b414c8c148b67006ca1b8803100a19848968827082e44a49de84fb1a89130e0b490130376130c2e097b91b864f7c29993a88987143cbe180e301b23f6417581bb0afa006ca6394191b2e16cc299834d054e19841b886cf0dba130c51a8a1524021a3c44f87e9104e596416d44c38dba006c14c8be9181a301c90091a11132130ca2c46cfa83a29c2330c01b1b2e200c4039101225a1e1433086cf146a480453846cf8036365c39a9201183a34f43678d2c8e6b006c64a8be90d9e3232330cd970a521b740e4904114e116ce17590cd0b5616cc2dc89988283050415992d88c13386c0798ea4814f02cc053860905e6198450b82f110e221643c4880b109e4404179855302d23e3414b879f08fa12141b881a9062e079406c872389c61454600466185e6286c43888590f12202c42791010aa605a47c682970f3e11f4242837103520c5c0f280d901de138c28a8d0e8c13006c53780b3014e182417882eb02d2006c1b1866106621b1492397b924160ad436687230dd22be4b6496190e63084417f472386625ee417882eb02d21b1490580110d9a344c1139247056a311c4ae8547067e462431981e5042209e4a968f468d071a348af4661814e02e4059860900360d8c12a895d0cc21a0c17d94f319451c163578fb68d9b0cc40b481470282483c01093792ff213b40c7806c8d2305a40b5905100de021481b81068b1b06ec9bd451b8e8e3f5a053c0b306c6163411480a687bb29d4bf98c22814f05a400d8363014e25742a3825503ca0cc43328d12814f146c438884f225a440442685530ade006c1b18747014e0cc41ee8a4914ee286c0d791732806495c37192a3064e048453687030cfe372428791810ffe106469843ddafe621c442791010aa614045fb8c2522e6495c75792a302420f740c140a78a3621c4427912d0aa6029cbf98bf717de5b1c612451b8a3628acacc929717c51a0e0dd86f51b8619a47ec82eb2f8615f4250850f0ad250643338f010a921a7498286cc8ccf3f6417597c30a1e15a4a0c917e8b1b02cc2c6816900360d8c30486610662344c114895d0a8e0794332c28515f1198600d836304aa257433082fb003619740d79455194519860b486c52c760bc417594c90a1e52a232ec01b19a119663a58fd68c13006c6a8458d8036317c28dc01b06c608a490d44e381724e140e144cf8be2088c425865c827b00f409e44cd84be098477493c11c9d12be3658fb088bf02e4531445d81a6159ca5340a7814e28ea1eecd310cfe47921dac56724890d9665f8610867f1bcc299986d0a1e052ca65433d948633148e18cc085c7159c8c0921d29161b04a8a42ab8abe480a0e9d181211902ce05982ab03a6279c43888591016213c8808553157a0a5c3cf837103561992155c1d300362aec4f28a9901720a5c0d5835923961b6428d82aa83a7006c1b181d30aa621c48a1884f2202045c55a89df1c061e7a0e9c01b06c607dc55d89e5052e44f489c8ad2816702cc2a98871109e44040e980b310e2213c880855305c6279c19e965b0cae19b4579851d15350cf655f896b153d0b8e00d836303ee44e457f82dd8aa621c4427910103a72af44f38135a2e22b5208bc01b23d502ce00d8afe813305342b3968680d320044018805105644b44138f2f08ba130c26791be803701a400d813514da156408b80b301321bec0c28a4506b206ac37384cd227a44043fa8d4880d301a404c80b3022e006c09a8a6d06b25b9437d818503a6034c9308e8083a72324463946513cd01a609a8069146d05fe2ac855d1a4d04d605984af022f02649698a7501324b4c08b80b30356026437d801b05f633642ac83551151045e08b832701324b446114117813204d408b809906c64b440bf83312b32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29e05382db0036029c5eb411783e64dfa053c0a7008e05e400d836302ea5d640d485450a8e045c2a98871109e44040ae86ff208a08a4175932f05e64424b6492490392302417d80af074a16820aec11706c6006c02381792eb206a4498801b06c61d2c43888591016213c8808553008e0ca40e483710986103a08bc3630036011c0bc97590a8e05d4498832906ce1bfc822822905d64cbcb64865d2be60dc408b8803302a0bea08bcc45008e0ca400d8371100a464c4138d17250e306a089c04d0885029e0898117014e2eb4089811702ba029e12a887110b2202c42791010aa6011c194817900360d8c053816106e21b149a586ff208a05d4bac963b0cc60bac0d481b92492071c0e4825d05f60484057836b24aa4264a178c3082c3011c0bc801b06c6529208bc113008e0ca408b8161228e06b4ab68bb0835b044c08b816102bb011c7ea815c82c3011c19480a70695045e19c8117175a0576023811310e221644058851109e1f9c88085530652501c09581d52b7e32840ae8161275650540e181ad0d0a093c0168be304d60b640ff82af0fca245c3ae4117808e05e408b41138036328c10f82550036044c5eb934b0cda0bac33186570d8a011c0bc801b06c605d4bac963b0352515417d836b138e3174af9804702561424194801b06e21c4c848880110062014268882b220250540e385191a2e34ec1ea8454843f087c023817900360d8c4988bd686d71a8caa5436786c6006c02381791262087e023801b1aa25d8c66841d590e2213c88085532356011a089c01b06c61d3402381790226095479390e303e5044e00d8113008d073666980b51769066618a8f8505c208ac7b6411382265d8c65383671aa5044e1b1801b008e05e40898cd31aa644c44988bd88227011c0bc801b06c60d9c6358ca7022624c45d540b38cfe1a9c45982fa814f21c442791010aa6011c194817900360d8ca03812b02b6087a023c0a70166011c00d836303ea0664438884d20e6140420084eb214244ac18b832702b607341ee40b3808e006c1b181f5098e02d40cc836b03aa02cc0b68331039a2fd41938a60898f011c1b58a0917125fcc05344c58ad653c2261c26104de09ac7ce8ffd1eda57d42f2974086d70dac0ea80a710e2213c880855301660d8c20081ab06b2130c11482f30f3e05b4198913f1435130e1b5840106b2029c43881ab06720754161885910162144413884f2202154c28080b300360d8c3a693db039200d40b68331227e0ac493584c3064e308a261c3711f821b4c88c868d10ad0db633f868d248a0bea1b5c0a710e22164405836306d608a417986d9142d0dae0ea80a710e22164405884d2282011c059836b06da0c5c1939119172258fc0b6913f1845103e631914318710f761b181f5016a28620eac0a70a0207541ee8d2921410f7620783dd18d907560ea840f87ba02cc0b680a710e221644058851104e213c8258501063a409c8e6840f2cda4f6c1ac812109860bec28791cf0ad219fc25d86d307161adcb1d94a919b1130e00d8363232a0d8c1ee80a7204e103c1ac887110b2202cb368ca1063a214441380b300361d1ca988cdb1e4e3f5c347819516721312207c0a710e2213c82591cd063a0f74059816d10a2209c8969101109a45042a98501008e006c1b182fb0a1e130caaa96c722e6103c0908569239e12ec33f838b0da61adcb1d94a917bd130e0238bb6881f46545f043dd881e0f7420081ab014e21c442791010aa60d8c7e682f30f3e285a207c3dd0802011c00d83630e9a498c207835903ea3caa207c363195a07d405a43dd880202cc0b680a710e221444138501063a414c9ed812107ba0bec2878569239e12ec33f838b0da61adcb1d94a903310f76200801b06c61d3493180a7204e0d641ee4401814e011c16dcba105e62e420eac0471759029e053871f0331029e053801b14dd03966a686690ad64054816961917a6594a053c0e5008e006c1b181f50166029c0b683310332073637496992151066600d8363008e07d400d83632b2d029e023801b06c607d40cc80b501ca029c0598cd306aa0cc46488c1c83330394023801b06c607d40598331171e0c9c78940e5814e011c00d836303ea02cc07281ab033209549a5965f0cba0d540e6954e833302d400d83631966354c6538cd520a6351c287801b20a6351c2b4831d035643ec1b5964f098e13444008803100a19fc839910125164df48bf81d528960e440908d31038645f407b80f307b2346a053c04700360d8c0fa80a701ca006c0cc965f05b50e7e1528f06867b12ac17d42db8dde4d2c78396291d36073606f96548333006c0cc8299183d066600d83630e960a9478740e58036011c5eb40a786c6486c5ed80b51aa5011e05980a701ca06640238553228629120ccd7f3008e154c8a18bf2808f011c9e181bb008e1bbc6e1819910e2214441385010d760d8c11482db05e64ef4507867f2662199c5364047833221c44288827109e44b42a98501039a0cf41f08fd905d605a436e96bb11e6481c33f8a6d0a1e052c9228533268a011c2fd433d94320bcc63041cd839a0b6e18e8327141d073600d8fd905d65f0c0dd86bb02d24ef433f94170a1e2184a8381cd1432233451c89af26f6506452f90cd073e12fa0e6c68f146d0666be180d91fb25fcc43888590f12202c427910102d2) (ReplayFast.packedGroup 6 0x29c57f417f83aa029e0b0811702fe06dc0dc9309043e1d04a5e80a70e8252f42b2850b2982070a0ffc50b2a7d070e4f38af30172037c74793cd1d6106e60db81b9038607fc65481ed09f319446478a370c7e26ea0ffc1c3195228dc0ff95af0d0907fe0f685130ac6165423895a1038632a451b8c970dba02e406f91050f026104c1841c38386414c14341c3838607b406998430356299453980bf03fe5a7ca4e41c383da144c2b1859508e2568427c8a731a7e02e406f95013062048403781c31d8e042227cc1ed230a51a452e85052b7646820dcc1b9158d138eaf389c1260e0b2e22e8c0283732c04a3489e6836f06dc3a094bd037208a454841b9837206da10fc741297a2784a4a41b98e8252f405394bd0a1646e454d41b7837206dc165821f19521abc32895af2826323a10fc4e3043e2f72271c1b709c60a1a165c1b7059607b428995a105d6517c5d642cb850e07b428995a105d6138c27c41b7836e1944c2384f901a6517c5e381cd817e07320dbc4cb0596611c5d68963298a5bbc0db9378859707b48c29847059613e6a2f8bdc8597157c36e945f1786141435d868f03bb186451241b983720772157cb010c7e2bba0eecac7050e156409b86c3160106e60dc865113c2034c5808aef039b18fc74441b9958e142c54d8b0113ce07ac34791852b422ba4579834b155905fe0b08117039a146c0dc81dd02fe0bec00d8c7d05b606ac09b904683bb0abc16d80d31c9e0b6c069801b1d1e164452982db01a63a1428585650aee128400d898f131633ac27c8f5d26de05b44ce9507188a599c95b81dd19e506e60dc801b059631f20dcc01b18fa146c157801b14a6142c2bb80b90b6646d432a8e4f086a06e422e45b38172569428585770b66007c22e86590dd61bbc9e982c10f2916ce7478e630b661c34b058e8d03220b4c73e45b3854a300a28dc51b01a60b6c3a28e8e8a37006c3a28d010b66144c99485632a2e5694265851b1eda02e4747843b019a3ff404f97648d0b48140d8451b8356006c5178a5506ce146c51e45b38356006c4718ac111c22b8c35d868f0abe1b7488b9129159a228c3d4883d239a2b7c28581c7269e04842d98ada8ccf341431f8cea839b05840e682ae8cc3338c1c98cea85b7006cb4641cd839a0bec00d82db177d19766019435285242220e6c65d2c3e006c0e68bbe8cbb07a40d64659a4ee007c22e86eb0dde1c1c16087288b83425c32742f38a1615942bb801f08ba1c1c86c4161822e05846a882d905e62c0a214c63f1d2d0bce65594bd05e61abc14381ed026e1a5453a80b91d76396400f94a085e732ac0f694bd0a260bcc53a8d55036207fc69881b10f5622943d0855f0caa11c4ad081cf1a8260ac34793730e010bce05c8a7483ff18fc21441b98e0e36e20b0ccab022e35440ff82d905e60a1c2e094bd037205845f041b9a97a1a5409b81610371170609b855915b247340d7883f0f56072c05c89ea85e70b645818bdf297a611ca2f41ff85b207fc85a8bde83ff606454f411783fe045c6188c5d18aa061208bcc5d05e6045a27cc1ab003632d457b8cea827f4acc671411783fe04fc631811703da1704143855918c2148c61684f92d3e12c22e0cc6103da1584289857703fe148c1e59501024260c4199816d0abe12840d581c70f562294894867f302242642e0942520e117065f1954900c63be208bcac7027e06ac63088d711b2157c36e81170d1e1c041ad88a3156a1ea441e91cd050e142c4ed944b038e2ae409085b3a1ca240477644e3826e1564361413f89c6006c16c8745055e341400d813f1a02006c1b38cb4827f157c09f82fb026e1b0a09fc1ab0036158461b813f0a37146c2e08a4a827f30dc0d5813f0ac2146c2e085b2827f30dc28981ab298240bcc2385610036146428d819112fa04fa2e0c4a10a2615dc0b692b70ac214640c893a90b823d4a2d9c01b19ba1a3c902944a8a3714642828317234114662af868f225207cc451812122910d9e6c2970483ff0d9c0ff44ebae522102207c179081d138e00d8c7c892b006c62144018036294a1eec01b196907fe0ff83dd0802125465144c786ea130e1b98f26892b07fc1ee840108870e7c6a7440f850e054c0968eda880310045d68401073e2f72200c401195207ac8a781a9081e47c4143440f83d6453428598390a4510061cf8c6087bb07fc00d8c7d07ba006c9928d0487bb006c6408d09073f1a3c0958e0711121e5c99b41ff83fe0d9e1798c5c8697417c699430fa8aa0a1a179c6fb03090b6e35d801b1316263c63e976f062e4cc216cc01b1a0d07360f494bd0036262c4c781cc855f006c570422983d63c9a0ffc01b188607fc49e8abb12761cac5cf41ff98c207fc5d0801b1886087e874816083ff006c6218abf151e2acc0f585230a0a51ac5f141f38a1e05b49d4917f0d8219e418741d5803633fa0e6c169229a12520dcd19f105906b600d8bbe82c307b4199816d28be611c51641178d1e011a053d07d050d011e2af91d88037011c194801b10e22164405887d06e1006e08b8047014e0d8c00d8179039e07cc11495f3073d057605c8a6e822f029c00d804702f20d8c0e781f3016a06ac630815d0aa621c4427811722021e7c90d945a82bb045c00d80a7008e05e41b181cf03e60ca487c921b0399045e053801b008e05e41b181cf022d)) (q (ReplayFast.packedGroup 6 0x201e20e85cb2a251ece04a80930f6520062bf849b1fe6040420f8a648fdb178c9ab47e9883e10747fe98091fd51f9e20f8b708f8702f45b847b78d7610aa3d9cf251d611ea620f84211fe61e9e1f68fea833306645be46b784f23e120ccc1990d6e034c37d85650dde1c5c74781850e3217848448f9d04ca3db4c02942d1aba3f5c76d8e2f02fa21544f0479584f23ffc3978f848f0317648d78f848eb30a0c758473593fe2dac03a8a86879b024c07980c083330f345be8f2703d61cd47dc8fe303322d5c5b18357170906660ba985d2ba6438c362828504aa0c4c0cc8b248e6b3c9c0f58b5716c63f8c1ab8b8530ba09f4ae9433b820603f4082833a879b1adc39a875916a6159457d8b6325a62c543ca8a872c222d6c5a697690a520f323acc6b70f021d6439a8b150f4e1ea430b957d1fed1ea62b296491fc61ea41ad8b568f532d6c5018b7724f22ca23d3ca7f17aa2a2a3cdc2651d1d1e063ac8b550f022c4a3c3c11717c51d6e13d8f848e6b1d6c39a87868f2b1f0c5a5835b16c91e1e5ab8b1516c627fc5c291670f0b0a6459247358d6e4b4c3ad8b5516261cd45b0475b8eb61d6435b94bd16aa1e065ea8b808eb71adca5e8b128eb3472435b473586aa3f8a389c49b1fe51c06aef832f04a91ade32886b68d9b0cbc7eb46b78d6e3ff2361c6cd0d86537468346cd977e2f7c1ab8bb68d870d641ad8cb486773ac419d8e8e8d6f2cd4348cb710c7e2e0a32cc27b255117067218e5109563962295cdb908661952271c5ab0b7219320e5c5591e5220fc41d87ab113e072c2949206881f007ca0442f3893a229c98b852a8233144c08c42c599621a3465b411982d24a6a08bcd771ffa461cbb240a7858a04640538179022e0bcc69c93331d1e02e451b42f39db604b4179840f0d9a28d405c8e8f01a6439438042f3803631ec3668c78858b04640db80a7022e05e40958edb02a615a469c93331d1e02e416282f32bfe1ada179cd770e2a1c6452190c90c663b52162ce8f0ad237646ed8c372246142cad28f6d295609c41328ffd1f3a50a484495f5085a1bbc94c867d03de0d141b98691058a3f2208cc119036e328c00d874118f9053e0a788332be107feb3e8f228233029c09581b702f2045c08c865905e6054c14384e303fd0bce08b80a702f204ac0db81190cb215a41798d392666170436187090e1a57fca1a95f50e2607c4391cf071c9e09ac77447138ad205e489c81bb06ee0d34a4484dd09be30a498f46c3984e300cb6986778dde18ca2e0c117014e06dc08c8179025619641ba837925d10bce2b48179025619642718ec905e63b5c386925514b24264722826b1d7d0bce136826f04c63afc1798e4489c704ac1bc8eb4823304ac0bc811902a60bec27181ff9d9217040ff8ed68b8309b413782631d7e5b9c179d75f1d8907fe38686951db1046609581792b4a0bcc0ff811909c6300a2d9cf2325963ba208cc50b094215942bb87090e1a50a46dc90d9023210bc2e044e38e820a920ffd60b0e1a16ca0dbc6c303fe029c271840f022e05e433b8a3501723a3c0698701036e4392380ca3502f2321403a8e2f0db3010498980cc8cef448cad28f6d0d9a34e49998e8f04e2099433b8ffd1f3a36e4367c62b260d1b36ad28f6d22462e6c33b8e8f27a6034a33bc0b9017e09c48e98a3283ff1b0c27180a7022e006c63d8179003628bc33b80b91db63a3c09680d318f2158c0ff46c3822e029c0bc84e302563b6c36184428d6f1adc7b646c39a72054c61b91232b4a11c47b693330cee52ac747837304e20994ac18ffd1f3a0b4c328842d0c5624a480046779a72006c9998e8f0172294a271c117014e138c3a14659803629440fb80b91d6a06dc72744e38e8a05e42718153050e1abc096865889c71d140bc85610a16569433b8d392666138c32e83790d85138e0bc87450cee34e499995a509c61b0e32a84710a1615847748e4f04e25a249c3862b28521932271d5a50a1615dc1bc859109c6300ca1a94450fc519dead2850b0ac215dcb0590cd2bce19dc33c9307294e300cbc194b68cb356bc76c45b39d7e3b5c1388e44861f50a49cd41d5846a3d0a0dbcd39266505feaac8213009e06720b0d4bb02bb447410940a7814e328c2d981d502fe05740db82870ad205820dbc1ab260505860db821f036e045c0b080a702fe07542d9815d061e0ccc769835b19a10c3e19981ab0dde0c3c98182870a1e19641908a14861f0ccc18780d31d1e393c1bc8e710d830a5460d430f83560c3c2b586ef0a1e087c26586590d861b0472746c3819a027c04e834e8d833a3c731837905a6300c386938882bb029c0ae81168d6f082450a46919fae3d641bc826b1f4116ce0bf81b7014e2f5c0b6833303ce16ca32ccdbf08ba39f22d9d0b502de078cb938aa883ab0754053851b8e863c9a28cc209052a3b920eac0a703aa365c08b816102fe06dc0dc81ab08be07243d588a50a3228d4538868f225114660538161022e353c0d586dd269e51a464641d582c2029c0bf81b7037206ac0ea8a3514e2515419982870ace14620eac11702c2029c0bf81b7037206ac05c81d5050e15640e487ab114a24d4a798ca483ab045c053817f036e06e42b381d5194a087c60e820906420a54b68421f8a1e4264bb0981083ab045c053816128d2328a0e1c6c712d106e60f38bd6836f) (q (ReplayFast.packedGroup 6 0x3fdc7f585f91ef90cee7fe80c11c5e3ee419d98710c4e3fcc2ee82811f0a366c7fb84032a322d422eecfff20fe1772313ce2f0122105c21a8feb0bba3ffc1408f851d66366c7fb45dd9fd617447178091082e366c7fb824f07db5bdcb7483adad5654d219dcfb91c5e0cec7f9810513fd0cee7fe80c11c5e3ee40488417086a3fac2e88d9b1fee093cb7b90932dd106667dc8d3706fa310a0c5c5df0f8d03067178fb90122105c7b68031048203040c58e8f295603fc06587770fba3dfa0c5cfb91eda09040188417087610fc7f98feb020a175c1e8895b072a4cf440c876f1ef201ec758805911d5030604884171f723ff47b685d304da38bc0188241124a1f043b1954d1ffe1ee4845909d03163ac402b8df101823e720c5cf6d1f7209b47178241006224943dc909d050a400c7c240c1850208747c2409183160304a6780910316034c74787b31eda06647f9833b075a3fdc59a82651f3a09d475880f7100e3fac2f193691ffe40d422889fa875b06647f9833b07963db4048818b0182034c74787b30bb20eb48448feb1f3a09941f64421a2a6215a1f6c5d7083a228219dc0c101a63a3c3f48b70833327fc0c58f6d0ca203040cc857f09360fb47f580d31d1e2cd413280bd1f3a42242f08c452002349c79384ab1db6010c0c78efd29b25c62048c0c101220114a66818a81233ee4060818b1eda02447f980d31d1e52ac01b833b1fd60eb4c048ff707961e3c12194710f7e1f047ff8777109242e4807888286773db401b833b0316175c20e88a701960f2c3ba87bd0f0102467b68fb90182062c0cc857f01223a3ca55803708420f2c1fa8ff70b9a22b2210c1990182062c0489809107e3faa1f8c19503ed03060c58e2f0182034c74783f11fe6108443e865e87e3062c06085e50ca2193c31383f110ee471484c43f187e2062c06085e526d206642bf84970c9e18a4a7e88010796256428b8ff701a63a3c717936b0a2a2cd42ee88db0d6d17760698e8f13c238bc05e8073163d03061f88e2f031606647b685dd1fe6034c74787b310620f2c0608feb0bae218a31cc45116e917767178f6d00620fc40c580d31d1e20041e580c11fd6175c3ca826511963e742f085d904ea40047fb93c71d625c8c3b487bb10225cfc34a8396884342347f5841d07a22d9a1f8c6391c5d062e7fe80d31d1e1f9c3f580d31d1e3ff40cc857f03163d6c7fb85c907e23db4022950d1fd600e42108903163e059c1e588a904d235747ce85e904e6400438a8f8516e617bc31d86811089059e046808b00c63e1411d816687e306642bf818b1eb63fdc0698e8f1ffa09c41f883cb0f520fb44548fea831717740698e8f1c5e3ff40c58eb101e627e4210865fa0fe3faa0c5ce2f0fd6062c7fb865f047a1ada32fc80107963ff40c58ff70b9206642bf945d1ffe54d443288470bda186c24b844f0cbd20060cc83f18afe126a0c5c5dd1c5e1fac0698e8f1ffa06646ec8ddb04f220047c283eb07e23fac21089f9163e01cc11c8f2715023f5c0c597ba8bbb034c7478e2f1ffa066440087eb01a63a3c7fe83cb0bba21847f547e78fce3fca3f5cfb901a63a3c7fe87eb1fe60cec20f89f88fd718e471780d31d1e3ff47dc826f033215fc59787a9093518e60698e8f1f7203fc4ff44278b9a3fcc7588fff08a2407443d8869084e091cba5816782ce3f5a213c5ed0c1a0f2c7e340919eda3ee40208639015e15fc2388f5b1fee090c96480d11f3a4cf404887eb1ffe4da424d865129d60f2c7f594211d26256c3dc854d2796422c42782531046188c21347eb9eb63fdc2e682430fd60f2c1f695351fd6219c3dd94208fd73d6c7fb8243092660242278feb203a1faca10490582e63ac2477c395007a3b6a418c83111db120c68548df91be2992475c27f1f09238611782731f09233e13d8ffe879b00b41e6962d1ef103067b68e8f1c5e00b42f183cb119603040808ff30f2a0fac2e68ff691973db413290891f39030674787b31eda00b406087750ee21dac84588cb1d6209e44d98f84919742247ce8f6d1d1e5c8c865822f0eb63ffa2eecf6d04e238bc01683cb033215fc2ee8ff307d63fdc9e38a690f7e1ddc1e68eb128ba51c47ff45dd9eda09c42e98e2f005a040420f882901963ffc3ba87bd20124f1c2ee87c6911b53c49a9487f87961ea42e8894904de21fc40b88a7114203d443a8ff3012a3ac44468f9c9153252440b88750ba206642bf88a1179a024c45448ad8f1e090c3df87c10eee212485c953511533ac4a2e8ffe914f00e4081841d276a032a403c0f7100d228601c95dd072922361fa82831fee2f347ff488980b2220e7c58eb090ff00e4137842112924214065487d872255ec1fe47958f6606642bf87951fee29a43dc87bf21161ddc1e68eb128ba09d47ff95371f391e563d981990afe17648448f9d0f2a03043ba87bd2a2208bc8688f848f2b03cc24b8eb108c21e52431c101083a544a430cf6d1c5e00e4210894904e2256c40c822f0ef23e141e6885784f23ac242ac3cf0729212e7ce80952a6d1e063c08f6c907f3a3c01c8fb9033215fc7b694ab0f021efc3bb871302061fa4065478184161e3c11587811fed20ce2f990668fb7093c07f87db1f3a00b41e985cb2a6a4af44358f850eda5c8c13f8eb0906356a45324807879e201a416c27d1d6120a606590872a99) (ReplayFast.packedGroup 6 0x422c841821d053e38bc19d8f851aba17a42f58be320023fac11d909f1fae24e476d433b84e63e748658856853f08747ff8091082e2f3443990832dd2197a10ecfff0122105c5e6886f211642740018f6d043a3e748658eb104f23e14118973a851b00dc85d421d8122105c5e688730f7a3db45348e2f10de42740038f8504625e14a9980c11d1d00267fe80090bbe08746ae8e2e843b000c6cd8e8f1ffe024420b802d043a177c30d82731f0a085c8878be320fe07ec2f8804f04723fac76d8fd7070a174417782e12002031e7e4802fa13e19cc2d240099ffa3ffc0018091082e3db40048e2f018e3a3c01b802f043b5e6c7ce40cba11e0322017c09100063ffc7fe8009005e38ba063cf6d0ba6105c0178f9d018e174c8ed83cb07de3facaa6803f10260e52017cf6d0ba6186c20b827504e63ac47c285f12c023fccaa68451302621ba004cf6d0ba63ffc0018091005e3e7400485d3082e09e4063ceb121961f5c3b1954c805f174c00380099f0a08bc860400784e6000a000c5ef0b960f3c0004003800e00bc00140018c1a2194433909d1022088c0008394800f00240038ff3000602447b680c71fee0874a55933d05020a0c21f8f851d623fac1e786a0818f3db400180090c4a02442ec85f3018e52ac99e8dc70506110486a82050dde0ee438b9039203100260038ff300060024048931b166a533c7ff8fb9082e3db4a55933d087e3fac01f85d701963fdc12183cf075a0e52065c0cb30060a32065c5d9040a018c13f80ca843b001c7f980031f72024420b8f6d043a3fdc12183cd1d1e10fc144cf391fd508760638f6c8197010486a90ad0511031e7dc80c71f0a08ac5f140c7a1a2000a02fd5332c9a030a003c003000e00be2f28d5d0011001e001809108763a3c2198feb00723ee420b8f6d2956175c00387750f7a420ca728780800f001c7ff8003012210eca558e8f08663fac01c8fb9082e42e40648eb1012a0872003c003012210eca558f6d1d1e10cc7f580391f72105c0178ff704861e3c2f687b90f7e42743bb90b901923ac400380951f3a088c475402f8006024421d94ab1eda3a3c2198feb007200247dc841707ea1e043dc87bf213a1ddc85c80c91d62001c04a8f9d04fe3e14115952a80073ee404884171ffa11e47fb85c907ce3fcc0178e8f04de040c0018fff00be3e1411b85ef2a160cea001c5c9179a20a443a80030eee031a017c3e71fe63ff423c8ff70b923ee40658091082e00bc02f8f85046e17bc14f987105063ac48fa87cd109218341e7865e853f0a7c19d421d85063e7202fcffd1f720a1475882811f3a61c410e402f88f20f9c7f98fb91ffa3fdc0048fff0c36017cc38802f1f0a08dc0b980c1b0063ac2017cfff1fe6024413f802e80bf3ff41f3931b08f23ee47fb80090196011410080910182026c02f802900be3ffc0228417011657841e5938b079203c47f5814121310f9e7fe84791fee3ee4065800903323a3c13794e100123ee443f87a683333fdc2cd8fb903323e1411b8be2833301146ec8ddb00c6022c043816d07ce0fcc27983070331166eba39870879317241e48bcd049a21cc7eb9083032623ba23cc0091b0e032a222c3f510650f360818037234a1e3a19dceb105063e7430f94052e790a7e07e8dc1053e1f3c2cd421d8c3e41dc6f840cb9ffa3ee47b6826d166903067ff8ff3012200be75896b50c7100267dc8091082e38bc0608009005e032c7f981051b423a3c6b6821d1fee093c1ea82b91d6209fc3008f84857300b404997232c5a030a10ece2f01223ee40608009005e032c7f98da11d1e00b46b68105082e08747c28059046a0ae47ff82831d62024c06188bb0ee90ae611a80591b423a3cb0387cb0eda20d41e8865e843b18ac2f282010bf20cec887974120fe4c6cafa85c505722f3c8fb8444819717941008091082e10cc21d8feb1d1e35b401980ff0c56032c7ff82831d62015c04980c30eea1dc4841877b2dd23fdc2f980e1089e0ee2065c09108763a3c07f84331fd600cc3ed8ff721a23e1402c82352c0e1f2c3b6807b00a70f2c30b402f801203047178fb90122105c0178ff3020a3684747802d01961dd43b887570ed6422c029821d1fee093c1ea8835079a222210ec091018200247dc8e2f005e3684747802d082e3fcc08280cb0eea1d5c3b8908b00a608747ce95050b3e0cec7c28059046a088a19dc5f30c4a1794100828522c640e41dc421d801202440608fb91c5e00bc6d08e8f005a105c7f9810501961dd43ab87712116014c3bd828327c63ac414086fb00ae024c7c28185046a289c1e6847901c1014e7478e2f1f723ffcb038f8510963ffc7dc8e2f1fe6041413f8eb12d6a1144511402f8122105c219843b1fd63a3c01980ff01961dd43b887572106422cb748ff721a23e1402c82352c0e3ffc10e8f9d2a0a167c1114009818238bc7dc8091082e3ff419d8e8f005a09bc07f80cb0eea1dc43bc87e10eae1dac845876324963e742ee84470bd6014c0048e8f04de00b4048841701fe032c3bc87630ee21dd43ab908b24963e742cd82811f0a08d4a97875880133ff47dc8fff2a9a581c5e6859d0b9e3e147fb90010bf25bf4a16942b1ab6184c7eb8edb05863f241e5824b001200ba2eec41704de17747ff821d85063ac402b82811f0a08d410e45ddaa9a581c5e685d11f0a)))) (q (q (ReplayFast.packedGroup 6 0x3fdc00380031eda0174118875a80bb024400180071ffa03247fb80c700ba3a3a063c5c9082e09dc7ce81fd0c3e032c7b6804b03f25764109907f20023fac1c2827b1f0a17bc06341f981963db413b8f9d0c3e105c0fc8e2f04f63e142f7907f1fd65764800827b1f0a09dc7ce98031d62025c11087c50fa2204412b909f06723b5410c8eda83f309ec7c281f90f223fca0fcc417086a05ce7598fea819709ec7c2823104f63e142f782771f3a099c30f8ae7105903267fe8007000602442f980091f0a00bc747817320ce0324001800704ee3e7413480950122105c01680ca82e70244001800700123e140178e8f1ffa105c7b6827102aa5e747ce4155800609dc00340c99c5e11141f7844680bf025413480c880bb105c13897850f7e1ddc1468792805f17cc7fe84171b363db413b8f9d0c3e099c02f8659045e38bc13e8eb100ba025c43687d3005e00fc0b9405f9b363db413b8f9d04ce17cc13e8eb109ce1ee4469820b1c5e00beaa38fea8013001c13d8002800f000c04884171ffe002400394cf1c5e00bc7fb805f1f0a08f40888e8f0f6600b475995411fd61f1421987731fe6040406141118bda38bc20b843f1fd65bdc2e5907b2dd1017e0178ff70006002400394cf1c5e024420b8da120fe3a3c7f596f70f66172ca8980f310ad00be0018009000e533c71785e51ffe024420b8d9b221e3a3c10b907f0f6600b40278feb1db60e1402f8f9d03fa18840888f850be2016409387c52a8208e47eb980505c240047e485d5005d049e0fe83850fa220443a98257213e045419c9001254e3f22088d0d10011017e00380090006179410b80111b363a3ca678e2f0122105c13a827327c657d47588f850ad61bbc14487170c2e60141e58fd704720ae2003c009000602447b6805f041e3fdc0038f8502223ac413a8f9d04ca3a3c21d843f06763fcc7f58817079e21ac80741119eda083c7fb80071f0a08c42e681f900123ffc0018091082e0174a9987c50ee6204419d8e8f0f6600dc17280c3041a03dc1618ff31e4e10cc7f5838507321d4c2548111024e3b6c02181548677173420b843b087e3fcc7f5803f10a9001e7ff820f1fee3db42e6805f0012000c0488417000e3e741328e8f087610fc7f98feb007e0f3c1ca880f108e1082172cff70122105c71793c701e60ae41ea96f708663fca107c05f1eda00247ff8091082e43447c2820f1f3a0994747843b087e3fcc7f5829f043b0874717429f8bae00fc117805907a25c74a95420f8122000c0048f6d21a23e142ec8fff082e18ac13a917b1d6201741078e8f0f6600dc14480c30eea1dc43ab877b2a660384954822f089e11447178ff307ea0a94ba2837311e10a2607980f71c5e58047f9420f8122000c00482751d6208147ff8dd91bb610ec21890d51fe64c6cb5a92991dba1bbc2288fe3217e0d145bb8b0f06b23c9c5af83730615030602b80fb01c1017e7b680090122105c1078ff70b9a03047ce805f1f0a08c41448e8f051a5104a874289882e10ec21f82891fe5017e004829f1c5e3ffc31080030122105c02f843b04f2010421380cc853f024420b8a690f7e1ddc40b828d2dd23fac21f8e8e841f3db47ff80030122105c0608f9d0c422f8c1078f85045e38bc10e805f9d1e1ecc02f421db0060a3a107c0090bb2000c7ff8091082e09e48d78eb10796432c3e987d521061ddc1468e8f087e3fac01f85d70729030600180091eda3ffc048841704ea3ac406082731f0a2f8c02e92a92e8e3a3c3d9803701921dd43b8877b02e63fac2198ff308a203dc0704173a1061ef40fc83850bae0e643aa820f0952044409382c3200e3b6a060cf6d000638bc4708be280bf5e6414640099ffe000c04884171ffa186c004805f02e63e740fe826904ce3a3c7b68d9b2bb255646ae8ff7200241fc2e385ed1fd60e14060821d018e3e1210ed3d5066207ee7de8fd681833fac1c28ffd1ffe3fdc38a9001082e07ec7c2821d00ba03020fdd3d5306641a20b9cffd0c36105c0b98d872ab23574139907f1fee171c2f48f851fd617b413a900103f60e14758805d043a031e11d8fd712720b840638eda843b07ec2f6861b2a561f1442d88430d0219020b9cffd1eda09c4ba38e8e822f01742e9861b082e54ac3e2811702e63faa08bc8110be207e41c2803f0732210c10684a90d1219c416186b32001017e0048fff1ffa186c04884171c5e045c02f8f9d03fa09a4747804b1b363fdc2e485ed20fe3facb7b821d0066211412895d904263f5c80082e10ce63f2202fce2f1ffa186c0018091082e09cc7c2829f1fee172411e821d02e63a3c016833b1d6203cc049805e853f000c1398f8500b207ec04884171b36177c8878e8f042e41fc016804f1fd63b6c1c282751d6203cc04980c30eea1d5c84187552a66427c08a823920023f241728fd6822f38bc0048fff1ffa186c0018091082e3db42e9827104ce3a3c7ce829f1f0a08bc08b8ff7043a05ce21a8275120a3fca08bcfff0be208bc7fe800904ce3e741388e8f0062174c30d809106763ac410695330f8a045c7f5843502e63fca08bc81105863ff41388e8f0ba607e430d8417070a121c1cc88431fe612a434486710872400408b86b2867709d4001429f9ffa00247b68267000e3e7210ece2f07da3faa004cfff1ffa000c048841700123fdc5e6886f10e6) (q (ReplayFast.packedGroup 6 0x3ee471780f9046a000c00d86028547556c000407d820a0a8a019c497093603bc1e583eb1fd600cc03e81791739035e06b865080ff03cc03f43b987960fac7bc80331fd50a3614683b887e3006c5b543ed91be29ba1cbc033072d0fa623b848319e10f9ea8496e8879b343468b8d2b08e634ea1e4c2fb16f5070600f81c087733fb471483d31fc90e361c6838f27f10eb6a518217002257d41be82ef231d0e666c58da504d635aa1cac56b241a11aa15cce451d0612ac746418d831a386c73881011f5d035e54b82b90a62150c06b42b98c9e18a454b4221a9da4054069403fad12393a01cd4850e2d001611080391ee90006000800505023ff40008005007e3ffc1398fb90006006c13f907f1d623fac15c975f1d1d0ae62e8826f01ea49943e782a0807f3db47fe82b91f7209b4002800117c60e547fe8f6d1f7209b41408fff0c3608fc12082431fae38bc7fb83330bf20c04aa38feb007e0e647f9841b2162507c321439987ea02321cacf6d1ffa3ee4136849500050ae60028273000109361388e8e8123094415c400581223e747fe8005072a3ee4c38907f17c63fac1cc804b1b36084c7fb824d0d990e567fe8f9d012200141ca8be309863f5c83f8feb075a3fdc1288e2f1aba17a47de43ad9b360e663a88e8e872b3ff47ce82691d1e366caec8fbd057100160488ffd1f3a187c00180011eda099c2e983951f722f8c11f824104863f5c7178ff70bf20ccc18095471f923b541a48feb000a2ad44d194b0872b3e747b680910002233c7fe826700022f8c2618fd704ce091413c8e2f06fe3ac403194d121963b6c3e982d110190246001801b00020e5415283991fae2ff47dc8ddb1bb2294c79383f11c5e093c0828ff71fe6177c04843998006006c7dc800117fa0934ba68ff6872b3ff47ce800300363db41338c428187030c7d88fa104a2386a02ec05d1e9a386c1248fb0832f00cc0168e82800f001c0cb8e1a867b003c00c80cc841b113c1e5849882cf059c106433b8c36133a151c2a32c0d08ce03a8df8832f065c7d7423181923c1a0ccc77b0ecd00be20089fe800300bc7c28fb904623fdc11b8be3005e3e141188ff704663ee411b8ffd067661c4137907f1d1e3fac0cc94ef1fe6105c000433b9f7208dc19d8ffc84673ee411b8e2f072a3ff483f951b1fd508c60178f851ffa3ee4118800317c608ac11a82331eda38bc7eb85df1b12580c76d90010c2e0fbc1fb8feb097e0cf21cacffd1f720ceeb678f6c846309bc1368e8f1b363db2110c03904423d32017c231005e3a3c0018be3047702e450b42319f0a002c71782a50462361c7fb823b0573130c7eb423185720a92005cddb1bb208bc11e82391eda3fdc7eb85170bee17d47938373001607da10ecccd050d045e00d8a86806f05a40f2402f805e3ff413b8fff1f0a027c82b80d327d601340208275082e00dc7b68feb1c5e3ac4759822f022e3fda0cdcbfd00362c92063ccff00362df2017cf9d1f0a3ff406980c71eda00bc133980317c608bc71740c7882e3e147fe8d9b20fe3fdc7f58eb3018e0872017cf9d1f0a3ff47b6826717c608c47fb802f051d00de38a856b2bb200dc3c38f6c806f3db47c28ddb1bb24aa411782311c5e3fdc01b93e703365a420f0c1f703c10b960fa81fe8573130c954429d9e9236f2146c28d1fce0f54713428d879e0f4471542898ed621ea12bc4dd2f7908861178e1a841b1824738419781f63a920c4c197031213ca0c6c20d031908662b38cbe841f4bc40f2420d820a03fc7424007800e38a407e8dec8193032474d420b808a36c20fcc68d050d06366f181031c51059e0b38de301ea37b20b3c0f901fe38e20aacdd51b9612ac6b840cb853a581a064c0f91bf1030e0618e2b04963f42061c24f049a3882048c5f9060a0c1cb0a405f84da3fd202ec05d1c12093c7b2405d848609047154039920e09041158e1280133ba41368f22800f041407c8eac8007000c00380390012533c717818b1fee017411e875a80bb000c00380390012062c7fb94cf1c5e024420b8da11d1e1ecc016827b1f0a016402e84331fe604041ea80c32c5a01ea02ec091082e000c00380390012533c717818b1fee09ec0b98f848013001c00180391eda002413d8f850462556c7fb403780820632004cf6d0072001c0018091082e0024717805d02aa3e7402f8e8f006e099414687750f7a402410585cd1fd63fdc1f7916280bf09ec7c28f6d086209f4758805f1fee17bc19d971b0441017e31285d90be60a946e383e9239211a4337405d8072001c0018091082e10cc21d8feb1d1e09dc7ce8265051a510410540099eda001c00180390122105c0048f8500ba3fcc0aa8f9d00be3a3c132828d0eea1d5c801405f80b200c420b843f1fd6175c1e8839510321dbc03d80fb105901767b680390122105c219843b1fd63a3c2eb81551f3a099414694412a2100e6003800301223ff40648ff7018e017401c907f088d00e60038003019638bc02e804503f202447fe80c91fee031c747841704fa09dc7588f9d012609a486d87d50eee017c01c87a702cd07e60488003000e3ff40648ff7018e3a3c13d8f850bde09ec7c2827d1d6209dc7ce861f04d22b9a065c0c91fee00247c280910006001c7fe80c71d1e00b420b80cb1d62024c07980c30eea1d5c20140cb800609f4003405d8192) (ReplayFast.packedGroup 6 0x71c2cf8a648873140c5398a751afe1b744278851209644b4413919323e6285c17d832b250e4ef452e867f22fa2994a1f8a2887eb157c1fa42cf8aa210e20ebc47703ad070604e81c0827b0b3c09e4601871a51fa2e4c5c92a690eae35183aa853f0a1c14f45f790724b522f9c43f0fd91226244866a8be30cc490745efaaea482a16ac2c305a90476980811c857f16fc15f45ed82ea48da10dc2c3043517762b090428baf2b14bd045d38abe1e7a2cec67f0d4e16722cfc12108420cbc0ba97b90386167a2e8c0ef05d64de22e6c6f92765172e4f393e50b8f2b540d78f7715de171ca908abc8b8f121423e8ae927f62bca2d2d4352bea300a2cfd28f13a9167645982868807145420143ab875649522cdc84d109e450488097d50e49160658b812d1539155e05c915e8aab242c00d89868a6f113c51f44c383ce130a273c47d19cd0836106884e898b045c57041a5834a35fa243c501093e19fc24382c4898705a462844b389ee5512258c207040a2a9c4b644ad840a4fa444e449f8aa2442a24ac495030512665f38e0105d512560d79248890f052c287983323020e443168cae82f701d40bd43898712127c1fa43a38942143c0a583a32de911e631f80bf0abe16044278823225a4844a1f4473829610821dac67f0d1a0ed222dc12102965e24143445183ce3c421dac3b5050d113e2af925f1e6d026633f868d01320a1a1d1c50d0745111692b828688735acc79b4429acfa3cd2213c50d27b110862b384b2883b3cdc951848500ea2144945919302f5106e33680ef26c5100e198816d028e02140d14401aba60a14c2e43f79cd60a1a1fac6e3035e1ffa0ebc0df03ae1dfc05e96c087e702f421443eb814e2d8a1f3c31d20c10f5600d8b1487730db434243ad81ae34121b8cbc100362c5a032c6950f6d0186285916101120184032905a861f14241948f1530a2228c26993b685e743a465a42a38df61d1214fcbbd00362c4214dca3d003627d2144ca0b003627b2132cb85162a2d5cae48a86847b37d478582491dc908d65368695145d088e250830e841b44b40164199850651b20cbd23d22e104be0b7862e824f054c5a28a8708b62dea034c29901be01a41b84111968a2dc4543855516f5040608089f2820734c45e38d85198504069a68a6c81c3006c5c240d780362e0a065c7a50f5620ec45290ef05e5030636e86bb2b3e46fa04bc4fb0d1a155c25840918652564c4029193104e200c896904b0a121a342ab91d523d200b441785372b6612b409786bd0d721b848e3863d108901ee07e81031bb900ce0808e34806302e409681ca805b155c90340039bfe37cc1388dde8003000400582a480033ee40058e2f000200b400180ff020a3a3c7f98f27087607d407784968007002c2008002805b3ee40058e2f0006006c75880f914a5002e03d800b04f238bc0008eb101ae002c03d82731f3a00b403d8e2f006602447fb402d9c5e002c03d8eb101c23ffc04b8ff700ae00b47f983d522a60a24018402d80f638bc0058eb101c23ffc04b8ff700023d5c747802d0195025e02b80010bb246bc1e582731f3a025c0888ff308a200c40cc80c08223025c1e580010bb2015c7ab83eb1d1e3fac0cb97230ece1da484580030c42432c13280bf1eda049c10b804f1db5038603d827b0015035e07d80f31fe63d5c74740cb9c5e3ac402b800101ae105c2198feb2dee0f9a03dcfb9001638bc00080331fee093c03d82851ffe285c07f80e080fb057c28192f880f73ee471780331fee093c75880f9142d00ce00085d9219e002e7c28e2f000200cc0058ff7047a01ec7ff807d1d6209d47ce80cb01c33a3c08880d2819708f400187b30e5e3cfc7b680bf20fe05ca03ec23d00b254cc03e87cb1fe61db407d83d5006101ee13e8e2f047a0164758807b1fe603ec1ea980d006101ee0008f571d1e1ecc71780f3047a016400084030c021f2c1e596f70efa10cc070844f0921002e0198e2f1f0a016400085d9001609d47ce827d1ffe188403d8ff301963a3c3d9802d0e5e3db410b907f009e3fac76d841d024e3c9c3e283732a8208e47eb40cb800236849c880d31eda013420b829f1fd501ee00082751f3a1764001801b1eae3a3c3978f6d221e085c161804f1db63c9c1b98fd7047205f4aa087c90659002e00085d900663e147178eb100f63ffc0058ff3019608bc11c8f6d1fae42cc6cd98050b62435c8bd907f0729032e22880fb00b20004aa087cb0eda1df401880e107a2025c3d98feb1f3a5d54747400b801601f60008f571d1e03cc3d980592a821f2c3b6877d2e460834070407b800217648b1807b20724da203dc5f30c4a19bc8e48dc680673e147178003003600047dc8235053601ec7ff85f12c0e01f43e587cd1fe61db442480331fee032c15185c70bc65bdca9a40339f7208d402c8003003600042ec82a3044603fc747843b00650a8e0008f5700024d4ca5593e3098a0eb203dcf85053638bc7dc823500b2000c00d800105463fdc2f783b907e63fcc08283d500f50fce11a80590006006c000822301fe54e47474223a14a088a1dcc283267a36846b6407ba0ca00c6000883500f63a3c0188da11ed90a6e7178fb9046a000c00d80011d6203e41f98ff70bb20a8c7ff960700fa1f2c84e8ff30eda1f641dc829b0c26256493a843b086e4d4c1d694aa87e7))) (q (ReplayFast.packedGroup 6 0x33948728ced01764b7c98a810907660e44037846307fe19d425f445789424c2ca81845719d90f7e43888590f12019c02d8fd9003633d423e82eb2f8603640b4855307c216342658ced07be2ffa230c05b2f863f64175941901b206ec28780670afa006c79b9231109a20ac2018c7708c231cc872839d18e91186250930b2a0631d422bc4050ace522c37b85488807016c7ec82eb00ce05a41f0858d099601b42bf801b2d02124c7f943df8176214c0848933049e43f2162c3a700ce0afc02d801b196e5874918848718c90836033805b00360b147ec82eb041a0f7c67d8871109e412c8e6806d18fd0f7e106805b1fb20bac033801b24620f7c0368c78841b019c00d8d0500ce016c7ec97c301b2006cb4085530966160c426882b08061b741064403803633bc0c192e119c108362a9820d0b050b1603382bf003632dc162961d23ad0e9e033801b14ae016c1d3850f00ce05a400d829b1fb20bac5278a552462140451783e10b1a557c526847508f2310a1d3c06700360e9c52b43df8dba171a1d3c067003629544958a6c8537019c15f829a873b154c8064141866244ca036c403028205a42f885d12ff213b4041806c85bb1d3400042bf80ce154c00d8a5310e2213c8809171188504fe09f91fe857b01dc1ef408f8afa55fc2e897f903ca150404741a9ab46333a099c553090a1b2443c406780ce016c0f3914d02d206a4ad1859680cf016c0f3816903c645340b783332f72019cad185d080cf016c099833303ce05bcbdc806702ae005c395406783ce05a40f190b5066605bc4208067267e453c2a390e70342067428a95eb058242042d582bf0c1e011413c8f0517d504ce02d816903ce0ccc0f1816f2f7217440f3816903c614b40a381328353079c0b481e302de0cccbdc85d082670ccc9c0983a820f078c0b787432e0213aa02dc05b0afe041c00d81f702663f5489c8cb48267041c00d81a918f9041e08381bb247204ca083c1a902664724083805a82b343942b39181098213741d387392686304423097a08267016c16e812b0f3a213c4289101232604cc824815917c504ce02d879d109e412c4288133073a06ec377834d057a0aec1a792292bb644e416e812b035215f413f828329fe09d42e880e90b9a0bac22b867d0156127ca688521142e56ec7029414873b016c16e8fd5073a291222bd359050d0e763ce8851232604ac0ac8fd517e50d7699e918729550b7602d8133035215f416e835d03761bbc91495db069a0d3c15d82bd29fe1734141827f0ba20bac3ce88512326115c143867d0156127c090839c893f15a41d580551202171430b84da88af21448c9812d073b4ffc5f5435d80b604cc0d48c6d035e32ac9d881a900b6048409682870ad22fac3ce8851104e140c2a991770f324ef49678c868267016c3ce885123260d74095813314e60564610435d826606a4654413380b65734099833900b606a40e794ff19561e74427912d109a450400d91bb26420d743fe8c9712ca258424f42dd835228da099c05b0352041e08381330f3a21448c98ca902563f540ac8bf4820f016cae682dd03522fac0ba81a900b61e74039810718610b7602d81a92b9a28da099ca471faa28e202dc2dd037648e458182dd2452036419c81cf09a6279ca7f86bb10e22af4579847d10b21e244279101109a20ac2a9801b01721e7c085839d0212166c293829502660d74be284570ff61dac02d45c7841a21c224fc49f2251165e826828689a706a456344398f3a213c8808fd51102335a0e3c535233106a62cb801b0872310c2bf81752eb214d40d4854709a64cbc2a9857f27c21e744279101038e442409081830d4e471491092550e96573c1c596c88b2f006c21c8d0508720a9400d84391886134c3ce884f220244b421c85530afe006c0ba97591aea06a43a6904503923ee4b0e8d4a89a7006c21c8ae0856b0ad42cb44958f3a213c88088510aa606bc8b8891d038e2864533849502423dbc8728a5e893f1a2c340865a854341fc4a1410790b21e2442791010172174c14a9605020d03162a986e30f3a213c8968703220221343f98503034a048424f867f252606bc2b7801b09a60be4153834104d2025406290db0832422c1fa87d90542368a2cfc4832985134e2818553035e1b8c75795c70f3a0694949867f109a213c09080b901620be43f9912d054e1c0c83a834088730cbc21c91c909a63084539859f052a31822cfc4392392134c5808c2108025eaa269c4390b960cbc2e3879d10a2464c413884f220210e4281859f0aa615fc301832b2fee499c03993ff050e056c269882f02421b5c33f97b91a2643cc15986ff0c0a0bfc112820b05d6520483f97f91c520ff404c8d0c8b8f171c2cf4609865e0be22cfc4390b3e172e0dd93ba8b3f279c5228a17145206bc37193e10f3a4d3c17d885114ca3dbc9df8a5c8b3b0a0413f97388803344c7888379080113c6263940e833313c40cc97b68873172c3ce884f2202167421c85532786167c301cbe322e22fca2cfc79d10b21e244289193104e213c880855300e6167c05c829522e2043c242848308fa32f466193fb198d167e94393ff1892048421e881c8b3b10e42bf85cb0e861e7442791010aa60cbc9f2859d1f562fca2ced1711f562f8a21cc5cb087228a49e18a45035e23243ce884f220216742a9891d092a) (q (ReplayFast.packedGroup 6 0x1f943bb96f904de13c4af54133806a1b8c427912d220221343f981af136a108c1a0410988ea04242808103082e016c9df92a3034a19fc0908133054e0be430b86191fee0ddc7904133835e154c438884f22020724896884d0fe61b8c4db82ce821f06ac0874125ab8e465c0d2411f84de3eba087cad5087231b2085d27b0f39040e03691c90206042c14384f70aa6160c426884f20964734087842519562b1c6c2833318da1bbc61884f70aa6160c427904b239a21346c28c6d084a2b1c0b6896701724e54090811f024a05ac643412589ee154c2c1884f209647340998bea821f040c1ef8286820701b408191c907b9040e14384f70aa6160c4279101026a44d41d38c39024a0a1c27b85530216160c1d3806d23920cd4427904b05b22fcc05c816d12f6048427b85530b0621643c488512516209c426805b052a0af465e851520a201bc087859f08fa040c0a08cc6874f04d42a9828709ee042c2c1884f220201b4942917127ed0af627b8485235a182c15e413582160a1c27b85530b06213c8808134824b04942bf805b03e25c02092c10b050e13dc2a98583109e44040928425026b016c2a98bb722e22e82092c28709ee042c036873d0aa6160c4279101024a04d4162d401157d049602d8a9a80db0a1c02d806d058604dc9f99433110901b60368ca90aa6042c092806d074e0b1437a86c523064db43368c96858b0a1c27b8553021601b42c1884f22020e9c0d8828709ee154c2c182c5109d0e9e03683a682d741440b582bf810a264a036c06d024a0a6eaed83e1066a05b447496b922ae0ad412c891a824b042c02d8553024a0a6c6378baf250a32b412a86c519324d2a14dc445053604940858553057e09541ddc6c526964db43368c66857f0494222829b057e0a1a14dc125050e13dc2a98583109e44b402d829b28664b32092c3bb024a335a1ddc12502160a1c27b85530b060b8e427910108ad0496143810b00da0cd4171812509ee154c2c18253909e44040d88c38824b13dc2a98583109e44040d881ab016e44b4426882b0fe641cc24e856f207e069437183891d5e4e7474c867f0d2e1a1c09081250c3a02c417c82a7068207f412987d30faa1d5442f840902ca0eec86142e385c611d602d8bdc85c7016c2228bb6846b04b43d787b12202464c8ae406d850e13dc085806d2022109411a82e3159215fc02d846383e259d211ac06d050e042c80884f7084a213c880855308c6213c82591010362495c11a446395ae115e8b88c60884b21448c9884f2202213483981ab025a057c97e97a52f9101b6036805b050e0b8c5489433116501b614384f700b6154c2c1884f209644b42128f2900da2ee2212c05b0b0204b478a8a9282170a1c085845727e61092230c56b2ce1115e02d904d140d10960858a36858b0b1461944038c2e5cac79043dfa09a0e9e02d8bac82170a1c08582e309ee154c2bf8c4722360e9a1eec28709ee154c2bf9011109e412c17183a7866a0b64158955724b214ec9f8915702da44dc899827f050217fc139863106fa1d0ca32825b29e2594c81642f1808a010c17f42e380b615fca2142d9840e080489942bfa022213c0d582bf1b1e31c4162d12d0aa6615215fd04d18dd0a6e02d8ba317a22ee2085c10b148908d68f98ab4841b016c54e8fd5175d042e08582872392495c539410b821629120c1c05b176d042e085928514e905062b584888217016c506410980b651ca036cd631539016e02d810b0a1e01b40338025046a0afc00d84b10212152c6218871109e440482481212951042e012805b05e2006c2bf8067046a149417d855309ee160c42c878900da0364679847d0216310a084c025046a019cc27406d80ce00ba012c02500ce0b62012c06d00b6009428a8235037615f4084829b0dde19f420281410ad2154cb7984830176213c411842507224eb425d414180b60094036829b0ad2599c11a854b0dde05a4033801b268a050c8728cea821301b402d8025046a1c7c033801b117a04242b496670a96541c45e8e4680db016c11a8fd9041a01b438f80670afe006c24b874b1886034c05c84bd19d501b611a805b1fb2105c0c1820d2022213c8258141046a21643c4802500b6019c00d806d2f86310c06c810b8172042c00d978e80db15acc2b9011109e412c033805b08fa006c4c1806d239a31da0a0c4f70e3e019c02d8553003604244c8820704021b7440f81411299083638f8067003622f41064025846a016c7ec802500ce006cb4085530b0a213c880884d105608d402d97c3188603646798ce31d6e540a14dc71f00ce006c4c58108804b08d402d8fd9046a016c0b482eb05361bbc012823505361bbc0dd871f00ce016c2be85530036083433e84051496293ca7c884d10565b14be1429b8e3e019c00d88bd074d009600a8025268908d615f806707b908361068067003629b45178235223d083614d93c302130afc033805b0afa006c1d38109197234240dd8f37109e440410684a10a1e0b146409227249e0e7436d812105c634c2162c20d00ce006c08482bf197215fc3a38402841b019c00d81091a120afc65c805b19fa5544bee8c81024205a419882b1056a4f3a084c3a70afe019c3a3805b02d215f400d820d0a1e0b140dd97c31fb20364175941908c233d435d887108fa213442788591056208c3c483df08ae) (ReplayFast.packedGroup 6 0x1bec2bf87430a1e0574248917d0ca209360698ffd049a3db2248c6fb0afe1d0c24886170d1e5cac7fb42d38c2e3c640bf8f331dde0b4cb9544898cfe124c8eb85290911124e33f96568923475c29486dd0913113c53a442786665ee40b698350192143c250857b04aa1b14c36856d1c820424b2d969908ba19b414096f5091245f421386510a423972244c8af291e3972243c1492cb91206b5d8b8488f3222c59b411b82da046c18544758aa6244c58144738316145c2fa873888b72c2c9a68a7888af1bc4920441d883a20c4537445580e660fa222d4f72de6548c5b58b7108fa4fec5ba4443a392354221cc54d0789108e57f8067150d1076476841c883f5724580441d9a2e10662408d2a8813176c78d43f7865620bc93343e18afe1cfc0db43df806a2e0a1eecb4700da32921ebc1eb06f5025e1438121012d0f165c28b1511162d5a080c10113ad083e10784ef078a2272107d03b08de151410743cda9ee2daa1ddc9d914362814ae48a10873b28041ce8a02876f0edc0f38a7d14fe2a0c54443b796262c5c5859447161906e60dc8afe876701cc0f6832b25fe3e84ac18e21050e03f48b08eaa874f0d9c1fb415980ce05621a0c3411a250e9609688d12f910e8e70c83791c490e764fe89d7287627ca1c4cd7f0a062a1a1a0d76d2cb50cfeabe82f99ee23f741228e30828329f4190814085c72c8c5938b1b1652550c58342d982662df2167c45b036d0af677d8eef045a3c6215acc9b0e710abe8e480a6854f2c6458d8b27288e2c8a129c6bb162a48d4543424f8afe06da121d60b050d08f650197fd113508de2418b70841b14044388851104e4ef4417820c83ab20dc7a04135847a04d46f9824f1dd5069658c8b23163e4bec58e4183834a060c7bd81d4841b501c55841d3942a276450796e3140906960c18e0d0456385a0c1ce1f1ef63d520acd3e5014d053e35d89ac8283154453e850121fe526a062c491079a0312021c043029d04d611e8243048237f2099cb75162a14744ff41258dea44e41bb90e2821f328c57f844316f9042ea4490a7290d032619a814b0a1e0ac49f885fb05ea0c646ae40c59e5a3bdc11b8f0881630b9c0e984be81270cbc8fc40358162024c01a8871109e4404697891d18c102c666b80938216024c01a81af00b602c47bb8a0c8163016c5e340938162024c01a9447191e02c40498f37109e440474c884d10561b8c16794472506154c20c841f19564e7412a84c92696195c3368455192d02c608180c50a1e024c01a84a11e6e21344158cc3019209544d2934b0766195c9b8866d0161032601a8093018a330c081850f019248c463640c9873a2922062c10f0127024c01a81030116031494181ab14ea3ddc69840c58206024c062808b866a39040b682b5029656ac287857b094217fc19f934b0bf61b148ac986d021219b435484270746022a062c0c50126040c0a5850f0bf601bc19a857f0e863cdc427885918ae1e241be8a1f0522167a062c1ab006a14dc61a4093806a03240858093035603147bb89e6818b00d4064810b01261b8c16782af1571024e19786e30356040c2a9856f0a064a4c0af879d034a571c97c884d109e0484094867f01261fcc1c4912d0c124b5c38182a70a660d0487081fd04d2436c3e987d5116a1ddc06e96f9083203149ce83791af1042e438810b109e315c61c410b806a330a064c32f00b615fc47340b1873a290201ac0b1024a03240588133035604d401a8141021604d40648255016204cc01a81030ace154c362936d0e720564199959d03e505663368ace828309542a983ba819303240588125826621c409a8c6f109e44040818567306e2b5c199941b03e5032605880c924623362064c0b1026a31b2058c135019202c4081850f04aa15ec2b384a1066605b4362856d1c824d2c0f990c922fa047633696f4816304d406480b1026600d412a855319523f54362934b26da3322064c0b1030604ca058c1030282511c09a803502664a0c106825521c2016c08185670af60954c0d857f03e24efc37181ab0aa615bc362936d2696094c43c848509fe213442788512a42161c0d281252b8e1fcc1c491012516048433f8e99098202bc0588391074a04741ba808d09e20564064411d89be173c2bd97b92bd6255c153811d0bfa0d042e281fd21b6187c33887d310be0edc30383d684a719b4641420da88e32aa099c1350206159c02d820d17722e8c43895cd0d1e213c54981331c0d083609a805b04a62ebc0818553041a143c438884f10a244044139173024243948c08bc50cfe34cc5c9425384a605040814253826a00d4081856700b64efca238ba5083a2a420c1d2851aa904d609a8cd7026a00d42a982e310e104d601a810304a6143c09a81830356113c61c4253857a060c01a8ad504a61e7215ec103277e15fc02d81f1065e3c4c2bf805b03e24a8c36591fe82d707c428d4035806a2912099c121066607ca01ac103006a143c280855302d64a14b708125109e44042b38a77119a0ccc09992e303e504ce0b6833330de11cc099416b80b62f7408180350283143c09ac501024900d65228135006a12546304135806a2c02099c2b50213070cb6d403582121404b70884d20e6213c89691010fe606bc20b810309521b8c74c8125288e4a8c0d282cf006a1a0409992fd024626d41a082a7055a))))) (q (q (q (ReplayFast.packedGroup 6 0xdfc1be816d306a002c0c7808529161074389406d852a29ca035c0c50282047437d806b050e01b409241418df601ac0368287024a1bec062806b050e01b49f2822282030ccc0f3837f08a21d0a062c6fb00d601b459a806b050e1bec036857f020203140f8851f02490316080806b050e1bec03680c5305e049634684f72b8e2d5a062c16d00d60a1c346806b050e4044427912d020213dc37d806d110a0484062832f0d61040603582870df615fc080833308c5040603582870df601b42a8857f028206f40a981f12022213c825912d08b6040409286c504aa4db4357934b142619b45a041bd82da088c12a9698828315fc0de86fb03e601ac143806d0446095487a8e4126964c041408141294639dc61341418af60504a1a86510383070485f4223a24204920f9c06b050e1bec036857f2022213c896812502de06f60f8837a82df1abcb2d825502da43d472082bb050217f41a781bf02de528c9f58c2682df3d1ca1a90b32942061ca7482a920a25caa092cb450d321202083c133054257aa062d6bb2b8e2d6a004c00909e102c660190571e8d024ea5d80c480d701ac04980671669024e035809327ca0cbc0ba80670df602c44ab840121e6041c32880d30b3a309a083c56728ae0a8430b81412afa539c86a94e8816301ac04993e5065e05d403386fb0afe1d0c083977b03ce0494328816f016214341e240b1a0fe05d42be84a102665eec29a81e501de09e4189830b28de02c20b7c0d30afe52dc83c827504ee53f454b88c5046e237a092c56702de1434af58617054204920b7c56702ea070cbdc81332abe0d9409294570736468c18582eb04f2089444e4125964a023419f409380d6019c59a806b02ea1bec04981250d8a09545d4934b03e60ddc1ba85ed02de06f418a41f382ea255c20090f3050a406c0dec2c10b56138c10a8140824b019c09283170df615fc11e82a7052a13c2092c6fb0afe1d0c0ba8067039e041c1db95b11fad024e0358093023b04941a0409380d644e491480670df615fc3a1809306e6047428683cd0d1e2d1208ec161267a52ac05280d327224ccc48040938df601ac033857f216a0e743a180930a1a2c9404684550239024ebdc9229216a0584049837d04ea52149e694b681630ba405841419e8e300c04f825d0c66198c9a54133a0fe266a08ec141151503161c38936815b0c84af740938ca2159c49784e324ea523ca149489290e171482a81bd0c560d4a035c06b0df615fc0f880c5015a024c01a8b34815b0314035857f03e22f8c59a811d015a0584aac910f0a1a538455b40ad818a2f8c0568ba904aa15ec035857f03e21bec01a811d02660dd409a850d08ba393c27880f5174201f455e41358c2e023409a413397c609549a586c50afe07c41bd957904ee11341858ef9290a5574a44411d93b6573450e40c5815a01ac2bf81f1018a1bec2bf8093006a0e24427912d0a5a0cbc36281330a1a047483f899b0a66159cb4c962908e656d424b84ef07f104ce30b8b25011a3f0a08ec6fb0af6154408e85330db6151c3798223301e355c7748e4f04e21c0a08ec57b023a4d2a062c0ad00d615fc0f8813304aa4d2c5d486c50afe07cc1ba82bd213224e40b08213294652ec88784c10a1a012c7258567164a0a0414195b501890af65928b450a3227fa116c567285107ce12a934b0af6068408e8b450393466c25a8f60826702b412a934b175215ec035857f03e204cc27881c91dd2426449c8161294652ec88784c10a1a3c8c79085670d250726250826b04da393c79180d3087e11048aa94b3098104ce056825500d615fc0f8813303434d2c362909902c21484a5d84c1089a159c14095792ffd04ce03580ad04aa4d2c2bd857f03e2154408e84f5089a35fc140884f2cfa440489687030a525a240e4411d88ba0dec13b803e815b01ac37d857f02d501ae0998551015a022c3628255269601ac58489f126da19b4598406ba696390437d8035023a0a04a838e410942143c4d2806b30da264ca429666823b4d2c72084a10a1e1b142bd816d023902b609985510df602b40648035165a11e458440ad826602b45959231166d02b6287816106661bec01a8133045a15fc3a18be3015a06840008085aa0e020c042818f03e614cca428993043309dc13a863083431bec2bf87431ebe063c79b884f225a06847608c30834344a463140ad86665ee4a83850f02da12840d0904f0706360c78c8eef057a052495b824704f209ec1398f330c620d9430882190052034c056422d826615fc37d874302bb143c199861702c22f8ca708f711fba0be4116823f1f123eec6c095b91dbe458413982d1290a2e52099c4890a1e05b4250815d057e022c362825525564d2c32b8132857f12242a882d30912057437d857f0e860d1c5a2850f0666058415f82e306423f5a1a3c6fb0cfe5ff48be865101a60fcc3478b3e857f057437d857f0e864004a83833302da60d428787f72c1a523c85886ad0bce12447b68ffd2eca05b41399577061613b41a383ff01060afa0aec50f02da12840ae857b01161b14720825515da5bd21e2c8310e250576244855102ba0b4e06483c482bb122437d857f0e860ccc2a883cd0cfe0b4c1e2857f0666541c0ae8ed100010576287815d05522d12248c33306f90f364ff83cd109e44b424044898df600d421380c90912) (q (ReplayFast.packedGroup 6 0x260218003065e0ccc8e48009164a010c001832f0666472400484f1052a27fa004c4c7020615a4bda803500aa01b4004840309e23ba4386809322fa3994a1c4055820615a4bda835c806b0dcc1bb835c8007000cbdc8067006a24444ff844510a201543958a8680ab464c41389ff12222c940ba81c32f7205e419580731ede0fdc9ff8b6b0cfe0484056914d025e37dc02a82f1024d02b65928b3513fe0a5448880c51f425d2c0c383791cfe16f438a80bd202a2dc2001c0ad000600d48e48043024a04d45c289ff01922d1458a8b2504360d6c14a85da826b0494001803523922e140018252824b000c0218b56819320e421c8286815b000c59a40938ad2128438490d50159000e08180350086472404980c90d4e15a42a9810705fe04840018be310e221448c9811b27fe28a208dc2c5151d000e02180352392040c04980c90ad2041c35382ff029a04842bf81f10aa63c4c00181af23c1000e2bf81f100060eec5518b890172140c9ca40038006143404686171f85000e2b4937d00063be411280871f85000e30b836507de45f42fc80d3169e55ec00182391c9103262bf81f1043645dc7894093806a47242bf81031072010c0648b9501260dfcbdc850f0ad2087c0b68125038631b45d681bd1fae3db47fb81fb250a091c351892d29050326049837f2f72040c2878035107215a410f816d008615fc09281c301922f8c7eb8f6d048e3fda064ce6d107215a410f82cd0d4606f4005928f031e009c16a4093806a040c2b4816d03ce143c41c91c9008615fc0498125023603245ca4125906e0d9436385f92bad046e01a809306f2040c2b4816d03ce143c41c821f0942010c0648be322b6365402e818f2b7212ec1f1818906120c84b0740c986f2143c41c8569043e12840a08125016216e4375869d00ba426c9be85f327a202b66c990d28127040c01a88390ad2087c8e480430afe47f41bd811b024209cc10d8b950a022eb4b4493948107010c1ef4035808600d4049400986ee0022036c377062e5c342788ee904d621c4106884f05ae52ba021c043023a15fc05681f100d64724630982f0d8a1ccc04180c906ea01b478340c9a392318437a965b305e1b141bd95790cd209dc06481a12976148450983dc8193603c8598ef88107020c59340ad80d6010c8e48c61010b3904199965b305e4724213827b02dd010e2bf8043065e4f948ab925904fe0a04318808528861bbc15b932f065e0ac489b95db0a7649648ab9557107205b414385ff09ee1534808884f209644ccb5c825b220608442e2408580864f942bf94430086018e064829a8087018c59a806302ba15fc02181f124522d1405686ef291a0d3c13a827f010a48fcaac94a3221e5d7c1bb88b9261a0c8c53d4085815a1bbc2bf815d008652341a781f1245209fc031808506ee52ac19e92b103062c92042c9ff164a0a547a5404380c62cd403180ad168a0584021923f297614841ba8a128087058414884f100c6057489c80ad168a1bbc1bf8f61233604d40908d39008619fc38682272666000c0428b29160e578c53d4085810a082411c8ee282c3018c0568b4502c24264a5d8213042a14841d5821c82c327fc28c8b2482bb02b4aed86ef00c615fc199816d306a05740b581610bee48fca5d9559042608548878521050e0de482880170b4e118406181a482d7018c59a416182ba018c0b08379168a5714592416182ba0ccc0b69835015a018c1be8141168a0a1c0b09011109e412cad3812105521c3460180b100824144592957d052a0c840ea8fa482c3280c4f989ef064258f20aec16d066602b40e1817f00c62d1459a813586fe576c3778f610592466c090867f0e1a1c3c442980f050e0d1435193a3227503161d1837706e6387a056c063012701ac5c1408380b62fb45c996e3155d018e03580630106318402d857f10e2214441381030ad21bbc0f88be32f6a02b46188085012619fc8c7810b06ea143409a40938a024ef423a40859dce3d848cd80431bee09241178f172ea63bca041c0630106021418b84c7020615a4bda86ef00b615fc0f883811afa024c27a850d00b615fc2a9858310a2209c2b481f1094204d40e980b91c9e49a406694b3009a130433f93bd041a2fba049c5690dde05840858d7d0e1a0b2a042c08300c6016c2bf81f106f6040c4ce8569010a137426f95eb089a070cabb82bb04f209ec31880c52132024a062c50d0c2e0724c0796892e56088472a408580b615fc0f8837f020615a4377816102161c346be845d0b65020e02d857f02d6018e081805b0afe021406281f3066605b42b481e70bee1bbcc1a97b92a0e143c5f181c306ca018c1bc8d770e2e057404181a31b2212dc80a936a8107143c0c7808309760e2c4c94063a71a3be4031827904f618c44c941f3866605b42b481e70bee1bbca83850f03860d948ad8941044a264a0f3c50f090d031604280c5020615a42fb86ef066605b4c1a857f02820de438b81c3216206f6287800b1bb63f5c7b68ff7031e11741238edb1d1e0b4405c8a0e828315a42fb83332f72143c0b6837d024a068c0a480b10e1a60441c581c30ad2088480a865c824b15a42fb850f031e45848e7870d0161031608180850ad217dc377816d0206143c19981c306ca040c2878f131afa3c84774845d048e08ec72740858afe1d0c081857f0666) (ReplayFast.packedGroup 6 0x744e2890b039a26a200ec01d071661940994017802e008c066801d0b7616b42b38134804f4b6c00ec0ad003a273401381f930ce009e04089ab004e00742dd85ad0c9a340a040c4170b7e16b400e86ab0b76192c7078ffa804f04940138910803b007400d80cf0112053400b85ad0102155448c8995130a154c43892850a024134427814b12de254482582b10662085c8994081803a033c013c103137d00760678089029a005c0138023003a245404088f5121622dc80888590012202c47f835906de23da067c91102820bac067848b0292230a0a0c2fb00360bac067848b29aa12341c589ab131e268405d83930e823a42067c089071a4c6c141827d0286033c48c801b11e9033e056931b01120e34141827d0286005c0138985019e13ec0a881408287005c01180870e8203349a94141871a036447f814103de050c97e81ab025a057c11a8eb8819f52f44c740ad80362442044c089015a033c02d89be819f002448540ad8112021c17580170b76009c01185ad003a15943a081eb0daa16646d6848b0c9e10a2044c911015a15540ae8141002e009c00d8985019e0544044814282bb0bac00b838f004e170c2e89032811304b400d8017003a25fc04480751bdd033e00d82eb02820e2c00b80230a2607a4ad0867b019e26049cf897e815b053400b80270046007402d89150102153402d850111fe40448a1885111fa209c05693c311f505363748aed05d5052e00d855500b6246427d8143084a05020a4c417002e16ec01185ad0c9e034410b81328287238c00d88d4828322dc00d88be826b1934b664133810e03d410c8c02824f309c04341259222006c4c7411bacfa3c8c77f84cd1e0d03d6a5b8086815b1aec8ee408f838644ea043cb35010e023c05681b7010e2cd400d8c4304aa577c07a40ad966a006c62191c9166a023c04380a6811f2cd400d808e810f2cd405680f518720614043801b18864bfcbc481212a022af207acb350036310c0048c5c819307b428f40ad966a006c6219157065e496415882812bb6002428f96b904b60964113827f0c6248b40568c5c818b455c1409258815b5c446214093a8fa5f042c8841a811f00246214087811e28a404980871741024e049856102d207a4ad180ad18d2310c00d88f9199d02b604981e90ac205a4ad181850df6359c2bf80ad1886031462881b6818b23e409740ad83d2148c28283cb0ac205a4ad181850df6142c1b1801b0c8a2cdc59792890ab6052c0608b2a8127024c0568523010e312a056c08717422af404981eb128224fc03a850b0ac24fbc6fc40938126310a043c0931886142c2b080870e7e577c5d487010b26574cbdc86f11c02326c35485d6810f024c62181850df615fc59a80872a02052c0db40878126310c0438185166a2afc62a8c33065e25144a3850b0ac202ac61d818517c60cac7eb8f1306f20eca043cb350126310c0c28367010e235c46c8ab50156061437d824e8157142c2b0832f0562455c09996b905ea09649154087810e06141b38c38810f14240af818503561aec2af809318862f8c195926700e64a7473790250eca148c3d28893277a19fc6dc960b024201440e280f5018a021c767832f2d71024e00d8b34811f0a1c621801b1665020e1318f971f361b2c7c7406d99d2006c5b7406b80ce006c37491c926964b4c336865719fe016c03540678dd2004c250850f30da1b142bd816d00ce55d4036857f29524d2c33681430626195cb7a808f05b1019e8e4806716c501b68e492d3018d019e8e4986d02da019c8e7819110722d145928569043e2cd41498209054a3b92033c6c52c76019a035c0c7005e2efc9ee8cf280ab262c00d890e808711ec671401580860a9400a4043866605b40e1403590ba066a00ac6c702da25a411383332a3e0ccc2fb8015006a300cc0e4035802a004c19984a10a1e05b495b9425006a17dc2b480430dde1c1c8c38f4729c22f8c7b88fbb04563e22021c01500260ccc250850f02da1b1c27983c70bee16dc2da85b10ad2402c014950704ba3d1cc0e401580260ccc250850f02da4adca1286c709e60f1c01a85b70b6a15a438580150be6402c90c84ba802b004c19984a10a1e05b495b94250d8e13cc1e380350e161c342fb8569008600549bb8d18808717dc2db85b50a1e15a42508043097610bc85690d3286a6072021c19310ba52ac5f140358bee169c2b491cf302206440c9925110ba2f8c058852b087e4f44a5580930cd21d2a00ac50f094205b42bc80ab0d8e16dc2da92b709e6152494483c701524862009c1490ad205b428781e7239e0ccc0d994770996005c00a8013006a1c1c1b5874a806b143c2b486fb0069004e2b4816d03ce0ccc28781b328ee132c37d8013006b0614152865c8027005400b84cb02920eac8e780670ad2599c250816d0a1e079c0218615066606cca3b9161002620e401a908100a9019e374836a80ab5cc47e6805500cd00d60a4856902da079c19980432b46005401a81bb03e9019e58c8b4316922cfc59d8b3d0a9e11fcbd9405580364f1c74780bf17f1010e2b4816d03ce0ccca8f40358ad2599c2658011001e143c25d838b1e022674377816d094219f401a85c5034e104418193a4806b16c42bc8414801301ac041800306660cbc18b80430afe4724004803500b6154c5ca811b28c63f545cb4035966a))) (q (ReplayFast.packedGroup 6 0x33e42b081a8804f15fc05180a6804300645b18b150012076c5be401986c6006c00c8b85162a019c010874d0036243c0f9402180362c940338255004e0d8c01783ad02d2006c48782990e9a1a3c0f4802126964534ad181e304fa1c12033c01b0e762df403380890dd205a4487836324e20cc4997934b03f251d40d081470e61019e00d873b16fa0d8c18e806716f600bc808814390b2202c976413996ea5f145b540198032006c58a801b13fe006c09c918d16ad04e600d83572aaa040e458880b00ff0dbc59240198e3e006c1b18b1503d21d2a007cd9d1b4a097c6c54003810e0d8c11e8003285a17a4a5d86a720da085c6ae8d99058600ac00787410e1a00649868103027209bc7e28ed700fe38b209cc087261a41fc1b18f9f1d923eb470d817d0272203c40a82c70fe23dd4196974d018504e67d996eb1292014c7d84103800617a46cc94bb0d4e41b473d823d0006003c38685e91b32021c00c930d0e82085c01594bb05863574a1683631ce239146f1807f82fa092c19687ef0f1a04e4081822e8033000c007870d0bd23664a5d86a720da08f40438379061a6002007c0030bd2357400580030bd235746cc800f29761a9c836942d047a41fca5e8019205e0d247478ed529a5006671786171fee3f5c76d96f71549003e00780030bd2085c0088d991aba52ec353906d285a08f483f82730286159401c8d770c5609d43278bcf06fe006420b846b08e2084c717831102e63e047618ea11f0e05f4128807e8427379c7488e691d663a520a1c0030bd235740054039abea3e6200cc617205e55ea007c23d06f9000e007907f0032179410b804f24aa004411e800318563684043828704920ac4afa400fa0fe00646d085e5042e013c00880392bea49541438ccd047a084c100818b0a7e0de46e9800f12b20e540a181fa842700642f2907f042e013c92a8287199a0de46ae9169001500e683f80190bca085c02792550dde0a1c1098ccd06f200e2109d07f0032179410b804f24aa0a1c11e800318560d14b1a856b231e0de4666401984021c5494680191b32169c2d485ab04260de410e86ef044253bc1a7421d810e355c0ff4213810e00646cc85a90b4e16ac1098d571b3608f4041c2392d7e020c7e986cb1fe9084e10086ef205a0884a77948480334a34001907f010e084c00c86ef2442371411d4019842641fc0438019009e087200cc21320fe021c00c821da4aa08ea00cc00305ce084c09382170b52097400c907920fe168438a821d047a021c986874129a248bc09382170b52097405285df20f253f454b81491c523fb4128800918350876109823d06f5084e38a8741251a000c83f83790426013c173821728a6021cc00907f04ee09d483c85a129fa2a5c0a48f1e8427495410e4003810e48fca5194b500062374c008379024d000e1098521042a0eac2d585a7294648fc3a094b5047a41fc10080870dde0884143800304560de411b85c108be2d0a11ed07f12723f8411e94a3296a091a11ec93920fe3f8492a823d050e0b848fb918f06ee333211ec93920fe3f8492a8087047a004402582472bea0a1c1248373199909266cf95730572098476284ab1f25091e92a80870e2a0dd411d423d927241fc7f09255010e085c60785a90bca0dd41bb81ff1aae08ee115828684735afc2578fa0833b50b42f48d5d033908de161923f0e7a1d04004816a846b285402d89ee845f002455541039072040c60d422baae60ae41378ed71fd212ac7fd42239fde3d8c1368fae811f3c8c774826d1e0d005e00b808e8157005c05540e7802e039a107c017041d088600b84608213005c084421f802e5b6a10dc017095904be00b812e81cb005c0724219802e0b7a010c0170041083600b8c0a8407005cbfc41f9802e17ba0f9c017268d079e00b864683b7005ca2f41d5802e30620e9c01728c9073600b937a8393005c76e41bd802e1caa0d9c0171325069e00b86fc834b005cb6441a3802e2e620d0c0172c31064600b90ac8317005c9474189802e48aa0c2c01723a1060e00b918882ff005c80a416f802e1712014c017005105ae0ae8b7c82c316bc936405f9eca017c7d8415d8586029a0a9c74d206105463cd8f6c829b5614661414bb00e02e43e1414982920fb423b847d1a55052669d88df0906348a0a1c18b21a242cc30b828f0bea5b2c07881db2ea10506a0d91ce8183154428080c0826b1b14101820702ea0c52099c50b08b904961028201019f50d404340ad9e8e021a040c081015a2d12040c081019e2eb40448ca303d630dc0448ca3019e2eb40f58125158e054c8028eb4824b033c5d6808919462d1400d80ad235231f2067c0810112328c5a280ad146e04942b080cf190e59248178464819f04940448ca3168a02b489184710a16021c0d580cf158e28dc05c815f0796141c03a8133192e53045188c8e8267037c4f195d4824b2d1404380cf158e28dc05c8c9d22ee30fa067c0ad010e022465194bd03da60a427c8ca8804f009c63e8089150a328a056c01b18fa0224651874107c10226013800918f9020663e802780362d12011c50b2abe55a40138023150d009e0f687a28047005c4878023170a1aec91a8b1503d604ba011c90f0e7e126200ec417017a18fc32880d31d11005e0928009002e049401389be802f049400b8009010e16ec2d6865329aa) (q (ReplayFast.packedGroup 6 0xe46758067803a021a023cb7b003633e201cc01f005d00b600c87ac80432c5401087ac80470384683401f80c6007c5c28039008e073c01180212351008e54381eb17061b744ff808700460204893868f003a2dec5b8850b0caa4614ad0847116d62dd44478b2480472e0c36e802d113e008c9f28b56805b07ac5c189ff010e4a2cab180ef003a2c945ba8b712366019a011cb83010e570c0168b7100462dea033d18516d5011e5c28039008e2e0c03381ed2a021e8c04b4067970a00e4023832f13fe021c54382650562455c92c8bcf244609fc140846f2226147cbc18b75164a164414a832b1d45011e58a8b830dba27fc0438081003a2dc40238a8702be449c5bd8a870a12053c35d832301da224439a93b6808f020428981ed230a56845b58b750d1e0d2c592403993fe2e14a5e8741150e00e4040808700062c9414a8209063e5daa01cd4bd150e1d0435d88c116ae48d4b048b14803f018c0ae8081008e007c064801f0102019c3a08b0100720cbc15891572ebe027c99982f4807300e404380b9010202149f28bdd065e0ac492c9157244609fc82c8d3f01be38dc1958c20810b00e404380b91a5e02145ee81eb1c9d02162ae8d55010e02e404081ab065e0ac492c9157179e488c13f828108de34fc06f933b1c761c8471f4067803e444c040403981022304539401f8102007c53994bd0e82159437689e705f604b476d94db266600e40748f9c803f020404380b900ce021404c80a71d1e007c069902f0db238bc05186ed05f650242ac8edb22e204b43d08d851605029e3a0841f1aa90266a5e81ed28a23552042c0870172026400c80848133021c05c80990e822f7458081eb1c9e272c09780412f0e308204cc08701723a3c069902f0db238bc04c80a3960201d468e4099810e02e4747801f0dda0beca048edb025a08a454d4067810e02e40408cd7297a1d043768ad505f604b40338bb703d6396c2078ebc80cf021c05c81ab074a2fca023c08702ba020403186fb008e019c0648a4519b202e400e8085198600642b183b880cf019c5228a75118e279c055932705f5019e043855f0df6019c04c80a3035606c434287a10f5641cc8a088a51d4e029c0a68ad525fa575499080d909d2331a053c32f0cfe0ac492c93f122ae30ac17b85df020e09cc10580c320d1028e5db8a9b264e0a1c48f80aa8133019c04c93e515a902660f580870172393c06991850db237e403a8cbd264e49cc80982872722137caaf40679606336403393e517bd019e043815f014e06c2023c0870abe1bec0318067008e026400e80a316062f7c8b8815f014f1e948c992671845028e04380b9035e157c57e8a9b178e45c48af87a50cfe4a2c8c992ff0a120a1c8be960b1b722f0c090839100ea060495084d10d960f6a04cc9e714ea0e9c506404780ce05740408063013229d4506835b0df6011c1678c530cfe090a04cc0870df602e400e808500322bf48af83b51a610216747982901a5019e031815d010207ac0ed832f02ea0f5cab1914d04ea070c13c844d0b2a021c37d81ff1dea194421d8433216646147278f1d1e42023405c93611bf1018e063808700ce353c5be808514de007469580b900c6022c6688aff25fe1d0c6a1800b1d1e4efc36c408b811605d45be808519a206bc0338d4f0dc6031c04386c501460cbc9a78d2b14de02e48af809903f1028e0338063021d022e0318067021e031c0318aff065e07c4789832b18350216063806716fa018c0458085014e0cbc473408b823a0562042c06300ce031cc17810e80c7019c6a7808501021a3c0318cd114de019c6a780870aae2df2042c0671a9e031c043806319a229bc042808b16fa350c05c8682810b35440338d4f018e021c0318cd114de2df408080b915fa2f5a031c0c700ce018c0638087010202140b5406780ce034c08c80a300ce34ac5be855d010e02fc0718d510ae6334437381af123a35a43d091410ae21ffc69d84050d7603bc9ad94fc8233031c08c80a38146038c6a880c7010e2f5c09f814706b63344889832f0562147c001837929320bda0a3c08716fa019c69580bf1d0204fe03380d281d3021c001815081c74724063406780ce031c05180e3066a0df406380e302f203a40dc80a31072350c5be855914de021c39e8d51027e065c668413f81c6028c4de81d281d3028c07180c700ce382a071c0c701c6334405189bd065e455c92c86ef04b6089c0d140e396fa2bfc05180c7010e26f40d7813f239235441ad8bd7065e05d49978a6f038602e40bf80e3050e0e9460d40e38d4e4884946818b03ca108407480e3031104fe063808708121b045374067827e0a44668806715fe031c14884f118360caca278f1280cf031c5be806717ae10241ad8442827f031c051911306f2147a08cd3e50147031c1578b7c804f0cf40668191013e0d3a00cc0190042009c0338bd700122efa033c05b137a06f4063402780420064013806701461cfc17940a385e615fc0438741216a335c52280a701720cd42618119050e04840e540678afe008400c8bbf010e1d040f6873f02ba28345ee8bdf0102157c36e86bb003a2f1c1da9185178614140ee40278afe008400c8027177e1d0439f8bdd059e5402013c1e9004e1cfc39d898b075a019c0408ccf03d205a40a3819f027d019e4c581e902d20aac451883d239a) (ReplayFast.packedGroup 6 0x35ac1308da481d7138426b83fb1b0e0fe2074cf9704c23ec2005c0c9010e002ca6794be81c7472400640e181c2425c9cd864f0e1242fa070c71108821942064c0c90013002403140cb80064f8a064c73f003f15fc00f40c78bca013c10b40c581a635ac14e89e080c3158403040c19fc2067205bc2070cf205ba055cc03010d029e66f807515b9028e6ce8da504c6374204cc12727d602b203dd00b27d5019e6c58dd104da3692019cd9d1ba2099c6c54025804a38a403d80671bd500960128032812f0ac419b408b9c5a386c1368e08811306441a8407b80f64824714407f9b6636d42a4407ba41201ea039c18f03ed01be6938a6d090611dc69a406781fa03dc6f0402581f60092019ce3d020a00ca032c4330935014621b91bc808f006c4ff4039830a460a016c01b16ad00969048e3d01e639d2011d23b001900862f290ae803b007454d8013160613148c58422803b279c0108b0100262c0c011808b098a021c39f86c524c6574c56a8657036a2a1c00e85d315de1e84817907310564f24579938f2d51008e0108b01150e06ac22780868043004c581811723922b82009c71f001b0034004801e801b004c0068b63004206dc009800d18fa0084682923100450086009800d18fa2d8c0108ae102ba0094b718bbe8043004c0068c7d16c6057401180130d76008433f800d16c61404b708851104e598c36940218026003463e8b630042154c0128bbf293641344278cf922020502010c01307d600360098b6300461aec006857f004a14043a58bbf250a5b8465a8851104e00b46829553004233e433f80b30d4a22143698ae102420c5c15882f51aba3d12016cb630a025b844279101010e06c4529402185621bbc0e3834c801b004c5b1802300aa018c01c800d00422efc01693c32c4a0514353850b26fa0144a8f81750ac2128409781cd0ba2080c2a381c7251a08942c88601008e1894690866e808f434c147402d8ac215cc682874517ca2b840168cb52e0a45046eb932107ea195c023867f2c1636e402881450ba2083c758845319e5011e96688a3113e437441383f717f900b689185610a1605d410692290d52175c18c915701d636e40288145043500860318013001a158401c8b630046073c0108d050e8a30dc0f783b9010d00860e785610a162d8cb1288390d4e048457081ef2b9232d4816852b285233ac6fd8c3d0cf633ca009c02f0026005600d80968027004c011857f002a008400d835706b22d5c58a915702ea4c7c13f89271ae9008600d965100fd005600980230afe006c044874b0d760304280964b242a2e0c5ab8b7b0dde15a400a8fa70da619fc38b401580360d6458a81430889004e00d802300c600b40098b830ac21d1400a8be5162a58fc1ac8102802b1aec00d801317062a1c043850906521584285859308e2006c14b80672b262dc4402842b205e4a2c8c9817b16d5004e00d804716ae1bbc02a85610a162674032802110720054009950706b2020418e806f205a45fc8bc82210bc6021c5b8925103ae08645ba406f8cfe566483040658036011c5ab899d0dde015435d85610a1612842bb8a8700ca44c458a81bb02ea48a4085867d069e036433f86a3080a18d4b84816f110e564495b882b0271019600d93c32b320192023c01b2c962d1441c80a3150d00b6031806f003600b45c18023008e026454380210f0a01ca04cc01b01462d5a039c01b22ce2d5a023c01b005a2e0c5bd80232b32011c00d8021004601cc040869507cd01ce02a81d2808f566400d8a87008e4f0c032d1651629011e00d8a8716f6020418d84fd00c900b601684c50df656640cd82a5064a01cc7d08e1b1e0e3ee497592dc805b008c00d85630a260a8c2c98be508e22c541ac8fde801b018c037801f008e00e45b1800d036e00b428985630e8a2f9481794c1177e338c67980df17fa5e443c1402d80460eb436e8b630ab2158c2b984c5025a00b404c8cb5035e032c952409980460eb4262802d16c613141d6856300461aec9198745062e4f142c9402d96c604b4245848f19e6338c4848bbf25fe32d41589229069209fc35d840d2465003600f80470072008c00684c5005a2d8c35d8559026202049e18bbf018e021605c8086805b2d8c0968cb5005a4ffc0cd402d8ab21e5c8809171010d003600f806f008e018c01c800d003e0faa006cb63082e008c02a82c3005a074c0d581cf0d7615644c68989093a15cc65a86c30dce4afc9ae8d852a4a4c440b281630f42036c45580b70fea20843ae800d0fca1d842d18623055a0d0a037c01f008e018c01c80230ae602141d6809916c633ac2ac80bb014e1aec27d80ab0a2600b40d580c5196a1b9c95f935d1b0a549498884d119e6206c3d080d9115607143688121080a17ec819806f19c63d7433083d8818b011c67580ab005a0ac41988b6319d602ec49380d32f220a948ab80c524464dbc73c8e4d04fe33cc2c8846c805b00b45df40ab96c602ec26280ab196a031c9e18bbe818f06ac1d2819a815702ec2ac849d035e572437388972f922efc67187a10ae233cc0ba86de814f00e400f8063010a0eb41f58099804602641ac9599054a021c069814b1ce5026600d8021162a131404c80a327862d5a051c32900361e141b440998036008408840858072021400d8b7100cf1bec0334097864e2c92042c6fb003e)))) (q (q (ReplayFast.packedGroup 6 0x1941a280512b02178c8c184ed0d6a01f4035c8f314a90196ac082fd05ee064c02e9094807f049437a8127019e179427181a680070a942bd86f5006200d4013851308ba034c2b182fb0006019404f80cd2666013401f80672862055201fc57b0dea009c018803500ca027c066804d2666144c22e80d30ac60bec001803f00d603dc62386ae80d75e44937403f807e027c999857b0dea00c401a80270a261174069856305f6000c00d90bf28620d1439482fd18f90196289845d01a6158c17d8003015a003ca59843f28625e44ab94003a9da0cf4001975f27d6012c044900b020222bc0658154807f00d40698563004e1bd42bd86e51eae0a9401f975f27d6028c805403f804e00d406985630dca3d5c0474035a47607d48f18031a5a2009c37a857b0062034c2b5803503ea35ec93494b3030e4e0c8c195ed0cae02c201ac5250d8a40a2018c0270062073c00c87de80634b440fa801b006202f47274031a5a207d401880e525a207d4013984300360a245288a2f27e601ac53640318402081401f402780ca00c40e781ef258a00c40e781ef00ca006c0138563017a034c72740278062019400d86f50af6009c26b850b0b1606ac0e78035017207bc72794b31d6a04b400e4035803600748f88a54804f00bc01880650dea576c0e781ef0172009c01a80d30ca2395a013c0b9039e07bc00d95a1230a393c19e80272a52010474d8df901be029a018d58d006101f622394b92c5e010a018c07d00ca006c37a857b03320a2454a8371017200c414f81331c9d01f6968806583ee06640d6801d005e02e406d81f700361bd403e80b3024204b40958cf718f615a491086a700c902ce03e81ab005e006c37a80b30f4241ccaea8aed19e102ce824802e80fb057c0d5802f0172154c281807d038a43b444a87a501f64f5a03ec02f0172006c19c871f025602cc4a5894f00f902ce01780b901b61bd4096812103ee006c2c580b30ad24884032c43d09822964b5e80651ca5036e0fb91e280fb140c00d939500fa3bc4091812901b603743a987f906bd045e0fa8722822b136400794b28227027c04e84d9001e42fa088d51f0cf9043e0fa93488217012c9c8405b80c6016c5b1403d886a0134964401f807a007a05bc0b71f71041e7db826f1d1903a60748e8682073c8c783826f1c9d0406173967a81fb18ac8a840f79ff63dac1368fb681db1cb45c3407b826e0f22001c00300f500f639f803c816f3a3c1378ffc8163018c01782d9003633cc28e8bbe812f11dc07640499ff209b47b4402b839e0062010d5db0cd2460c331802128ce02dc1a4828100560bbc92c402b8e66576c01094611a9a486c2c891830cd2198ca3380b7069209dc8fb8bcf010e138c01540358cce006c348402b815602c408980d28043460c39980872bb61bd42bd80f703aa163c15280350ca200846e391550bc6105c0158027009253d2015d791056e033c1cc8281005645640d994d105e2065404b4035a306021c152873301ee16442c785892bb6075437a8669006a08442f585e9004e111c07e4035af2202c408080ab28ee0134024828100820f2401a90b12ae504061a785452bb603d406983a9004d025e17f809705f903f6aed86f5056e19449dd82b1037e05dc014821105fa012405540f783ea07dc81497c28087010c67940f3a5fe0072076c55d017630f438e8121104a05c2075c73b2b9502f616d80bc81cf039c20940c79d3a03dc72d406d87d201b205fc54721a502f64fb80bd16b90256baf82e48073081412d803880f307d42d9407183ee16ca01ec7010d8a01c401e8079011a17a42ef81fa811b5d9c043403d807a0df203cc0710bb217840fd4071893201c48e4816080e3080410294ed01e9013e2d2800f038100f613b873680573eb470d8fb11d663dd200bc50b0ac2522433c90c90bb9000e07982a50056005c250800b075e05542f284a50942000c355402b818e005e25084a7007a013c01e84a100160ebc00b82e902a9005e01e93010056128400583af0402150427281550bd2005a027c04f05ce055a01ec03d00e209cc6ce80ed010d01c6015914a807b366c015803d285a4b1a01ec4a100160ebcaec8154805700ac0258da12722374401580870096085c2d494b505c201c46ab8d9d127257646cd84a100160ebc0aa8dd51b7635c46e78d6f022a372c09e803d02f202346af403d870a00f41cb874f101d01c62a0853f069900ae01584a1094e01e4ac7807080f31294250942280e300aca5180ea8057128400583af05860bb417082ef01d6021c0388d9d0056006c6ea8dcb02aa35ac6dd8d71255a17541438bfb017e045467080792e9101c62f282170022150429f834d2be900ae2f282170056128400583af03fa372c0aa8d6b1b7635c4956838516d22c8404a811500e201e409d40eb8a5e128400583af0a7a112c07540ed9ba209a46b5400ba0fe002a065c4a11b3a028c1d880ec818b03243a6400b8196002c17382ed226d002e04380cb01fa0bbc272810120a2002c062410181fa17a46ae40fd82aa03ce25083c881d7374425080eb02aa349a075d2e71ad5032e27084d72ab2443c1ff400b810e03ac247853d0a5e03cc22580fd054a032c00540fd8bca03b46ce84a327c6000c10b9791002257d4334874b1b6d03ce075843b010e03ccbaf80a281e70a940648dd881db) (q (ReplayFast.packedGroup 6 0x7e3888ff2802703cc0948e70800f03d4002c49704ea09dca7e400181e60002001c68d05f5000600f80050002013421f85e307620354068809d014219444ac818b0221000600f802f0026001c04d807527d600142ec8035000200e414b80fb001a016c00190d5021d00e66d38da51e0e03840ec8106806b007c0098075067a034c00285d9005e001c04d8577025203246d28f0701ee40bcb1b80e103b203c2009c0051eae007a002c005003e042c0094005825200d400f80131b3604ec07b8005005e08c401c848f0002025401580e48073034c00f4035800a602c00f4013805e00d404580ad00720a5413680f91d3e0a0c024861b04fe3cf402c8013099d00e6056801f029a0a047da8005007a3eb47a6809f011600d4999827f1d923a9402b80390276017c02e803b0b9100e60a6808b1b52019c002802f019604f403b830501ee0c1c1f24005805e00d400f8007013600e49f593910132022c026804b020a3eb47da87b504fe203c0028e5f1ee900e601c83cb003e00bc00380351f5e38a4111829504c63e541418ff104fe3e0cb0387cd109217246cd8fec8073007c0178007013603dc01c93eb044500e601c802f003e001c04d810527d6022a01cc02f000e007c03280c8803f00bc05c80c1005e06340a180bd0172051c0b380ff007230bcb4e80ed0e12007c02840ed805e02e40c680ff01d900e631580a5050600e412e40ff88e21644ac580ff1c9d00e600680390c9204aa05ec02f031a0514081859102ce049c0528143017a03142b586770e35051601780c10171050e0178167028a049c1418035017209fc0a18059029600347388e8b0e3e0a5419d4145805e059c0a280cf04fe053600280ca828b00bc05c8147028a19420a3cda501fe35aa0a2c02f031a179405c847102ce53c4617864f111a1c4484b81451ce23c34ac5801f83b2007a0a2c02f01fe393c0ec8591003d02e670d8de3052e02e407d413b9c3604ec7d841439c263dd407f8e6682830394081413f9b26152209ec13d027e386c1228f4c827f092c11f8e08827b38847ac82411f4104ee1e98fac82730ef407b4137a0520472099c51101ed04c60918081073e2d6407d407b87aa01ea01fc03f01ad04be5b8801b01b9002628883f88007002400141178012045a088c0090221043e004810e81630024058409580120252021c009008504b60048d6480e300240384079801201e2039c00900e504ae004815282530024bc8412380120eb2017c009005d047e00482da823b0024292411b80124aca08cc0092cc50456004951e82270024a9d4107801207d2080c009131503ce00482a481d700240f740dd801233aa06bc00919e5025e0048d048127002419b408980121d2a03dc009177d01d614683fd01ed01863628175255500c63c580890e7600c2023cc3d012e01ea016c009008e2d8c01680090202011c682402d80c201d401680f305f501d6075810680c3041c07581070ac2142c07b801d0972032a023c10701d60074362802d01ae041c049801b01ee011c03a847b061e2dec030823301ba38a2049c01b020e024c5ba40d78202035a075c1750a2607a439380eb2fd9041e080810700121d3482283311ae5041e0048d130cca0024080874d30b900de004803703c104069b2810100b503ae2bd81e301d6077a080d27d039e03dc00c801d01963dbc4028361010d01560048054805b002491d802d196903f60048cb4805b48ec01640fb80122d8a07bc3f101ed00860048021010d03de0048ce281db002416e40eb8a8203b2072c00903ed038e0af847d25764eba06ec5911c5d036e0048bfc819700240cd40c99f5e386c1e88fac808b010402280aa80b7002402d40c19f7203fc747406d801201b424184e6817b02f42f48fe101824d4c093870d00124d4c3a4812721461bcc2719474818302f42f48d5d0002002405e907f0bd2085409280c50ad61c34225874b01ca41e205ed4ab019e03f4055401f801207d4b4e400f80120804102800e8013007c00440b3a0fe24e47f0822a811b02347f740a7806a3b141318ec8811b047c742404f9f7247ec747403381c6003e00782a5019d003e027808d00661c24386800f010e15ac152811514b24bcc9099348811b0034046800f29da079a046d4bf010d013e0278087054a4cf2027c73b001900ce046800f010e15ac027874b0dd21c6c352869f051600cc07a900b0e9653b40668c9b056a18dca4f404f81120032007c00d2392003c15280cf010e02b437481130af6013c968810e801f0a9406780ad010e003c2bd86e9217e10ec089856b26ca438c3868081019e04540c38ecb05520c04002811b03b2001c11a40898aca03aa025c04b050602b203ec70700d7402c0c34065809a4e4201ac0651f6600d4bc84065806a0a9201fc01b16e900d60648ffc8063178424c40278dea159439d916901d617840e44021854a000c01a80310036019405580212b4a560435781071ff50086152800300ca02ac0138031007e096c334812500d605bc0c286bf00420302035c01b0bd617a4bc88fb71ce202e403540658036009c018803500060a9401f825b0a261bd42bd93e30ca21b3c3f1917b0732158c11693892b0201941a280510dca01f4224872d004101f601880350036009c00182a5007e4f8c32883990dea15ec367825b22f61f8c289822d2712) (ReplayFast.packedGroup 5 0x3f462380812aa20d2c02383c901ba12842b0905b2a0e132c4d38025005100ae44c9397113d00560008123002a01ec05a80eb003600ac5ab81b506aa270c798867f0d1a0204bf883c8805700bc03d80b501d60034623965b0102195c336803f00d2032a013c3a101ed00961e080f6803f0efc07b4013af720422008c3c32da900262b0850b197e559cad08dfa80070024001400f80c200b2005c02f08ee02ec091801b073e02042e580fd22be4bfc33f869b0b1500262b0836d0d1e0202000c001010d001e24780f6800b031400686e90032073cb4b8aed0cae02c2000c0f3000e00240558001000a011410b4005800e03cc00480ab0bd2001c00280248013004c00380f30146002400080050226002c374806a8017001c07980ad0012000437d808900163624aac82e120fe04a449c96bf2c163eb405384ab05f61d7c7cf400b8012044c000800701e602b46c380a30012001403e8082801303cc00380050e321bbc004918730e1002600380f3016d001e01780f30012001c005862b04ba0294027800b000e18ac12e80a9002241e40798009000a1c24a668399027d002e00480f3019e17946ae8000800f0004a67800901e6049400580f30012003ca5c80cf0c56049401594ab000e19240448185026d001e20e814901de001a007c00901e6033c002800f004e125c01580ef003d00ae00480f3022d009e3778005001203cc067862b001e193c2f0802b0e2d003e00480f3073204942169299022e002e013800c80130004ba38001008200bc079800501a6003c019843b087e10c408a800b019a0024934400b9b0e13840058f7308d203dc01a82970086373201ac5410a7e36ac6d783cf00fd00ae2c88722804b002438d401f8afa047401b80bf09ca4ad2009c09f030e0002004c6e90019001e1de8005206a11a49b491750cda150c2f185e1001204b2002c01f0ad215ac0038877000a11c42b28533005e034c00980f701e602dc093802b1b0e009412b943d011100ae017801301ee034c238887701e6050428a83f9077a032c036806f01660c9c986401f8ad6001c38880d301e62232009c4850831001e2b2856b0a6a001c009871101a6041ca5f94ab04ea00da009c56b049a15942b580d300f200ac0384007800e023c003856b0e22034ca554007800a15ac0038711005e034ca5f8275018d001e2b2856b0a6a034c03c92b900e100162b2856b0a62004c057801f000a00d400380aa806b03cc2b4856b10ee004c00280af0aca02dc000870f015e047c5b6822b00e6040a002c01f002602bc2b2856b0a621c4400094cf29560014a5f401f803e004c05780f30119004e2b580d30025))) (q (ReplayFast.packedGroup 4 0x60c0d240078002016c0e7800580321c9a001c0230003000c0008007005e0314006926301fa001470080d6800b01ec0da800300c6000400380970aa2003428e80e30cae007400295d2800f0004001807b0246041c05a40038006005408c8015001a000c18b807b005e001c06b80df001200441e480fb0356000404b802108ae55a407e80132e0a056c97b4011801a03ec0178001012e1a3401080fd010a457a004c07b005e03749b780fa800f003400a802f0006000404b86c5000e037407d80bb15da57b4299825501fa457c33f836d0d1a1b2c07582fb00123c82003c003062e0054080800d0d8a122c2058aed0cda4c6412a846709de04e491183130566032c08d805304fe09e4073808701d201040614003802a0034362801101fa000caf680d68007003400a801101fa596c32b807b005e000c00e815f09aa001c06e840708ee03ec0d58458800f04cc0018563000e03ac2ca4011802a03ec03d81b50672003400a802f000600740af85090202000404b857525fe0bec9fa813101d6142c2b0970508ae04846bc907306320fd40e893af043e101406c801101ad000e0008015012e0034362851302da03ec001802501ae57b457680fd0a72202408d8138804b003400a80fb0196000404b800300f600bc0d5816d02021b1406f802b259a) (q (ReplayFast.packedGroup 3 0x3940ba81e301b20034001801d00c61bfc01f847d258221643c4810d0195001600081cf000e001400e4007800e00260068001000600bcc2e95d304fa032c14c8fb8800f001c00683c90e76048c001802f003624340488086800f0154006873b000e158428584a1000600bc000812f065205d43628009001e416c22b803f08ee560c47280cb0972009c00f821e800f001c004c179000248ec00b809321e5001e00095690ac2142c0ba86c5026a115c10f905b019612e400f40038002040400180fd00b6003407d86ff0062035c04b8007003a4bfc2c5850b0ac20e7c04081750d8a002c22b905b01b6037425c9569003e) (ReplayFast.packedGroup 0 0x5005e00040e780090032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39172 : (runProg 6 (evenMask 217) (s39172,get4 s39172 0) p39172).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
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
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h16 h30 h56 h60 h64 h72 h78 h84 h86 h87 h91 h94 h95 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39172 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R (R (R Z7796 u30 30) u64 64) u94 94),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4766 u72 72) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1888,(R Z5383 u84 84),Z1888,Z1888⟩,⟨(R u113 Z2617 113),(R Z6777 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z167,Z3830,Z167,Z167⟩,⟨(R u87 Z1187 87),(R Z4913 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2062,Z5616,Z2062,Z2062⟩,⟨(R u60 Z2947 60),(R (R (R Z7001 u30 30) u94 94) u95 95),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z366,(R Z4156 u78 78),Z366,Z366⟩,⟨(R u91 Z1388 91),(R (R Z5052 u56 56) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z5781,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7328 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4560,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1675 u94 94) u95 95),(R Z5186 u78 78),(R (R Z1675 u94 94) u95 95),(R (R Z1675 u94 94) u95 95)⟩,⟨(R Z2457 u16 16),(R Z6288 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3393,(R Z7530 u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3668,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z959 u23 23),(R (R Z4804 u72 72) u86 86),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1962,(R (R (R Z5413 u56 56) u84 84) u120 120),Z1962,Z1962⟩,⟨(R u49 Z2694 49),(R (R Z6839 u30 30) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3877,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z4939 u84 84),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5642,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2982,(R Z7094 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z459,(R (R Z4240 u56 56) u120 120),Z459,Z459⟩,⟨(R u60 Z1428 60),(R (R Z5082 u78 78) u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2307 45),Z5816,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3226,(R (R (R Z7365 u16 16) u30 30) u94 94),Z3226,Z3226⟩⟩,⟨⟨Z614,(R (R Z4608 u56 56) u120 120),Z614,Z614⟩,⟨Z1771,(R (R (R Z5218 u56 56) u86 86) u120 120),Z1771,Z1771⟩,⟨(R u49 Z2496 49),Z6456,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3451,(R (R Z7643 u30 30) u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1001,(R Z4852 u72 72),Z1001,Z1001⟩,⟨Z1989,(R Z5468 u86 86),Z1989,Z1989⟩,⟨(R Z2755 u56 56),(R Z6900 u64 64),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z268,(R Z4016 u72 72),Z268,Z268⟩,⟨Z1305,Z4981,Z1305,Z1305⟩,⟨Z2206,Z5727,Z2206,Z2206⟩,⟨(R u107 (R u91 Z3041 91) 107),(R Z7201 u64 64),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨Z488,(R (R (R Z4356 u56 56) u86 86) u120 120),Z488,Z488⟩,⟨(R Z1491 u30 30),(R Z5120 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2324 109),(R (R Z5849 u56 56) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3306,Z7406,Z3306,Z3306⟩⟩,⟨⟨(R Z665 u78 78),Z4701,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u107 Z1819 107),Z5275,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2519 113),(R Z6540 u95 95),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3496,(R Z7696 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3773,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1098,(R Z4875 u72 72),Z1098,Z1098⟩,⟨Z2032,(R (R (R Z5504 u56 56) u86 86) u120 120),Z2032,Z2032⟩,⟨Z2827,Z6936,Z2827,Z2827⟩⟩,⟨⟨(R Z323 u23 23),Z4082,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1335,(R (R Z5017 u56 56) u120 120),Z1335,Z1335⟩,⟨(R u107 Z2232 107),Z5755,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3113 45),(R Z7292 u64 64),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4453 u56 56) u120 120),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1598 u23 23) u27 27),(R Z5152 u78 78),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u109 Z2356 109),(R Z6028 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3327,(R (R (R Z7453 u30 30) u94 94) u95 95),Z3327,Z3327⟩⟩,⟨⟨(R Z774 u95 95),(R Z4743 u72 72),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1864,Z5312,Z1864,Z1864⟩,⟨(R u113 Z2553 113),Z6719,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3557,(R (R (R Z7774 u30 30) u94 94) u95 95),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3618,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z894,(R Z4773 u72 72),Z894,Z894⟩,⟨Z1913,(R (R (R Z5393 u56 56) u84 84) u120 120),Z1913,Z1913⟩,⟨(R u60 Z2637 60),(R (R Z6784 u30 30) u94 94),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R Z189 u72 72),Z3859,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 Z1197 87),(R Z4919 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2076,Z5623,Z2076,Z2076⟩,⟨Z2956,(R (R Z7005 u30 30) u94 94),Z2956,Z2956⟩⟩,⟨⟨(R Z375 u16 16),(R Z4168 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u91 Z1401 91),(R (R Z5058 u78 78) u86 86),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z5788,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3186,(R Z7337 u16 16),Z3186,Z3186⟩⟩,⟨⟨Z596,(R (R Z4573 u56 56) u120 120),Z596,Z596⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5197 u84 84),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2477,Z6312,Z2477,Z2477⟩,⟨Z3399,(R Z7560 u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z982 91),(R (R (R (R Z4809 u56 56) u72 72) u86 86) u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1968,(R Z5433 u86 86),Z1968,Z1968⟩,⟨(R u113 Z2713 113),(R (R Z6850 u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3881,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1275 u27 27),(R Z4946 u84 84),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2155,(R (R Z5648 u56 56) u120 120),Z2155,Z2155⟩,⟨Z2992,(R Z7117 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z470,(R (R (R Z4300 u56 56) u84 84) u120 120),Z470,Z470⟩,⟨(R u60 Z1432 60),(R (R Z5087 u78 78) u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2311 45),Z5826,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3238,(R (R Z7375 u16 16) u95 95),Z3238,Z3238⟩⟩,⟨⟨Z618,Z4632,Z618,Z618⟩,⟨Z1776,Z5241,Z1776,Z1776⟩,⟨(R u113 Z2507 113),(R Z6464 u95 95),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3456,(R Z7651 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1005,(R Z4858 u72 72),Z1005,Z1005⟩,⟨Z1993,(R (R (R Z5477 u56 56) u86 86) u120 120),Z1993,Z1993⟩,⟨Z2777,(R Z6918 u16 16),Z2777,Z2777⟩⟩,⟨⟨Z272,(R (R (R Z4036 u56 56) u72 72) u120 120),Z272,Z272⟩,⟨Z1311,Z4989,Z1311,Z1311⟩,⟨(R u43 Z2216 43),Z5736,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u60 Z3061 60),(R (R Z7229 u30 30) u94 94),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z500,Z4426,Z500,Z500⟩,⟨(R (R Z1513 u94 94) u95 95),(R Z5126 u78 78),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u109 Z2328 109),(R (R Z5858 u56 56) u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3314 u120 120),Z7419,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4713 u56 56) u120 120),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1833,Z5290,Z1833,Z1833⟩,⟨(R u49 Z2523 49),(R Z6565 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3503,(R (R (R Z7704 u30 30) u64 64) u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3795,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1105,(R (R (R Z4885 u56 56) u72 72) u120 120),Z1105,Z1105⟩,⟨Z2044,Z5602,Z2044,Z2044⟩,⟨(R u87 Z2831 87),(R Z6958 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u87 Z343 87),Z4104,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1342,(R (R Z5025 u56 56) u120 120),Z1342,Z1342⟩,⟨(R u107 Z2236 107),Z5763,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3134 109),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u107 Z545 107),Z4464,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5159 u78 78),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 Z2361 109),(R (R Z6065 u30 30) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3352,(R (R Z7458 u30 30) u94 94),Z3352,Z3352⟩⟩,⟨⟨Z810,(R Z4749 u72 72),Z810,Z810⟩,⟨Z1873,(R Z5347 u84 84),Z1873,Z1873⟩,⟨(R u113 Z2557 113),(R Z6732 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3566,(R (R Z7778 u30 30) u94 94),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z929,(R (R Z4788 u72 72) u84 84),Z929,Z929⟩,⟨(R u109 Z1930 109),(R Z5401 u84 84),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6796,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z194,Z3863,Z194,Z194⟩,⟨Z1201,Z4924,Z1201,Z1201⟩,⟨(R Z2096 u120 120),Z5630,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u60 Z2960 60),(R Z7021 u64 64),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z406,(R (R (R Z4176 u56 56) u78 78) u120 120),Z406,Z406⟩,⟨(R u91 Z1410 91),(R Z5067 u78 78),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u107 Z2273 107),Z5802,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3198,(R (R (R Z7344 u16 16) u30 30) u94 94),Z3198,Z3198⟩⟩,⟨⟨Z603,Z4582,Z603,Z603⟩,⟨Z1731,(R (R (R Z5204 u56 56) u84 84) u120 120),Z1731,Z1731⟩,⟨Z2481,Z6324,Z2481,Z2481⟩,⟨Z3417,(R Z7596 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z993,(R Z4829 u72 72),Z993,Z993⟩,⟨Z1979,(R (R (R Z5439 u56 56) u86 86) u120 120),Z1979,Z1979⟩,⟨(R u113 Z2720 113),(R Z6877 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z249,Z3886,Z249,Z249⟩,⟨(R u91 Z1281 91),(R Z4951 u84 84),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2178,Z5711,Z2178,Z2178⟩,⟨(R Z2996 u124 124),(R (R (R Z7144 u30 30) u64 64) u94 94),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z475,(R Z4330 u86 86),Z475,Z475⟩,⟨(R u91 Z1442 91),(R (R Z5095 u78 78) u86 86),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2315 109),(R (R Z5834 u56 56) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3258,(R Z7390 u16 16),Z3258,Z3258⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4660 u56 56) u120 120),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1782,Z5246,Z1782,Z1782⟩,⟨(R u113 Z2511 113),Z6472,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3463,(R (R Z7655 u30 30) u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1009,(R Z4863 u72 72),Z1009,Z1009⟩,⟨Z2006,(R Z5488 u86 86),Z2006,Z2006⟩,⟨(R (R Z2784 u86 86) u120 120),(R Z6925 u16 16),(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z4044 u72 72),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1321,Z5006,Z1321,Z1321⟩,⟨(R u43 Z2223 43),(R (R Z5743 u56 56) u120 120),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7256 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z507 u78 78),Z4432,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1517 u94 94),(R Z5141 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2332 45),(R (R Z5865 u56 56) u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3318,Z7429,Z3318,Z3318⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4718 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1850,(R (R Z5299 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u49 Z2528 49),(R (R Z6586 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3519,(R (R Z7736 u30 30) u94 94),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z151,Z3811,Z151,Z151⟩,⟨Z1114,(R Z4896 u72 72),Z1114,Z1114⟩,⟨Z2049,Z5607,Z2049,Z2049⟩,⟨Z2893,(R (R Z6973 u30 30) u94 94),Z2893,Z2893⟩⟩,⟨⟨(R Z348 u72 72),Z4116,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1349,Z5034,Z1349,Z1349⟩,⟨(R u107 Z2240 107),Z5769,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3143 109),(R Z7308 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4520,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z5168 u56 56) u78 78) u120 120),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6198 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3372,(R Z7482 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R (R Z4753 u72 72) u78 78) u86 86),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1880,(R Z5368 u84 84),Z1880,Z1880⟩,⟨(R u49 Z2588 49),Z6762,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3585,(R (R Z7784 u30 30) u94 94),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z933 u84 84),(R (R Z4797 u72 72) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1953,(R Z5406 u84 84),Z1953,Z1953⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6819,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z207 1),Z3873,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1218,Z4932,Z1218,Z1218⟩,⟨(R (R Z2100 u72 72) u120 120),Z5636,(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨Z2965,(R Z7056 u16 16),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z437 65),Z4216,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1424,(R (R Z5075 u78 78) u84 84),Z1424,Z1424⟩,⟨(R u45 Z2299 45),Z5809,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3208 u94 94),(R (R Z7361 u16 16) u64 64),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z610,Z4596,Z610,Z610⟩,⟨Z1756,(R Z5212 u86 86),Z1756,Z1756⟩,⟨Z2485,Z6356,Z2485,Z2485⟩,⟨Z3434,(R (R Z7601 u30 30) u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z997,(R Z4836 u72 72),Z997,Z997⟩,⟨Z1984,(R (R (R Z5460 u56 56) u86 86) u120 120),Z1984,Z1984⟩,⟨Z2734,(R (R Z6892 u30 30) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z261,(R (R Z3992 u72 72) u86 86),Z261,Z261⟩,⟨Z1287,(R Z4958 u86 86),Z1287,Z1287⟩,⟨Z2202,Z5716,Z2202,Z2202⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z7182 u16 16),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨Z480,(R Z4348 u86 86),Z480,Z480⟩,⟨Z1466,(R Z5116 u78 78),Z1466,Z1466⟩,⟨(R u109 Z2320 109),Z5841,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3263 u95 95),Z7399,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u109 Z659 109),Z4688,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u43 Z1801 43),Z5266,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2515 113),(R Z6492 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3488,(R (R (R Z7659 u30 30) u64 64) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1082 87),(R Z4870 u72 72),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2020,(R (R (R Z5495 u56 56) u86 86) u120 120),Z2020,Z2020⟩,⟨Z2801,(R Z6930 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z300,(R Z4064 u86 86),Z300,Z300⟩,⟨(R Z1328 u30 30),Z5011,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u107 Z2227 107),(R (R Z5749 u56 56) u120 120),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7263 u30 30) u94 94),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z511 u78 78),Z4446,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1582,(R Z5146 u78 78),Z1582,Z1582⟩,⟨(R u45 Z2336 45),Z5972,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3323,(R (R Z7444 u30 30) u94 94),Z3323,Z3323⟩⟩,⟨⟨Z752,(R (R Z4735 u72 72) u84 84),Z752,Z752⟩,⟨Z1859,Z5305,Z1859,Z1859⟩,⟨(R u113 Z2549 113),(R (R (R Z6598 u30 30) u64 64) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3545,(R Z7742 u95 95),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z161,Z3818,Z161,Z161⟩,⟨(R u87 Z1180 87),(R Z4904 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2054,Z5611,Z2054,Z2054⟩,⟨(R u113 Z2928 113),(R Z6981 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z359,(R (R Z4130 u78 78) u86 86),Z359,Z359⟩,⟨(R Z1356 u94 94),(R (R Z5043 u56 56) u120 120),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u43 Z2244 43),(R (R Z5775 u56 56) u120 120),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3151 109),(R Z7315 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z565,(R (R Z4538 u56 56) u120 120),Z565,Z565⟩,⟨Z1671,(R Z5178 u78 78),Z1671,Z1671⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z6257 u16 16) u30 30) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3380,Z7507,Z3380,Z3380⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4760 u72 72) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1884,(R Z5374 u84 84),Z1884,Z1884⟩,⟨(R u113 Z2605 113),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3608,(R (R Z7791 u30 30) u94 94),Z3608,Z3608⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,Z7818,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4767 u72 72) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1889,(R Z5384 u84 84),Z1889,Z1889⟩,⟨Z2626,(R (R Z6778 u16 16) u64 64),Z2626,Z2626⟩⟩,⟨⟨Z176,Z3848,Z176,Z176⟩,⟨(R u87 Z1190 87),(R Z4914 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2064,Z5618,Z2064,Z2064⟩,⟨(R u60 Z2949 60),(R (R Z7002 u30 30) u94 94),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z369,(R Z4157 u78 78),Z369,Z369⟩,⟨(R u91 Z1390 91),(R (R Z5053 u56 56) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u43 Z2249 43),Z5782,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7332 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4562,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1676 u95 95),(R (R (R Z5188 u56 56) u78 78) u120 120),(R Z1676 u95 95),(R Z1676 u95 95)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6292 u16 16) u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3394,(R (R Z7533 u30 30) u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3670,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z960 u27 27),(R (R Z4806 u72 72) u86 86),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1964,(R (R (R Z5414 u56 56) u84 84) u120 120),Z1964,Z1964⟩,⟨(R u49 Z2700 49),Z6843,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3878,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z4941 u84 84),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5643 u56 56) u120 120),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2989,Z7108,Z2989,Z2989⟩⟩,⟨⟨Z460,(R Z4272 u84 84),Z460,Z460⟩,⟨(R u60 Z1429 60),(R (R Z5083 u78 78) u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2308 45),(R (R Z5819 u56 56) u120 120),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3232 u64 64),(R (R (R Z7366 u16 16) u30 30) u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z615,Z4616,Z615,Z615⟩,⟨Z1772,Z5236,Z1772,Z1772⟩,⟨(R u49 Z2499 49),(R (R Z6457 u30 30) u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3452,Z7646,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1002,(R Z4854 u72 72),Z1002,Z1002⟩,⟨Z1990,(R (R (R Z5469 u56 56) u86 86) u120 120),Z1990,Z1990⟩,⟨(R Z2757 u56 56),(R Z6901 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z269,(R Z4020 u72 72),Z269,Z269⟩,⟨Z1307,Z4985,Z1307,Z1307⟩,⟨(R u43 Z2212 43),(R (R Z5728 u56 56) u120 120),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3042 107),(R Z7214 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z489,(R Z4364 u86 86),Z489,Z489⟩,⟨Z1492,(R Z5122 u78 78),Z1492,Z1492⟩,⟨(R u109 Z2325 109),(R (R Z5853 u56 56) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3311 u120 120) u124 124),(R Z7410 u64 64),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4703,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u107 Z1827 107),(R (R Z5281 u56 56) u120 120),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2520 113),Z6544,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3498,(R (R (R Z7697 u30 30) u94 94) u95 95),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1099,(R Z4878 u72 72),Z1099,Z1099⟩,⟨Z2038,(R (R (R Z5505 u56 56) u86 86) u120 120),Z2038,Z2038⟩,⟨(R u87 Z2828 87),(R (R Z6937 u30 30) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u87 Z340 87),Z4084,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1336,Z5019,Z1336,Z1336⟩,⟨(R u107 Z2233 107),(R (R Z5757 u56 56) u120 120),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3115 45),(R Z7293 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4454 u56 56) u120 120),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1625,(R (R (R Z5153 u56 56) u78 78) u120 120),Z1625,Z1625⟩,⟨(R u109 Z2357 109),Z6044,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3328,(R (R Z7455 u30 30) u94 94),Z3328,Z3328⟩⟩,⟨⟨(R Z775 u95 95),(R Z4745 u72 72),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1867,(R (R (R (R Z5323 u56 56) u84 84) u86 86) u120 120),Z1867,Z1867⟩,⟨(R u113 Z2554 113),(R (R Z6722 u30 30) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3559,(R (R (R (R Z7775 u30 30) u64 64) u94 94) u95 95),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z906,(R Z4774 u72 72),Z906,Z906⟩,⟨(R u109 Z1918 109),(R Z5395 u84 84),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u60 Z2648 60),Z6788,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3860,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R u87 Z1198 87) u95 95),(R Z4920 u78 78),(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨Z2077,Z5624,Z2077,Z2077⟩,⟨(R u60 Z2957 60),(R (R Z7006 u30 30) u94 94),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4172 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R u91 Z1407 91) u95 95),(R Z5060 u78 78),(R (R u91 Z1407 91) u95 95),(R (R u91 Z1407 91) u95 95)⟩,⟨(R u107 Z2269 107),(R (R Z5792 u56 56) u120 120),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3189,(R Z7338 u16 16),Z3189,Z3189⟩⟩,⟨⟨Z597,(R (R Z4574 u56 56) u120 120),Z597,Z597⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5199 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2478,(R (R Z6314 u30 30) u94 94),Z2478,Z2478⟩,⟨Z3412,(R (R Z7569 u30 30) u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z35,Z3680,Z35,Z35⟩,⟨Z990,(R (R Z4812 u72 72) u86 86),Z990,Z990⟩,⟨Z1970,(R Z5436 u86 86),Z1970,Z1970⟩,⟨(R u113 Z2714 113),(R (R Z6851 u30 30) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3882,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1276 u27 27),(R Z4947 u84 84),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2175,(R (R Z5649 u56 56) u120 120),Z2175,Z2175⟩,⟨(R Z2993 u124 124),(R (R Z7128 u30 30) u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z471,(R Z4308 u84 84),Z471,Z471⟩,⟨(R u60 Z1433 60),(R (R Z5089 u78 78) u86 86),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2312 45),(R (R Z5828 u56 56) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3239,(R (R (R Z7376 u16 16) u64 64) u95 95),Z3239,Z3239⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4636 u56 56) u120 120),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1777,Z5242,Z1777,Z1777⟩,⟨(R u113 Z2508 113),Z6466,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3458,(R (R (R Z7652 u30 30) u94 94) u95 95),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1006,(R Z4859 u72 72),Z1006,Z1006⟩,⟨Z1994,(R Z5480 u86 86),Z1994,Z1994⟩,⟨(R Z2781 u120 120),(R Z6919 u16 16),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z273,(R Z4041 u72 72),Z273,Z273⟩,⟨Z1315,Z4990,Z1315,Z1315⟩,⟨(R u43 Z2218 43),Z5738,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u60 Z3067 60),(R (R Z7239 u30 30) u94 94),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z501,Z4429,Z501,Z501⟩,⟨(R (R Z1514 u94 94) u95 95),(R Z5138 u78 78),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨Z2329,(R (R Z5859 u56 56) u120 120),Z2329,Z2329⟩,⟨(R (R Z3315 u120 120) u124 124),Z7424,(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4714 u56 56) u120 120),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1837,(R (R Z5294 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u49 Z2525 49),(R (R Z6574 u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3505,(R (R (R Z7733 u30 30) u94 94) u95 95),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1107,(R Z4887 u72 72),Z1107,Z1107⟩,⟨Z2046,Z5603,Z2046,Z2046⟩,⟨(R u87 Z2832 87),Z6959,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z344,(R (R Z4106 u56 56) u120 120),Z344,Z344⟩,⟨Z1343,Z5027,Z1343,Z1343⟩,⟨(R u107 Z2237 107),(R (R Z5764 u56 56) u120 120),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3137 109),(R Z7302 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u107 Z547 107),Z4468,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z5161 u56 56) u78 78) u120 120),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2363 109),(R (R Z6066 u30 30) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3353,(R (R Z7459 u30 30) u94 94),Z3353,Z3353⟩⟩,⟨⟨Z813,(R Z4750 u72 72),Z813,Z813⟩,⟨Z1875,(R (R (R Z5348 u56 56) u84 84) u120 120),Z1875,Z1875⟩,⟨(R u113 Z2558 113),Z6736,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3569,(R (R (R Z7781 u30 30) u64 64) u94 94),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z930 u84 84) u86 86),(R (R Z4793 u72 72) u84 84),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨(R u109 Z1931 109),(R Z5402 u84 84),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z6797 u30 30) u94 94),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z195 1),Z3864,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1212,Z4926,Z1212,Z1212⟩,⟨(R Z2097 u72 72),Z5632,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u60 Z2961 60),(R Z7026 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4184 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u91 Z1411 91) u95 95),(R Z5068 u78 78),(R (R u91 Z1411 91) u95 95),(R (R u91 Z1411 91) u95 95)⟩,⟨(R u107 Z2275 107),(R (R Z5803 u56 56) u120 120),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3205,(R (R (R Z7353 u16 16) u30 30) u94 94),Z3205,Z3205⟩⟩,⟨⟨Z605,Z4584,Z605,Z605⟩,⟨Z1742,(R Z5206 u84 84),Z1742,Z1742⟩,⟨Z2482,Z6328,Z2482,Z2482⟩,⟨Z3418,(R (R Z7598 u30 30) u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3688,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z994,(R Z4830 u72 72),Z994,Z994⟩,⟨Z1981,(R Z5442 u86 86),Z1981,Z1981⟩,⟨(R u113 Z2725 113),(R Z6885 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z255,Z3970,Z255,Z255⟩,⟨(R u91 Z1283 91),(R Z4953 u86 86),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2179,Z5712,Z2179,Z2179⟩,⟨Z2997,(R Z7146 u95 95),Z2997,Z2997⟩⟩,⟨⟨Z476,(R Z4332 u86 86),Z476,Z476⟩,⟨(R u91 Z1445 91),(R (R Z5096 u78 78) u86 86),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2316 109),Z5837,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3260 u95 95),(R (R Z7391 u16 16) u64 64),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u45 Z633 45),Z4676,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1784,Z5260,Z1784,Z1784⟩,⟨(R u113 Z2512 113),Z6474,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3464,(R (R Z7656 u30 30) u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1065 u23 23),(R (R (R Z4864 u56 56) u72 72) u120 120),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2012,(R (R (R Z5490 u56 56) u86 86) u120 120),Z2012,Z2012⟩,⟨(R Z2785 u86 86),(R Z6926 u16 16),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R Z4048 u72 72),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1322,Z5007,Z1322,Z1322⟩,⟨(R u43 Z2224 43),Z5745,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R (R Z7257 u30 30) u94 94) u95 95),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z508 u78 78),Z4438,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1518 u95 95),(R Z5142 u78 78),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u45 Z2333 45),Z5868,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3319,Z7430,Z3319,Z3319⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4720 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1853,Z5301,Z1853,Z1853⟩,⟨(R u49 Z2529 49),(R (R Z6588 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3521,(R (R Z7737 u30 30) u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z158,Z3813,Z158,Z158⟩,⟨(R u87 Z1175 87),(R (R (R Z4899 u56 56) u72 72) u120 120),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2050,Z5608,Z2050,Z2050⟩,⟨(R u49 Z2902 49),(R Z6974 u95 95),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z354,Z4120,Z354,Z354⟩,⟨Z1353,(R (R Z5038 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u107 Z2241 107),(R (R Z5770 u56 56) u120 120),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3145 109),(R Z7310 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u107 Z556 107),Z4534,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1668,(R Z5170 u78 78),Z1668,Z1668⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6230 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3373,Z7502,Z3373,Z3373⟩⟩,⟨⟨(R Z826 u78 78),(R (R Z4755 u72 72) u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1881,(R (R (R Z5369 u56 56) u84 84) u120 120),Z1881,Z1881⟩,⟨(R u113 Z2602 113),(R Z6764 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3589,(R (R (R Z7786 u30 30) u64 64) u94 94),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3652,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z934 u86 86),(R (R Z4798 u72 72) u84 84),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1955,(R (R (R Z5408 u56 56) u84 84) u120 120),Z1955,Z1955⟩,⟨(R u49 Z2682 49),(R (R Z6820 u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3874,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1222 u23 23),(R (R Z4933 u56 56) u120 120),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R (R Z2101 u72 72) u120 120),Z5638,(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨Z2971,(R (R (R Z7059 u16 16) u30 30) u94 94),Z2971,Z2971⟩⟩,⟨⟨(R u65 Z440 65),Z4229,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1425,(R (R Z5077 u78 78) u84 84),Z1425,Z1425⟩,⟨(R u45 Z2300 45),Z5810,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3209 u94 94),(R (R (R (R Z7362 u16 16) u30 30) u94 94) u95 95),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z611,Z4600,Z611,Z611⟩,⟨Z1768,(R Z5214 u86 86),Z1768,Z1768⟩,⟨(R u49 Z2490 49),Z6364,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3436,(R (R Z7603 u30 30) u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z998,(R Z4837 u72 72),Z998,Z998⟩,⟨Z1985,(R Z5463 u86 86),Z1985,Z1985⟩,⟨Z2743,(R Z6893 u95 95),Z2743,Z2743⟩⟩,⟨⟨Z262,(R Z4000 u72 72),Z262,Z262⟩,⟨(R u91 Z1292 91),(R Z4961 u86 86),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2203,Z5720,Z2203,Z2203⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7186 u16 16),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨Z481,(R Z4350 u86 86),Z481,Z481⟩,⟨Z1477,(R Z5117 u78 78),Z1477,Z1477⟩,⟨(R u109 Z2321 109),(R (R Z5843 u56 56) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3293,Z7401,Z3293,Z3293⟩⟩,⟨⟨(R u109 Z660 109),Z4692,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u43 Z1804 43),Z5267,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2516 113),(R (R Z6498 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3489,(R Z7681 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1083 87),(R Z4871 u72 72),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2021,(R Z5498 u86 86),Z2021,Z2021⟩,⟨Z2804,(R (R Z6931 u16 16) u64 64),Z2804,Z2804⟩⟩,⟨⟨Z302,Z4070,Z302,Z302⟩,⟨(R Z1329 u30 30),Z5013,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u107 Z2228 107),Z5752,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3105,(R (R (R Z7264 u30 30) u64 64) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z512,Z4448,Z512,Z512⟩,⟨Z1588,(R Z5147 u78 78),Z1588,Z1588⟩,⟨(R u45 Z2337 45),Z5984,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3324,Z7447,Z3324,Z3324⟩⟩,⟨⟨Z755,(R (R Z4736 u72 72) u86 86),Z755,Z755⟩,⟨Z1861,Z5306,Z1861,Z1861⟩,⟨(R u113 Z2550 113),(R (R (R Z6600 u30 30) u64 64) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3546,(R (R Z7747 u64 64) u95 95),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z164,Z3821,Z164,Z164⟩,⟨(R u87 Z1181 87),(R (R Z4905 u78 78) u84 84),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2056,Z5612,Z2056,Z2056⟩,⟨(R u113 Z2937 113),(R (R Z6983 u30 30) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z360,(R Z4140 u78 78),Z360,Z360⟩,⟨Z1357,Z5045,Z1357,Z1357⟩,⟨(R u60 (R u43 Z2245 43) 60),Z5777,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3158,(R (R Z7319 u16 16) u64 64),Z3158,Z3158⟩⟩,⟨⟨Z573,(R (R Z4540 u56 56) u120 120),Z573,Z573⟩,⟨(R (R Z1672 u94 94) u95 95),(R (R (R Z5179 u56 56) u78 78) u120 120),(R (R Z1672 u94 94) u95 95),(R (R Z1672 u94 94) u95 95)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3382,(R Z7511 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4761 u72 72) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1885,(R Z5376 u84 84),Z1885,Z1885⟩,⟨(R u113 Z2613 113),(R Z6773 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3609,(R (R Z7792 u30 30) u94 94),Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,(R Z7839 u64 64),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4768 u72 72) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1890,(R Z5389 u84 84),Z1890,Z1890⟩,⟨Z2628,Z6779,Z2628,Z2628⟩⟩,⟨⟨Z182,Z3854,Z182,Z182⟩,⟨(R u87 Z1193 87),(R Z4916 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2067,Z5620,Z2067,Z2067⟩,⟨(R u60 Z2950 60),(R (R Z7003 u30 30) u94 94),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z372,(R Z4160 u78 78),Z372,Z372⟩,⟨(R u91 Z1394 91),Z5056,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z5784 u56 56) u120 120),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7333 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4568,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5189 u56 56) u78 78) u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6296,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3395,(R (R (R Z7538 u30 30) u64 64) u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3671,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 (R u87 Z979 87) 91),(R (R Z4807 u72 72) u86 86),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1965,(R Z5417 u84 84),Z1965,Z1965⟩,⟨(R u113 Z2708 113),(R Z6847 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3879,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R (R Z1253 u72 72) u84 84) u86 86) u120 120),(R Z4943 u84 84),(R (R (R (R Z1253 u72 72) u84 84) u86 86) u120 120),(R (R (R (R Z1253 u72 72) u84 84) u86 86) u120 120)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5645,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2990,(R (R Z7109 u30 30) u94 94),Z2990,Z2990⟩⟩,⟨⟨Z466,(R Z4276 u84 84),Z466,Z466⟩,⟨Z1430,(R (R (R (R Z5084 u56 56) u78 78) u84 84) u120 120),Z1430,Z1430⟩,⟨(R u45 Z2309 45),Z5821,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3234 u64 64),(R (R (R Z7368 u16 16) u30 30) u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z616,Z4624,Z616,Z616⟩,⟨Z1774,Z5238,Z1774,Z1774⟩,⟨(R u49 Z2505 49),(R (R Z6458 u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3454,Z7647,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1003,(R (R (R Z4855 u56 56) u72 72) u120 120),Z1003,Z1003⟩,⟨Z1991,(R Z5472 u86 86),Z1991,Z1991⟩,⟨(R Z2760 u56 56),(R (R Z6908 u30 30) u94 94),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z270,(R Z4032 u72 72),Z270,Z270⟩,⟨Z1309,Z4986,Z1309,Z1309⟩,⟨(R u43 Z2213 43),Z5733,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R (R Z7218 u30 30) u94 94),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨Z495,(R Z4366 u86 86),Z495,Z495⟩,⟨Z1509,(R (R (R Z5123 u56 56) u78 78) u120 120),Z1509,Z1509⟩,⟨(R u109 Z2326 109),Z5855,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3312 u120 120) u124 124),Z7411,(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4704,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u107 Z1828 107),Z5283,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2521 113),Z6548,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3500,(R (R Z7701 u30 30) u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3793,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1101,(R (R (R Z4879 u56 56) u72 72) u120 120),Z1101,Z1101⟩,⟨Z2041,Z5598,Z2041,Z2041⟩,⟨(R u87 Z2829 87),Z6942,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z341,Z4092,Z341,Z341⟩,⟨Z1337,Z5022,Z1337,Z1337⟩,⟨(R u107 Z2234 107),Z5759,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3119 45),(R Z7295 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4455 u56 56) u120 120),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1630,(R Z5156 u78 78),Z1630,Z1630⟩,⟨(R u109 Z2358 109),Z6056,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3339,(R (R Z7456 u30 30) u94 94),Z3339,Z3339⟩⟩,⟨⟨(R Z776 u95 95),(R Z4746 u72 72),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1869,(R Z5341 u84 84),Z1869,Z1869⟩,⟨(R u113 Z2555 113),Z6725,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3560,(R (R Z7776 u30 30) u94 94),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z907,(R (R (R Z4780 u56 56) u72 72) u120 120),Z907,Z907⟩,⟨(R u109 Z1924 109),(R Z5398 u84 84),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2651 u56 56),(R Z6792 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3861,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R (R u87 Z1199 87) u95 95),(R Z4921 u84 84),(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨Z2080,Z5627,Z2080,Z2080⟩,⟨(R u60 Z2958 60),(R (R Z7007 u30 30) u94 94),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z378 u16 16),(R (R (R Z4173 u56 56) u78 78) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R u91 Z1408 91) u95 95),(R Z5062 u78 78),(R (R u91 Z1408 91) u95 95),(R (R u91 Z1408 91) u95 95)⟩,⟨(R u107 Z2270 107),(R (R Z5798 u56 56) u120 120),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3195,(R Z7339 u16 16),Z3195,Z3195⟩⟩,⟨⟨Z599,(R (R Z4575 u56 56) u120 120),Z599,Z599⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5202 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2479,(R (R Z6316 u30 30) u94 94),Z2479,Z2479⟩,⟨Z3413,Z7574,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3682,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z991,(R Z4827 u72 72),Z991,Z991⟩,⟨Z1972,(R Z5437 u86 86),Z1972,Z1972⟩,⟨(R u113 Z2718 113),(R (R Z6852 u30 30) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z244,Z3883,Z244,Z244⟩,⟨(R Z1278 u27 27),(R (R (R Z4948 u56 56) u84 84) u120 120),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2176,Z5652,Z2176,Z2176⟩,⟨(R Z2994 u124 124),(R (R Z7139 u30 30) u94 94),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z472,(R Z4312 u84 84),Z472,Z472⟩,⟨(R Z1434 u27 27),(R (R Z5091 u78 78) u86 86),(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u109 Z2313 109),Z5830,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3242,(R Z7383 u16 16),Z3242,Z3242⟩⟩,⟨⟨(R u45 Z627 45),Z4644,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1780,(R (R Z5243 u56 56) u120 120),Z1780,Z1780⟩,⟨(R u113 Z2509 113),Z6468,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3460,(R (R Z7653 u30 30) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1007,(R Z4860 u72 72),Z1007,Z1007⟩,⟨Z1995,(R (R (R Z5484 u56 56) u86 86) u120 120),Z1995,Z1995⟩,⟨(R (R Z2782 u86 86) u120 120),(R Z6920 u16 16),(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R Z4042 u72 72),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1316,Z5002,Z1316,Z1316⟩,⟨(R u43 Z2221 43),(R (R Z5739 u56 56) u120 120),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u60 Z3068 60),(R (R Z7248 u30 30) u94 94),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z505,Z4430,Z505,Z505⟩,⟨(R (R Z1515 u94 94) u95 95),(R Z5139 u78 78),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u45 Z2330 45),Z5862,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R Z7425 u30 30) u94 94),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4716 u56 56) u120 120),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1847,Z5296,Z1847,Z1847⟩,⟨(R u49 Z2526 49),(R (R Z6578 u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3506,(R (R Z7734 u30 30) u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z139,Z3800,Z139,Z139⟩,⟨Z1108,(R (R (R Z4890 u56 56) u72 72) u120 120),Z1108,Z1108⟩,⟨Z2047,(R (R Z5604 u56 56) u120 120),Z2047,Z2047⟩,⟨(R u87 Z2833 87),(R (R Z6962 u30 30) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4108 u56 56) u120 120),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1347,Z5029,Z1347,Z1347⟩,⟨(R u107 Z2238 107),Z5766,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3139 109),(R Z7303 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4514,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5166 u78 78),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R Z2381 u78 78),(R (R Z6068 u30 30) u94 94),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3357,(R (R (R Z7460 u30 30) u64 64) u94 94),Z3357,Z3357⟩⟩,⟨⟨Z822,(R (R Z4751 u72 72) u78 78),Z822,Z822⟩,⟨Z1876,(R Z5350 u84 84),Z1876,Z1876⟩,⟨(R u49 Z2576 49),(R (R Z6739 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3570,(R (R Z7782 u30 30) u94 94),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z931 u84 84) u86 86),(R (R Z4794 u72 72) u84 84),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1939,(R Z5403 u84 84),Z1939,Z1939⟩,⟨(R (R Z2678 u84 84) u124 124),Z6801,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z200 1),Z3866,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1213,Z4927,Z1213,Z1213⟩,⟨(R (R Z2098 u72 72) u120 120),Z5633,(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨(R u60 Z2962 60),(R Z7030 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4188 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u91 Z1412 91) u95 95),(R (R (R Z5069 u56 56) u78 78) u120 120),(R (R u91 Z1412 91) u95 95),(R (R u91 Z1412 91) u95 95)⟩,⟨(R u107 Z2277 107),Z5805,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3206 u94 94),(R (R Z7354 u16 16) u95 95),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z608,Z4588,Z608,Z608⟩,⟨Z1754,(R Z5209 u86 86),Z1754,Z1754⟩,⟨Z2483,Z6332,Z2483,Z2483⟩,⟨Z3432,(R (R Z7599 u30 30) u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3691,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z995,(R Z4833 u72 72),Z995,Z995⟩,⟨Z1982,(R Z5456 u86 86),Z1982,Z1982⟩,⟨(R u113 Z2726 113),Z6889,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z256,(R Z3976 u72 72),Z256,Z256⟩,⟨(R u91 Z1284 91),(R Z4955 u86 86),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2197,(R (R Z5713 u56 56) u120 120),Z2197,Z2197⟩,⟨(R Z2998 u124 124),(R (R (R Z7179 u16 16) u30 30) u94 94),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z477,(R Z4336 u86 86),Z477,Z477⟩,⟨Z1451,(R (R (R (R Z5098 u56 56) u78 78) u86 86) u120 120),Z1451,Z1451⟩,⟨(R u109 Z2317 109),Z5838,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3261 u95 95),(R (R Z7394 u16 16) u64 64),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4678 u56 56) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u43 Z1789 43),Z5263,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2513 113),Z6476,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3465,(R (R Z7657 u30 30) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z87,Z3762,Z87,Z87⟩,⟨Z1067,(R Z4866 u72 72),Z1067,Z1067⟩,⟨Z2017,(R Z5493 u86 86),Z2017,Z2017⟩,⟨(R (R Z2786 u86 86) u120 120),(R Z6927 u16 16),(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4052 u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1323,(R (R Z5008 u56 56) u120 120),Z1323,Z1323⟩,⟨(R u43 Z2225 43),Z5746,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u60 Z3076 60),(R (R Z7259 u30 30) u94 94),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z509,Z4440,Z509,Z509⟩,⟨Z1575,(R Z5143 u78 78),Z1575,Z1575⟩,⟨(R u45 Z2334 45),(R (R Z5871 u56 56) u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3321,(R Z7433 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R Z748 u16 16),Z4732,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1856,Z5302,Z1856,Z1856⟩,⟨(R u49 Z2530 49),(R (R Z6594 u30 30) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3524,(R (R Z7739 u30 30) u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z159,Z3816,Z159,Z159⟩,⟨(R u87 Z1177 87),(R (R (R Z4900 u56 56) u72 72) u120 120),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2051,Z5609,Z2051,Z2051⟩,⟨(R u113 Z2921 113),Z6976,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z356,(R Z4124 u78 78),Z356,Z356⟩,⟨(R Z1354 u94 94),Z5040,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2242,Z5772,Z2242,Z2242⟩,⟨(R u109 Z3147 109),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4536,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1669,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1669,Z1669⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6236 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3375,(R (R Z7503 u30 30) u94 94),Z3375,Z3375⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z4757 u72 72) u78 78),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1882,(R Z5371 u84 84),Z1882,Z1882⟩,⟨(R u113 Z2603 113),(R Z6767 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3591,(R (R Z7787 u30 30) u94 94),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3654,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z957 u23 23) u27 27),(R (R Z4800 u72 72) u86 86),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1956,(R Z5410 u84 84),Z1956,Z1956⟩,⟨(R u49 Z2687 49),Z6824,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3875,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1223 u23 23) u56 56),Z4935,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5639 u56 56) u120 120),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2978,(R (R Z7067 u16 16) u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z449 65),Z4231,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u60 Z1426 60),(R (R Z5079 u78 78) u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2301 45),(R (R Z5812 u56 56) u120 120),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3210 u94 94),(R (R (R Z7363 u16 16) u30 30) u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z612,Z4604,Z612,Z612⟩,⟨Z1769,(R Z5216 u86 86),Z1769,Z1769⟩,⟨(R u49 Z2492 49),(R (R Z6414 u30 30) u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3437,(R (R (R Z7604 u30 30) u64 64) u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z999,(R Z4849 u72 72),Z999,Z999⟩,⟨Z1986,(R Z5464 u86 86),Z1986,Z1986⟩,⟨Z2752,Z6895,Z2752,Z2752⟩⟩,⟨⟨Z263,(R Z4010 u72 72),Z263,Z263⟩,⟨(R u91 Z1293 91),(R (R (R Z4962 u56 56) u86 86) u120 120),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2204,(R (R Z5721 u56 56) u120 120),Z2204,Z2204⟩,⟨(R u60 (R u43 Z3007 43) 60),(R (R Z7187 u16 16) u64 64),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨Z483,(R Z4352 u86 86),Z483,Z483⟩,⟨(R Z1489 u30 30),(R Z5118 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2322 109),Z5845,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3294,(R (R Z7402 u30 30) u94 94),Z3294,Z3294⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4694 u56 56) u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u107 Z1815 107),Z5271,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2517 113),(R (R Z6534 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3491,(R (R Z7688 u30 30) u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3767,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1093 u86 86),(R (R (R Z4872 u56 56) u72 72) u120 120),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2022,(R (R (R Z5499 u56 56) u86 86) u120 120),Z2022,Z2022⟩,⟨(R (R Z2809 u23 23) u56 56),Z6933,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z305,Z4072,Z305,Z305⟩,⟨(R Z1330 u30 30),Z5014,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2229 107),Z5753,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u45 Z3108 45),(R Z7282 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u43 Z516 43),Z4449,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z5149 u78 78),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u45 Z2338 45),Z5992,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3325,Z7448,Z3325,Z3325⟩⟩,⟨⟨Z772,(R Z4738 u72 72),Z772,Z772⟩,⟨Z1862,(R (R Z5308 u56 56) u120 120),Z1862,Z1862⟩,⟨(R u113 Z2551 113),Z6713,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3550,(R Z7762 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z165,Z3823,Z165,Z165⟩,⟨(R u87 Z1184 87),(R Z4908 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2058,(R (R Z5613 u56 56) u120 120),Z2058,Z2058⟩,⟨Z2942,(R (R Z6992 u30 30) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z363,(R Z4148 u78 78),Z363,Z363⟩,⟨(R Z1358 u94 94),Z5046,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2246 43),Z5778,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3163,(R Z7320 u16 16),Z3163,Z3163⟩⟩,⟨⟨Z579,Z4554,Z579,Z579⟩,⟨(R (R Z1673 u94 94) u95 95),(R (R (R Z5183 u56 56) u78 78) u120 120),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3388,Z7525,Z3388,Z3388⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4763 u72 72) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1886,(R (R (R Z5378 u56 56) u84 84) u120 120),Z1886,Z1886⟩,⟨(R u113 Z2614 113),(R Z6774 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3612,(R (R (R Z7793 u30 30) u64 64) u94 94),Z3612,Z3612⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3617,(R Z7842 u64 64),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4771 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z1892 45),(R Z5392 u84 84),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u60 Z2636 60),Z6781,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3858,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R (R u87 Z1196 87) u95 95),(R (R (R Z4917 u56 56) u78 78) u120 120),(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨(R Z2072 u56 56),(R (R Z5621 u56 56) u120 120),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2952,(R (R Z7004 u30 30) u94 94),Z2952,Z2952⟩⟩,⟨⟨(R Z374 u16 16),(R Z4166 u78 78),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u91 Z1395 91),(R (R Z5057 u78 78) u84 84),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u43 Z2251 43),(R (R Z5785 u56 56) u120 120),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3185,(R (R (R Z7334 u16 16) u30 30) u94 94),Z3185,Z3185⟩⟩,⟨⟨(R Z591 u16 16),Z4572,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5192 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6304,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3397,(R Z7551 u64 64),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 (R u87 Z980 87) 91),(R (R Z4808 u72 72) u86 86),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1967,(R Z5432 u86 86),Z1967,Z1967⟩,⟨(R u113 Z2712 113),(R (R Z6849 u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3880,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,(R Z4944 u84 84),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5646,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2991,Z7112,Z2991,Z2991⟩⟩,⟨⟨Z469,(R Z4292 u84 84),Z469,Z469⟩,⟨(R u60 Z1431 60),(R (R Z5086 u78 78) u84 84),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2310 45),(R (R Z5824 u56 56) u120 120),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3236 u64 64),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z617,Z4628,Z617,Z617⟩,⟨Z1775,Z5239,Z1775,Z1775⟩,⟨(R u113 Z2506 113),(R (R Z6460 u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3455,Z7649,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1004,(R Z4857 u72 72),Z1004,Z1004⟩,⟨Z1992,(R Z5476 u86 86),Z1992,Z1992⟩,⟨Z2768,Z6911,Z2768,Z2768⟩⟩,⟨⟨Z271,(R (R (R Z4034 u56 56) u72 72) u120 120),Z271,Z271⟩,⟨Z1310,(R (R Z4987 u56 56) u120 120),Z1310,Z1310⟩,⟨(R u43 Z2214 43),(R (R Z5734 u56 56) u120 120),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 (R u91 Z3045 91) 107),Z7228,(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨Z499,(R Z4368 u86 86),Z499,Z499⟩,⟨Z1510,(R Z5125 u78 78),Z1510,Z1510⟩,⟨(R u109 Z2327 109),Z5856,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3313 u124 124),(R (R Z7414 u30 30) u94 94),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4708,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u107 Z1830 107),(R (R Z5288 u56 56) u120 120),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2522,Z6552,Z2522,Z2522⟩,⟨Z3501,(R (R Z7703 u30 30) u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1102,(R Z4881 u72 72),Z1102,Z1102⟩,⟨Z2043,Z5601,Z2043,Z2043⟩,⟨Z2830,(R (R Z6950 u30 30) u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u87 Z342 87),Z4100,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1341,Z5023,Z1341,Z1341⟩,⟨(R u107 Z2235 107),Z5761,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u45 Z3121 45),(R Z7297 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4456 u56 56) u120 120),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5157 u78 78),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u109 Z2360 109),Z6064,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3351,(R (R Z7457 u30 30) u94 94),Z3351,Z3351⟩⟩,⟨⟨Z809,(R (R (R Z4747 u56 56) u72 72) u120 120),Z809,Z809⟩,⟨Z1870,(R Z5346 u84 84),Z1870,Z1870⟩,⟨(R u113 Z2556 113),(R Z6730 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3564,(R (R Z7777 u30 30) u94 94),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z908,(R (R Z4786 u72 72) u84 84),Z908,Z908⟩,⟨(R u109 Z1925 109),(R (R (R Z5399 u56 56) u84 84) u120 120),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6794,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3862,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R (R u87 Z1200 87) u95 95),(R Z4922 u86 86),(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨Z2086,(R (R Z5628 u56 56) u120 120),Z2086,Z2086⟩,⟨(R u60 Z2959 60),(R (R (R Z7008 u30 30) u64 64) u94 94),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z379 u16 16),(R (R (R Z4174 u56 56) u78 78) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R u91 Z1409 91) u95 95),(R Z5066 u78 78),(R (R u91 Z1409 91) u95 95),(R (R u91 Z1409 91) u95 95)⟩,⟨(R u107 Z2272 107),Z5801,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3196,(R (R Z7342 u16 16) u64 64),Z3196,Z3196⟩⟩,⟨⟨Z602,(R (R Z4576 u56 56) u120 120),Z602,Z602⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5203 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2480,(R Z6320 u95 95),Z2480,Z2480⟩,⟨Z3415,(R (R Z7588 u30 30) u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3683,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z992,(R Z4828 u72 72),Z992,Z992⟩,⟨Z1975,(R Z5438 u86 86),Z1975,Z1975⟩,⟨(R u113 Z2719 113),(R (R (R Z6855 u30 30) u64 64) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z247,Z3885,Z247,Z247⟩,⟨(R Z1280 u27 27),(R Z4950 u84 84),(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨Z2177,Z5709,Z2177,Z2177⟩,⟨(R Z2995 u124 124),(R (R Z7143 u30 30) u94 94),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z474,(R Z4320 u86 86),Z474,Z474⟩,⟨(R u91 Z1440 91),(R (R Z5094 u78 78) u86 86),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2314 109),(R (R Z5833 u56 56) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3248,(R Z7386 u16 16),Z3248,Z3248⟩⟩,⟨⟨(R u45 Z628 45),Z4648,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1781,Z5245,Z1781,Z1781⟩,⟨(R u113 Z2510 113),Z6470,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3462,(R (R Z7654 u30 30) u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1008,(R Z4861 u72 72),Z1008,Z1008⟩,⟨Z1996,(R Z5487 u86 86),Z1996,Z1996⟩,⟨(R (R Z2783 u86 86) u120 120),(R (R (R Z6923 u16 16) u30 30) u94 94),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4043 u72 72),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1317,Z5005,Z1317,Z1317⟩,⟨(R u43 Z2222 43),Z5741,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7255,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z506 u78 78),Z4431,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1516 u94 94) u95 95),(R Z5140 u78 78),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u45 Z2331 45),(R (R Z5864 u56 56) u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3317,Z7428,Z3317,Z3317⟩⟩,⟨⟨Z724,(R (R Z4717 u56 56) u120 120),Z724,Z724⟩,⟨Z1849,Z5298,Z1849,Z1849⟩,⟨(R u49 Z2527 49),(R (R Z6582 u30 30) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3517,(R (R Z7735 u30 30) u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3810,Z141,Z141⟩,⟨Z1111,(R (R (R Z4894 u56 56) u72 72) u120 120),Z1111,Z1111⟩,⟨Z2048,Z5606,Z2048,Z2048⟩,⟨(R Z2834 u120 120),Z6967,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u87 Z346 87),Z4114,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1348,(R (R Z5032 u56 56) u120 120),Z1348,Z1348⟩,⟨(R u107 Z2239 107),Z5768,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3141 109),(R (R Z7306 u16 16) u64 64),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u107 Z551 107),Z4516,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5167 u78 78),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6134 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3359,(R Z7478 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R (R Z4752 u72 72) u78 78) u84 84),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1879,(R Z5351 u84 84),Z1879,Z1879⟩,⟨(R u49 Z2579 49),(R (R Z6755 u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3582,(R (R Z7783 u30 30) u94 94),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z932 u84 84) u86 86),(R (R (R (R Z4795 u56 56) u72 72) u84 84) u120 120),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1943,(R (R (R Z5404 u56 56) u84 84) u120 120),Z1943,Z1943⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z6805 u64 64),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z206 1),Z3868,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1215,Z4931,Z1215,Z1215⟩,⟨(R (R Z2099 u72 72) u120 120),(R (R Z5634 u56 56) u120 120),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨Z2963,(R Z7033 u64 64),Z2963,Z2963⟩⟩,⟨⟨(R u65 Z434 65),(R Z4191 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,(R Z5071 u78 78),Z1413,Z1413⟩,⟨(R Z2294 u124 124),(R (R Z5807 u56 56) u120 120),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R Z3207 u94 94),(R Z7357 u16 16),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z609,Z4592,Z609,Z609⟩,⟨Z1755,(R Z5211 u86 86),Z1755,Z1755⟩,⟨Z2484,(R Z6348 u64 64),Z2484,Z2484⟩,⟨Z3433,(R (R Z7600 u30 30) u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z996,(R (R (R Z4834 u56 56) u72 72) u120 120),Z996,Z996⟩,⟨Z1983,(R Z5459 u86 86),Z1983,Z1983⟩,⟨Z2731,Z6891,Z2731,Z2731⟩⟩,⟨⟨Z258,(R (R Z3980 u72 72) u78 78),Z258,Z258⟩,⟨Z1286,(R Z4957 u86 86),Z1286,Z1286⟩,⟨Z2201,Z5715,Z2201,Z2201⟩,⟨Z2999,(R (R Z7180 u16 16) u95 95),Z2999,Z2999⟩⟩,⟨⟨Z478,(R Z4340 u86 86),Z478,Z478⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5101 u78 78) u86 86),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2319 109),(R (R Z5839 u56 56) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3262 u95 95),(R (R Z7397 u16 16) u64 64),(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4680 u56 56) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u43 Z1792 43),(R (R Z5264 u56 56) u120 120),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2514 113),(R Z6490 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3467,(R (R Z7658 u30 30) u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1068 u23 23),(R Z4867 u72 72),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2018,(R Z5494 u86 86),Z2018,Z2018⟩,⟨Z2787,(R Z6928 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R Z4062 u86 86),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨Z1327,Z5010,Z1327,Z1327⟩,⟨(R u107 Z2226 107),(R (R Z5748 u56 56) u120 120),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7261 u30 30) u94 94),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z510 u78 78),Z4445,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1576,(R (R (R Z5144 u56 56) u78 78) u120 120),Z1576,Z1576⟩,⟨(R u45 Z2335 45),(R Z5968 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3322,(R (R Z7435 u30 30) u94 94),Z3322,Z3322⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4733 u72 72) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1858,(R (R Z5303 u56 56) u120 120),Z1858,Z1858⟩,⟨(R u49 Z2532 49),(R (R (R Z6597 u30 30) u64 64) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3525,(R (R (R Z7740 u30 30) u64 64) u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z160,Z3817,Z160,Z160⟩,⟨(R u87 Z1178 87),(R Z4903 u72 72),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2053,Z5610,Z2053,Z2053⟩,⟨(R u113 Z2924 113),Z6978,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z357,(R (R Z4128 u78 78) u84 84),Z357,Z357⟩,⟨(R Z1355 u94 94),Z5042,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u43 Z2243 43),Z5774,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3150 109),(R Z7314 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z4537 u56 56) u120 120),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1670,(R Z5177 u78 78),Z1670,Z1670⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6248 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3378,Z7506,Z3378,Z3378⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R Z4758 u72 72) u78 78),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1883,(R Z5372 u84 84),Z1883,Z1883⟩,⟨(R u113 Z2604 113),(R Z6769 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3596,(R (R (R Z7790 u30 30) u64 64) u94 94),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3656,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z958 u23 23) u27 27),(R (R Z4802 u72 72) u86 86),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1959,(R Z5411 u84 84),Z1959,Z1959⟩,⟨(R u49 Z2688 49),(R Z6828 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3876,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1224 u23 23) u56 56),Z4936,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5641,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2979,(R (R Z7073 u30 30) u94 94),Z2979,Z2979⟩⟩,⟨⟨Z455,(R (R Z4238 u56 56) u120 120),Z455,Z455⟩,⟨Z1427,(R (R Z5080 u78 78) u84 84),Z1427,Z1427⟩,⟨(R u45 Z2306 45),(R (R Z5813 u56 56) u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3211,(R (R (R Z7364 u16 16) u30 30) u94 94),Z3211,Z3211⟩⟩,⟨⟨Z613,(R (R Z4606 u56 56) u120 120),Z613,Z613⟩,⟨Z1770,(R Z5217 u86 86),Z1770,Z1770⟩,⟨(R u49 Z2495 49),(R (R Z6416 u30 30) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3439,(R (R Z7634 u30 30) u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1000,(R Z4851 u72 72),Z1000,Z1000⟩,⟨Z1988,(R Z5467 u86 86),Z1988,Z1988⟩,⟨Z2754,Z6898,Z2754,Z2754⟩⟩,⟨⟨Z267,(R Z4012 u72 72),Z267,Z267⟩,⟨(R u91 Z1296 91),(R Z4965 u86 86),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2205,Z5723,Z2205,Z2205⟩,⟨(R u107 Z3037 107),(R (R Z7193 u30 30) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z484,(R (R (R Z4354 u56 56) u86 86) u120 120),Z484,Z484⟩,⟨(R Z1490 u30 30),(R Z5119 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2323 109),(R (R Z5848 u56 56) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3300,Z7405,Z3300,Z3300⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4696 u56 56) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u107 Z1818 107),(R (R Z5273 u56 56) u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2518 113),(R (R Z6536 u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3495,(R Z7689 u95 95),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3769,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1096,(R Z4874 u72 72),Z1096,Z1096⟩,⟨Z2028,(R Z5502 u86 86),Z2028,Z2028⟩,⟨(R (R Z2810 u23 23) u56 56),Z6934,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z309,Z4080,Z309,Z309⟩,⟨(R Z1333 u30 30),Z5015,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 Z2230 107),Z5754,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u45 Z3111 45),(R Z7286 u64 64),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u43 Z519 43),Z4452,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1594 u23 23) u27 27),(R Z5150 u78 78),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u45 Z2339 45),(R (R Z5994 u30 30) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3326,(R Z7452 u64 64),Z3326,Z3326⟩⟩,⟨⟨(R Z773 u95 95),(R Z4740 u72 72),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1863,(R (R Z5309 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u113 Z2552 113),(R Z6715 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3553,(R (R (R Z7770 u30 30) u94 94) u95 95),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z166,Z3825,Z166,Z166⟩,⟨(R u87 Z1186 87),(R Z4910 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2060,Z5615,Z2060,Z2060⟩,⟨Z2946,(R Z7000 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z365,(R Z4152 u78 78),Z365,Z365⟩,⟨(R Z1359 u94 94),(R (R Z5047 u56 56) u120 120),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u43 Z2247 43),(R (R Z5779 u56 56) u120 120),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R (R Z7323 u16 16) u30 30) u94 94),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4556,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1674 u94 94) u95 95),(R Z5185 u78 78),(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,⟨Z2435,(R Z6286 u16 16),Z2435,Z2435⟩,⟨Z3392,Z7526,Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R (R Z4764 u56 56) u72 72) u78 78) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1887,(R Z5380 u84 84),Z1887,Z1887⟩,⟨(R u113 Z2616 113),(R Z6775 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3613,(R (R (R Z7795 u30 30) u64 64) u94 94),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39172 ok39172)
